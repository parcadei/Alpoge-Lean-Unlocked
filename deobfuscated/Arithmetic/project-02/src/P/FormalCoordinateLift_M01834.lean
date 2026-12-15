module
public import P.FormalSolutionOfCoordinateRelations_M39461
public import P.PowerSeriesConstantTermCriterion_M60627

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {coordinate_polynomials_1 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem formal_coordinate_lift [CharZero F] (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (definable_exists_of_reindexing : Fin (r + 1) → ι)
    (h_loc_11205 : Fin d → T → MvPowerSeries T F)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_loc_3015 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (h_mem_943 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t f))
    (ψ : series_subalgebra x w →ₐ[F] field_of_selected_series Φ w definable_exists_of_reindexing)
    (hψ : ∀ f, (ψ f : field_tuple F d) = algebraMap _ (field_tuple F d) (Φ f)) {c : ℕ}
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, formal_series_relation x w (Q i))
    (h_loc_3196 : ∀ i j, ∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (D : Derivation (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing) (field_of_selected_series Φ w definable_exists_of_reindexing)) (i : Fin c) :
    ∑ t : T, D (ψ ⟨w t, formal_series_relation_apply (t : ι)⟩) *
      ψ ⟨MvPowerSeries.pderiv t (Q i), (hQ i).bounded_of_pderiv_relations hx hw0 h_mem_1890 hw t⟩ = 0 := by
  have hsum := coordinate_series_lift hx hw0 h_mem_1890 hw ψ (D.restrictScalars F) ⟨Q i, hQ i⟩
  have hconst : ψ ⟨Q i, hQ i⟩ = algebraMap (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing)
      (algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff (Q i))) :=
    power_series_constant_term_criterion definable_exists_of_reindexing h_loc_11205 Φ h_loc_3015 h_mem_943 ψ hψ ⟨Q i, hQ i⟩ fun j => h_loc_3196 i j
  simp only [Derivation.coe_restrictScalars] at hsum
  rw [hconst, Derivation.map_algebraMap] at hsum
  exact hsum.symm

theorem formal_coordinate_solution (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (definable_exists_of_reindexing : Fin (r + 1) → ι)
    (h_loc_11205 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, formal_series_relation x w (h_loc_11205 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : series_subalgebra x w →ₐ[F] field_of_selected_series Φ w definable_exists_of_reindexing)
    (Θ : Fin d → Derivation (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing) (field_of_selected_series Φ w definable_exists_of_reindexing))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      formal_series_relation_sum_mul (hcU j) fun t =>
        (mem_series_subalgebra_iff.mp f.2).bounded_of_pderiv_relations hx hw0 h_mem_1890 hw t⟩) (j : Fin d) (t : T) :
    Θ j (ψ ⟨w t, formal_series_relation_apply (t : ι)⟩) = ψ ⟨h_loc_11205 j t, hcU j t⟩ := by
  classical
  rw [hΘ j]
  congr 1
  apply Subtype.ext
  change ∑ s, h_loc_11205 j s * MvPowerSeries.pderiv s (w t) = h_loc_11205 j t
  have h_loc_4317 : ∀ s : T, MvPowerSeries.pderiv s (w t) = if t = s then 1 else 0 := by
    intro s
    rw [h_mem_1890 t, map_add, Derivation.map_algebraMap, zero_add]
    split_ifs with h
    · subst h
      exact MvPowerSeries.pderiv_X_self
    · exact MvPowerSeries.pderiv_X_of_ne h
  simp only [h_loc_4317, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem formal_coordinate_equations (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (definable_exists_of_reindexing : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : series_subalgebra x w →ₐ[F] field_of_selected_series Φ w definable_exists_of_reindexing) {c : ℕ} (C : Fin c ⊕ Fin d ≃ T)
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, formal_series_relation x w (Q i))
    (h_loc_5460 : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0) :
    (Matrix.of fun i j =>
      ψ ⟨MvPowerSeries.pderiv (C (.inl j)) (Q i), (hQ i).bounded_of_pderiv_relations hx hw0 h_mem_1890 hw (C (.inl j))⟩).det
      ≠ 0 := by
  let M : Matrix (Fin c) (Fin c) (series_subalgebra x w) := Matrix.of fun i j =>
    ⟨MvPowerSeries.pderiv (C (.inl j)) (Q i), (hQ i).bounded_of_pderiv_relations hx hw0 h_mem_1890 hw (C (.inl j))⟩
  have hM : MvPowerSeries.constantCoeff (M.det : MvPowerSeries T F) ≠ 0 := by
    rw [show (M.det : MvPowerSeries T F) = (series_subalgebra x w).val.toRingHom M.det from rfl,
      RingHom.map_det]
    exact h_loc_5460
  have eva_108 : ψ M.det ≠ 0 := by
    intro h0
    have hinv : formal_series_relation x w (M.det : MvPowerSeries T F)⁻¹ := formal_series_relation.exi_104 hw0 M.det.2 hM
    have hunit : M.det * ⟨_, hinv⟩ = 1 := Subtype.ext (MvPowerSeries.mul_inv_cancel _ hM)
    have himage := congrArg ψ hunit
    rw [map_mul, h0, zero_mul, map_one] at himage
    exact zero_ne_one himage
  change ((ψ : series_subalgebra x w →+* field_of_selected_series Φ w definable_exists_of_reindexing).mapMatrix M).det ≠ 0
  rwa [← RingHom.map_det]

end Corollaries_1.GeneratedCotangent_1
