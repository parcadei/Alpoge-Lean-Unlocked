module
public import P.CoordinateSeriesRelation_M34349
public import P.FormalCoordinateLift_M01834
public import P.KernelFrameOfNonsingularMinor_M65688

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {coordinate_polynomials_1 : ι → MvPolynomial ι ℤ} {x : ι → F}
  {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {h_arg_4678 : Type} {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k}

private theorem adjoin_preimage_generators_eq_top {E L : Type} [Field E] [Field L] [Algebra E L]
    (S : Set L) :
    IntermediateField.adjoin E (((↑) : IntermediateField.adjoin E S → L) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, Set.image_preimage_eq_of_subset]
  exact fun s hs => ⟨⟨s, IntermediateField.subset_adjoin E S hs⟩, rfl⟩

theorem formal_coordinate_field_of_homogeneous_family [CharZero F] (ω : HomogeneousMatrixFamily ρ) (o : Fin (r + 1))
    (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x) (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (definable_exists_of_reindexing : Fin (r + 1) → ι) {c : ℕ} (C : Fin c ⊕ Fin d ≃ T)
    (h_loc_11205 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, formal_series_relation x w (h_loc_11205 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_loc_3015 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (h_mem_943 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t f))
    (ψ : series_subalgebra x w →ₐ[F] field_of_selected_series Φ w definable_exists_of_reindexing)
    (hψ : ∀ f, (ψ f : field_tuple F d) = algebraMap _ (field_tuple F d) (Φ f))
    (Θ : Fin d → Derivation (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing) (field_of_selected_series Φ w definable_exists_of_reindexing))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      formal_series_relation_sum_mul (hcU j) fun t =>
        (mem_series_subalgebra_iff.mp f.2).bounded_of_pderiv_relations hx hw0 h_mem_1890 hw t⟩)
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, formal_series_relation x w (Q i))
    (h_loc_3196 : ∀ i j, ∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (h_loc_5460 : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0)
    (P : Fin d → Fin ω.g)
    (hP : ∀ i j, ∑ t, h_loc_11205 j t * coordinate_power_series ω o w definable_exists_of_reindexing (P i) t = if i = j then 1 else 0)
    (D : Derivation (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing) (field_of_selected_series Φ w definable_exists_of_reindexing)) :
    ∃ a : Fin d → field_of_selected_series Φ w definable_exists_of_reindexing, ∀ m, D m = ∑ j, a j * Θ j m := by
  classical
  let A : Matrix (Fin c) T (field_of_selected_series Φ w definable_exists_of_reindexing) := Matrix.of fun i t =>
    ψ ⟨MvPowerSeries.pderiv t (Q i), (hQ i).bounded_of_pderiv_relations hx hw0 h_mem_1890 hw t⟩
  let u : Fin d → T → field_of_selected_series Φ w definable_exists_of_reindexing := fun j t => ψ ⟨h_loc_11205 j t, hcU j t⟩
  let B : Matrix (Fin d) T (field_of_selected_series Φ w definable_exists_of_reindexing) := Matrix.of fun i t =>
    ψ ⟨coordinate_power_series ω o w definable_exists_of_reindexing (P i) t, coordinate_series_relation ω o hx hw0 h_mem_1890 hw definable_exists_of_reindexing (P i) t⟩
  let y : T → field_of_selected_series Φ w definable_exists_of_reindexing := fun t => D (ψ ⟨w t, formal_series_relation_apply (t : ι)⟩)
  have h_loc_8325 := formal_coordinate_solution hx hw0 h_mem_1890 hw definable_exists_of_reindexing h_loc_11205 hcU Φ ψ Θ hΘ
  have hA : (Matrix.of fun i j => A i (C (.inl j))).det ≠ 0 :=
    formal_coordinate_equations hx hw0 h_mem_1890 hw definable_exists_of_reindexing Φ ψ C Q hQ h_loc_5460
  have hu : ∀ j, A.mulVec (u j) = 0 := by
    intro j
    funext i
    have h := formal_coordinate_lift hx hw0 h_mem_1890 hw definable_exists_of_reindexing h_loc_11205 Φ h_loc_3015 h_mem_943 ψ hψ Q hQ h_loc_3196 (Θ j) i
    simp only [h_loc_8325] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, A, u, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hB : ∀ i j, (B.mulVec (u j)) i = if i = j then 1 else 0 := by
    intro i j
    have e : (∑ t, (⟨coordinate_power_series ω o w definable_exists_of_reindexing (P i) t,
        coordinate_series_relation ω o hx hw0 h_mem_1890 hw definable_exists_of_reindexing (P i) t⟩ : series_subalgebra x w) *
        ⟨h_loc_11205 j t, hcU j t⟩) = if i = j then 1 else 0 := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
      rw [Finset.sum_congr rfl fun t _ => mul_comm _ _, hP i j]
      split_ifs <;> simp
    have e' := congrArg ψ e
    simp only [map_sum, map_mul] at e'
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, B, u]
    rw [e']
    split_ifs <;> simp
  have hy : A.mulVec y = 0 := by
    funext i
    have h := formal_coordinate_lift hx hw0 h_mem_1890 hw definable_exists_of_reindexing h_loc_11205 Φ h_loc_3015 h_mem_943 ψ hψ Q hQ h_loc_3196 D i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, A, y, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have h_loc_19086 := kernel_frame_of_nonsingular_minor C A hA u hu B hB hy
  refine ⟨B.mulVec y, ?_⟩
  set a := B.mulVec y
  let D' : Derivation (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing) (field_of_selected_series Φ w definable_exists_of_reindexing) :=
    Derivation.mk'
      { toFun := fun m => ∑ j, a j * Θ j m
        map_add' := fun m m' => by
          simp only [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun e m => by
          rw [RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [(Θ j).map_smul, mul_smul_comm] }
      fun p q => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hD' : ∀ m, D' m = ∑ j, a j * Θ j m := fun m => rfl
  have h_loc_18213 : ∀ t : T,
      D (ψ ⟨w t, formal_series_relation_apply (t : ι)⟩) = D' (ψ ⟨w t, formal_series_relation_apply (t : ι)⟩) := by
    intro t
    rw [hD']
    have h := congrFun h_loc_19086 t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [h_loc_8325]
    exact h
  have hreg : ∀ f, D (ψ f) = D' (ψ f) := by
    intro f
    have h1 : D (ψ f) = ∑ t : T, D (ψ ⟨w t, formal_series_relation_apply (t : ι)⟩) *
        ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          (mem_series_subalgebra_iff.mp f.2).bounded_of_pderiv_relations hx hw0 h_mem_1890 hw t⟩ :=
      coordinate_series_lift hx hw0 h_mem_1890 hw ψ (D.restrictScalars F) f
    have h2 : D' (ψ f) = ∑ t : T, D' (ψ ⟨w t, formal_series_relation_apply (t : ι)⟩) *
        ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          (mem_series_subalgebra_iff.mp f.2).bounded_of_pderiv_relations hx hw0 h_mem_1890 hw t⟩ :=
      coordinate_series_lift hx hw0 h_mem_1890 hw ψ (D'.restrictScalars F) f
    rw [h1, h2]
    simp only [h_loc_18213]
  have h_loc_1639 : D = D' := by
    refine derivation_ext_of_adjoin_eq_top (adjoin_preimage_generators_eq_top _) ?_
    rintro s ⟨l, hl⟩
    have hs : s = ψ ⟨w (definable_exists_of_reindexing l), formal_series_relation_apply (definable_exists_of_reindexing l)⟩ := Subtype.ext (by rw [hψ]; exact hl.symm)
    rw [hs]
    exact hreg _
  intro m
  rw [← hD', ← h_loc_1639]

end Corollaries_1.GeneratedCotangent_1
