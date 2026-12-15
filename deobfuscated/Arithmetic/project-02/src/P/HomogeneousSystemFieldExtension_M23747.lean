module
public import P.CoordinateSeriesRelation_M34349
public import P.DetNeZeroOfUnitImage_M07685
public import P.IsUnitDetOfConstantCoeffNeZero_M40648
public import P.FinsetSumDerivationApply_M25785

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

theorem homogeneous_system_field_extension {k : Type} [Field k] [NumberField k] {r : ℕ} {h_arg_4678 : Type}
    {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ) (o : Fin (r + 1)) (Z : PointedFieldExtension k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (definable_exists_of_reindexing : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (I₀ : Fin Z.n → Fin ω.g) {d : ℕ}
    (V' : Fin d → Derivation ℚ Z.K Z.K) (commuting_span_involution_bound : Fin d → T → MvPowerSeries T F)
    (h_le_1258 : ∀ j t, formal_series_relation x w (commuting_span_involution_bound j t))
    (hV' : ∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V' j y) = algebraMap _ _ (∑ t, commuting_span_involution_bound j t * MvPowerSeries.pderiv t Y))
    (h_arg_9904 : ∀ j a,
      e (Z.gram_form_eq_quadratic_of_sum ω a (V' j)) = algebraMap _ _ (∑ t, commuting_span_involution_bound j t * coordinate_power_series ω o w definable_exists_of_reindexing a t))
    (h_arg_5473 : ∀ j I, V' j (Z.tangent_minor_cross_identity ω I₀ I) = 0) (P : Fin d → Fin ω.g)
    (hP : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => ∑ t, commuting_span_involution_bound j t * coordinate_power_series ω o w definable_exists_of_reindexing (P i) t).det ≠ 0) :
    ∃ (V : Fin d → Derivation ℚ Z.K Z.K) (h_loc_11205 : Fin d → T → MvPowerSeries T F),
      (∀ j t, formal_series_relation x w (h_loc_11205 j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V j y) = algebraMap _ _ (∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j I, V j (Z.tangent_minor_cross_identity ω I₀ I) = 0) ∧ ∀ i j, Z.gram_form_eq_quadratic_of_sum ω (P i) (V j) = if i = j then 1 else 0 := by
  classical
  set N : Matrix (Fin d) (Fin d) Z.K := Matrix.of fun i j => Z.gram_form_eq_quadratic_of_sum ω (P i) (V' j)
  set M : Matrix (Fin d) (Fin d) (MvPowerSeries T F) :=
    Matrix.of fun i j => ∑ t, commuting_span_involution_bound j t * coordinate_power_series ω o w definable_exists_of_reindexing (P i) t
  have hNM : ∀ i j,
      (e : Z.K →+* FractionRing (MvPowerSeries T F)) (N i j) = algebraMap _ _ (M i j) :=
    fun i j => h_arg_9904 j (P i)
  have h_loc_386 : ∀ i j, formal_series_relation x w (M i j) := fun i j =>
    formal_series_relation.pol_100 _ fun t _ => (h_le_1258 j t).mul (coordinate_series_relation ω o hx hw0 h_mem_1890 hw definable_exists_of_reindexing (P i) t)
  have h_loc_8730 : IsUnit M.det := is_unit_det_of_constant_coeff_ne_zero hP
  have h_le_634 : IsUnit N.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_unit_image _ hNM h_loc_8730)
  have hinv : ∀ l j, e (N⁻¹ l j) = algebraMap _ _ (M⁻¹ l j) := fun l j =>
    map_inverse_entry_eq (e : Z.K →+* FractionRing (MvPowerSeries T F)) hNM h_loc_8730 l j
  refine ⟨fun j => ∑ l, N⁻¹ l j • V' l, fun j t => ∑ l, M⁻¹ l j * commuting_span_involution_bound l t, ?_, ?_, ?_, ?_⟩
  · intro j t
    exact formal_series_relation.pol_100 _ fun l _ => (formal_series_relation.formal_relation_matrix_inv hw0 h_loc_386 hP l j).mul (h_le_1258 l t)
  · intro j y Y hy
    exact derivation_sum_formal_coordinates Z hV' (fun l => hinv l j) hy
  · intro j I
    simp [h_arg_5473]
  · intro i j
    rw [PointedFieldExtension.pairing_sum_smul_derivation]
    calc ∑ l, N⁻¹ l j * Z.gram_form_eq_quadratic_of_sum ω (P i) (V' l) = (N * N⁻¹) i j := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = if i = j then 1 else 0 := by
          rw [Matrix.mul_nonsing_inv _ h_le_634, Matrix.one_apply]

end Corollaries_1.GeneratedCotangent_1
