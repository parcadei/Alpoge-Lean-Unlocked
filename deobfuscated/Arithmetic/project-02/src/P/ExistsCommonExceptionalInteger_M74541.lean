import P.LocalDegreeErrorBound_M18539

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 Ari_102.number_field_zeta_condition NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace is_totally_split
variable {A : MaskedCoefficientBounds}

theorem bound_after_specialization (π : A.IntegralFieldRealization) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.Pol_101) (S : A.M.Sub κ) :
    A.B.red π (S.exi_108 (integer_matrix_to_field t)) ≤ (A.B.red π S).exi_108 (t.map π.exists_residue_specialization) := by
  rw [← int_102.Sub.map_le_iff_le_comap_1]
  exact (A.B.prime_family_compatibility π t _).trans ((A.B.red π).monotone (int_102.Sub.map_comap_le_1 _ _))

theorem reduction_lam_le (π : A.IntegralFieldRealization) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (PrimeMatrixMethods.lam z R) ≤ PrimeMatrixMethods.lam (fun v => A.map_105 π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := bound_after_specialization π (fun (_ : Unit) i => if i = j then (1 : A.Pol_101) else 0) ((z j.1).step (R j.1 - j.2))
  have e₁ : integer_matrix_to_field (fun (_ : Unit) i => if i = j then (1 : A.Pol_101) else 0) = fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [integer_matrix_to_field, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.Pol_101) else 0) π.exists_residue_specialization =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem reduction_filtration_le {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {π : A.IntegralFieldRealization} {E' : weighted_atlas_transform.Data_1 (A.exists_residue_specialization π).M k} (h : E.IsValuationRingSpecialization π E') (e : ℕ) :
    A.B.red π (E.map_111 e) ≤ E'.map_111 e := by
  rw [PrimeMatrixMethods.degree_filtration_eq_matrix_image E.toData_1 E.cast E.one, PrimeMatrixMethods.degree_filtration_eq_matrix_image E' h.1 E.one, h.2.2, funext h.2.1]
  have h₁ := bound_after_specialization π (cast_int_matrix A.Pol_101 (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e)) (PrimeMatrixMethods.lam E.z E.R)
  have e₁ : integer_matrix_to_field (cast_int_matrix A.Pol_101 (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e)) = cast_int_matrix A.F (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e) := by
    ext i j
    simp [integer_matrix_to_field, cast_int_matrix]
  have e₂ : (cast_int_matrix A.Pol_101 (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e)).map π.exists_residue_specialization = cast_int_matrix _ (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e) := by
    ext i j
    simp [cast_int_matrix]
  rw [e₁, e₂] at h₁
  exact h₁.trans (int_102.Sub.monotone_setoid_comap _ (reduction_lam_le π E.z E.R))

theorem integral_matrix_average_bound {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {π : A.IntegralFieldRealization} {E' : weighted_atlas_transform.Data_1 (A.exists_residue_specialization π).M k} (h : E.IsValuationRingSpecialization π E') (s : A.Pol_101)
    (e : ℕ) :
    Con_101.rel ((E'.map_111 e).map (binary_monomial_row (π.exists_residue_specialization s, 1) e) : (A.exists_residue_specialization π).M.Sub Unit)
      (A.dist_le_of_rare_residue_error π ((E.map_111 e).map (binary_monomial_row ((s : A.F), 1) e))) ≤ Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e) := by
  have low := A.B.prime_family_compatibility π (binary_monomial_row (s, 1) e) (E.map_111 e)
  rw [weighted_atlas_transform.map_binary_monomial_row, integer_matrix_to_field, weighted_atlas_transform.map_binary_monomial_row, map_one, map_one] at low
  refine (Con_101.rel_antitone_right_1 _ low).trans ?_
  rw [← Fin_101.rel_to_real_eq_sub, ← A.B.eventually_exists_bounded_ratio_multiplier_1 π (E.map_111 e), ← Fin_101.relative_rank_eq_sub (reduction_filtration_le E h e)]
  exact ENNReal.toReal_mono (Fin_101.rel_ne_top_of_generic_fiberwise _ _) (RelativeSubmoduleMeasure.rel_map_le _ _ _ _)

theorem exists_common_exceptional_integer {k : ℕ} (E : A.B.IntegralUnimodularTuple k) {π : A.IntegralFieldRealization} {E' : weighted_atlas_transform.Data_1 (A.exists_residue_specialization π).M k} (h : E.IsValuationRingSpecialization π E') {s : A.Pol_101}
    (hs : E'.uniform_polynomial_criterion (π.exists_residue_specialization s, 1)) : E.uniform_polynomial_criterion ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.exists_factorial_unit_threshold_of_std v 0 0 : A.Pol_101) * s + (E.exists_factorial_unit_threshold_of_std v 0 1 : A.Pol_101) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E.cast v, cast_int_matrix] using h₀
  simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, h.1 v, cast_int_matrix] using congrArg π.exists_residue_specialization int

end is_totally_split

open is_totally_split in
theorem residue_map_distance_bound : is_totally_split := by
  intro A k E π E' s h hs'
  have hp := exists_common_exceptional_integer E h hs'
  have h_loc_4634 : E'.arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons := by rw [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, h.2.2, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons]
  have hx : scale_radius_condition_1 (E'.exi_113 (π.exists_residue_specialization s, 1)) 1 E.arithmetic_compatibility_of_three_comparisons :=
    scale_radius_one_iff.2 (h_loc_4634 ▸ E'.fiber_value_eq_of_criterion hs' ▸ E'.integral_filtration_at_infty hs'.1)
  have hy : scale_radius_condition_1 (A.map_105 π (E.exi_113 ((s : A.F), 1))) 1 E.arithmetic_compatibility_of_three_comparisons :=
    scale_radius_one_iff.2 (MaskedCoefficientBounds.bounded_filtration_map_residue π (E.fiber_value_eq_of_criterion hp ▸ E.integral_filtration_at_infty hp.1))
  have mean : (E'.exi_113 (π.exists_residue_specialization s, 1)).mul_volume_ball_le_lintegral_of_circle_average = (A.map_105 π (E.exi_113 ((s : A.F), 1))).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [MaskedCoefficientBounds.residue_map_preserves_invariants, ← E.fiber_value_eq_of_criterion hp, ← E'.fiber_value_eq_of_criterion hs', E.projection_weight_eq_sum_1 hp.1, E'.projection_weight_eq_sum_1 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact MaskedCoefficientBounds.residue_map_preserves_invariants π (E.z v)
  have l1 : ∫ a, Con_101.rel ((E'.exi_113 (π.exists_residue_specialization s, 1)).step a) ((A.map_105 π (E.exi_113 ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (E'.map_111 (j + 1)) - Fin_101.eta_100 (E.map_111 (j + 1))) := by
    rw [integral_step_eq_sum one_pos (r := E.arithmetic_compatibility_of_three_comparisons) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => Con_101.ree_100 (by rw [hy.exists_computable_growth_exponent.low a (mul_one (E.arithmetic_compatibility_of_three_comparisons : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => Con_101.ree_100 (by rw [hx.2.2 a (mul_one (E.arithmetic_compatibility_of_three_comparisons : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [PrimeMatrixMethods.sum_int_ioc_eq_sum_range_reverse _
      fun a => Con_101.rel ((E'.exi_113 (π.exists_residue_specialization s, 1)).step a) ((A.map_105 π (E.exi_113 ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [MaskedCoefficientBounds.map_to_residue_field_step, PrimeMatrixMethods.filtration_map_binary_row E.toData_1 hp, ← h_loc_4634, PrimeMatrixMethods.filtration_map_binary_row E' hs']
    exact integral_matrix_average_bound E h s _
  have law := (Mri_100.second_moment_sub_le_integral_dist hx.exists_computable_growth_exponent hy.exists_computable_growth_exponent).1
  rw [Mri_100.integral_abs_sub_eq_twice_rel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.arithmetic_compatibility_of_three_comparisons.cast_nonneg (α := ℝ))]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
