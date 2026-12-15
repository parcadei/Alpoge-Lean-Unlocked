import P.DerivedDegreeBound_M63155
import P.UniformIntegralityConditionHolds_M68459
import P.WeightedLogarithmicDegreeBound_M12005
import P.FgAdjoinAndIsTranscendenceBasis_M48609
import P.FgAdjoinAndIsTranscendenceBasis_M44545
import P.CoeffTransformEqDerivative_M89004
import P.CoeffDegreeLeWeightedDegree_M67484

namespace w_arith.AllDegreesForm_1
open NumberField Polynomial Ari_102 w_arith.D translated_modular_norm
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

private theorem log_house_mul_le_1 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) : lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := by
  unfold lie_hom_of_commutator
  have hx : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc house ((x : F) * y) ≤ house (x : F) * house (y : F) := house_mul_le _ _
    _ ≤ max 1 (house (x : F)) * max 1 (house (y : F)) :=
      mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity)

private theorem polynomial_degree_le_core_bound {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : logarithmic_degree_bound_parameter a N 1 ≤ arithmetic_parameter_cutoff a N := by
  set s := a + N + 2 with hs
  have det_102 : 5 ≤ s := by omega
  have h1 : N + 1 ≤ s := by omega
  have h2 : a * N + 1 ≤ s ^ 2 := by nlinarith
  have h3 : N - 1 + 1 ≤ s := by omega
  have hR : (3 * N + 1) * (3 * a * N + 1) + polynomial_coefficient_bound_5 a N ≤ 14 * s ^ 3 := by
    unfold polynomial_coefficient_bound_5; nlinarith [mul_le_mul h3 h2 (by omega) (by omega)]
  have hS : (2 * N + 1) * (2 * a * N + 1) + degree_growth_bound_7 a N ≤ 6 * s ^ 3 := by
    unfold degree_growth_bound_7; nlinarith [mul_le_mul h3 h2 (by omega) (by omega)]
  have hC : degree_cutoff_2 a N ≤ 64 * s ^ 14 := by
    unfold degree_cutoff_2
    calc 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 ≤ 64 * s ^ 6 * (s ^ 2) ^ 4 := by gcongr
      _ = 64 * s ^ 14 := by ring
  have h_le_7763 : 14 * s ^ 3 + 3 ≤ s ^ 14 := by
    have : 15 * s ^ 3 ≤ s ^ 11 * s ^ 3 := Nat.mul_le_mul_right _ (by
      calc 15 ≤ 5 ^ 11 := by norm_num
        _ ≤ s ^ 11 := Nat.pow_le_pow_left det_102 11)
    have : 3 ≤ s ^ 3 := by nlinarith [Nat.pow_le_pow_left det_102 3]
    calc 14 * s ^ 3 + 3 ≤ 15 * s ^ 3 := by omega
      _ ≤ s ^ 11 * s ^ 3 := by assumption
      _ = s ^ 14 := by ring
  have inv_seven_mem_valuation_subring : 1300 ≤ s ^ 7 := (by norm_num : 1300 ≤ 5 ^ 7).trans (Nat.pow_le_pow_left det_102 7)
  unfold logarithmic_degree_bound_parameter arithmetic_parameter_cutoff
  rw [← hs]
  calc 1 * ((3 * N + 1) * (3 * a * N + 1) + polynomial_coefficient_bound_5 a N) *
          (degree_cutoff_2 a N + (3 * N + 1) * (3 * a * N + 1) + polynomial_coefficient_bound_5 a N + 3) +
        1 * ((2 * N + 1) * (2 * a * N + 1) + degree_growth_bound_7 a N) *
          (degree_cutoff_2 a N + (2 * N + 1) * (2 * a * N + 1) + degree_growth_bound_7 a N + 3)
      ≤ 1 * (14 * s ^ 3) * (64 * s ^ 14 + 14 * s ^ 3 + 3) + 1 * (6 * s ^ 3) * (64 * s ^ 14 + 6 * s ^ 3 + 3) := by
        have e1 : degree_cutoff_2 a N + (3 * N + 1) * (3 * a * N + 1) + polynomial_coefficient_bound_5 a N + 3 ≤
            64 * s ^ 14 + 14 * s ^ 3 + 3 := by omega
        have e2 : degree_cutoff_2 a N + (2 * N + 1) * (2 * a * N + 1) + degree_growth_bound_7 a N + 3 ≤
            64 * s ^ 14 + 6 * s ^ 3 + 3 := by omega
        gcongr
    _ ≤ 1 * (14 * s ^ 3) * (65 * s ^ 14) + 1 * (6 * s ^ 3) * (65 * s ^ 14) := by gcongr <;> omega
    _ = 1300 * s ^ 17 := by ring
    _ ≤ s ^ 7 * s ^ 17 := Nat.mul_le_mul_right _ inv_seven_mem_valuation_subring
    _ = s ^ 24 := by ring

private theorem le_polynomial_degree_bound {a N : ℕ} (ha : 1 ≤ a) : N ≤ polynomial_degree_bound_1 a N := by
  have h1 : N ≤ N ^ 4 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 4 ≤ a ^ 2 * N ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold polynomial_degree_bound_1
  nlinarith

theorem integral_estimate_core_bound : uniform_integral_bound arithmetic_parameter_cutoff := by
  have h0 := polynomial_field_ring_result
  have hp := polynomial_field_result
  intro a N F _ _ rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 Λ hD
  have hΛ := hD.nonneg
  have hne_107 := hD.form
  have h_mem_428 := hD.data
  have combine_polynomial_atlases : ∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hD.size
  have hN1 : 1 ≤ N := by have := h_mem_428.N2; omega
  have hC : 1 ≤ degree_cutoff_2 a N := Nat.succ_le_of_lt (by unfold degree_cutoff_2; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (degree_cutoff_2 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ degree_cutoff_2 a N); linarith
  obtain ⟨h_arg_9349, h_arg_2953⟩ := number_field_polynomial_bound_holds_7 a N F rational_matrix_algebra_extension_condition Λ hΛ hne_107 combine_polynomial_atlases
  obtain ⟨h_arg_1867, h_le_6110, h_arg_7948, h_arg_9307⟩ := uniform_integrality_condition_holds F _ _ (bivariate_coefficient_matrix a N (to_iterated_polynomial rational_matrix_algebra_extension_condition)) _ hl h_arg_9349
  obtain ⟨MultivariatePolynomialRelations, h_arg_5231, h_arg_7690, h_arg_12604⟩ := uniform_integrality_condition_holds F _ _ (bivariate_coefficient_matrix_1 a N (to_iterated_polynomial rational_matrix_algebra_extension_condition)) _ hl h_arg_2953
  have h_loc_13739 : CommonFormallyEtaleHypersurfaceChart a N (map_integral_polynomial rational_matrix_algebra_extension_condition) := hne_107.base_change_of_compatible_maps (algebraMap (𝓞 F) F)
  have h_loc_23403 : (to_iterated_polynomial rational_matrix_algebra_extension_condition).map (mapRingHom (algebraMap (𝓞 F) F)) = dehomogenize_ne_zero_of_is_homogeneous (map_integral_polynomial rational_matrix_algebra_extension_condition) := (iterated_polynomial_map _ rational_matrix_algebra_extension_condition).symm
  obtain ⟨definable_is_homogeneous, h_loc_12245, hbF, -⟩ := exists_polynomial_ideal_witness h_loc_13739
  have h_loc_16530 := singular_etale_chart_map (algebraMap F (AlgebraicClosure F)) h_loc_13739
  have h_loc_5515 := irreducible_dehomogenization h_loc_16530 h_mem_428.minimal_relation_of_independent_eval
  have h_loc_18482 : dehomogenize_ne_zero_of_is_homogeneous ((map_integral_polynomial rational_matrix_algebra_extension_condition).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) =
      (dehomogenize_ne_zero_of_is_homogeneous (map_integral_polynomial rational_matrix_algebra_extension_condition)).map (mapRingHom (algebraMap F (AlgebraicClosure F))) := iterated_polynomial_map _ _
  rw [h_loc_18482] at h_loc_5515
  obtain ⟨h_arg_5475, h_arg_9501⟩ := h0 field_independence_property F N (dehomogenize_ne_zero_of_is_homogeneous (map_integral_polynomial rational_matrix_algebra_extension_condition)) definable_is_homogeneous h_loc_12245 hN1 h_loc_5515
  obtain ⟨h_arg_3784, -, h_arg_4862, -⟩ := field_linear_independence a N (𝓞 F) (to_iterated_polynomial rational_matrix_algebra_extension_condition) F (algebraMap (𝓞 F) F) hN1 (by rw [h_loc_23403]; exact hbF)
  rw [h_loc_23403] at h_arg_3784 h_arg_4862
  have submodule_dimension := h_arg_3784 fun u w hu _ hR => h_arg_5475 u w hu.1 hR
  have h_loc_7950 := h_arg_4862 fun x y _ hy hxy => h_arg_9501 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_arg_1867 * MultivariatePolynomialRelations, mul_ne_zero h_le_6110 h_arg_5231, ?_, ?_⟩
  · have h_loc_15100 := weighted_logarithmic_degree_bound 1 ((3 * N + 1) * (3 * a * N + 1)) (polynomial_coefficient_bound_5 a N) _ Λ hΛ hC
    have coordinate_weight_family := weighted_logarithmic_degree_bound 1 ((2 * N + 1) * (2 * a * N + 1)) (degree_growth_bound_7 a N) _ Λ hΛ hC
    rw [Nat.cast_one, one_mul] at h_loc_15100 coordinate_weight_family
    calc lie_hom_of_commutator (h_arg_1867 * MultivariatePolynomialRelations) ≤ lie_hom_of_commutator h_arg_1867 + lie_hom_of_commutator MultivariatePolynomialRelations := log_house_mul_le_1 _ _
      _ ≤ _ := add_le_add (h_arg_7948.trans h_loc_15100) (h_arg_7690.trans coordinate_weight_family)
      _ = (logarithmic_degree_bound_parameter a N 1 : ℝ) * (1 + Λ) := by unfold logarithmic_degree_bound_parameter; push_cast; ring
      _ ≤ (arithmetic_parameter_cutoff a N : ℝ) * (1 + Λ) := by
        gcongr
        exact polynomial_degree_le_core_bound h_mem_428.a1 h_mem_428.N2
  · intro p _ σ hu hkp
    have h_loc_3842 : ∀ E : 𝓞 F, IsUnit (σ E) → (witt_constant_coeff_1.comp σ) E ≠ 0 := fun E hE =>
      (hE.map witt_constant_coeff_1).ne_zero
    have rR := h_arg_9307 (padic_matrix_set_transform p) (witt_constant_coeff_1.comp σ) (h_loc_3842 h_arg_1867 (isUnit_of_mul_isUnit_left (by rwa [← map_mul])))
    have coordinate_relation_splitting := h_arg_12604 (padic_matrix_set_transform p) (witt_constant_coeff_1.comp σ) (h_loc_3842 MultivariatePolynomialRelations (isUnit_of_mul_isUnit_right (by rwa [← map_mul])))
    have h_loc_1442 : CommonFormallyEtaleHypersurfaceChart a N (witt_polynomial_map σ rational_matrix_algebra_extension_condition) := by rw [witt_polynomial_map_eq_map]; exact hne_107.base_change_of_compatible_maps _
    have hlo_121 : (to_iterated_polynomial rational_matrix_algebra_extension_condition).map (mapRingHom (witt_constant_coeff_1.comp σ)) = dehomogenize_ne_zero_of_is_homogeneous (witt_polynomial_map σ rational_matrix_algebra_extension_condition) := by
      rw [witt_polynomial_map_eq_map]; exact (iterated_polynomial_map _ rational_matrix_algebra_extension_condition).symm
    obtain ⟨-, hnp, polynomial_estimate_of_embedding_weights, hwp⟩ := exists_polynomial_ideal_witness h_loc_1442
    obtain ⟨-, h_arg_5604, -, h_arg_4244⟩ := field_linear_independence a N (𝓞 F) (to_iterated_polynomial rational_matrix_algebra_extension_condition) (padic_matrix_set_transform p) (witt_constant_coeff_1.comp σ) hN1 (by rw [hlo_121]; exact polynomial_estimate_of_embedding_weights)
    rw [hlo_121] at h_arg_5604 h_arg_4244
    have h_lt_359 : N < p := lt_of_le_of_lt (le_polynomial_degree_bound h_mem_428.a1) hkp
    by_contra hni
    rw [h_loc_1442.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, eq_zero_of_rat_mul_integral, hg0⟩ := hni fun h1 => by
      have := h_loc_1442.deg; rw [h1, natDegree_one] at this; omega
    have hfac : dehomogenize_ne_zero_of_is_homogeneous (witt_polynomial_map σ rational_matrix_algebra_extension_condition) = dehomogenize_ne_zero_of_is_homogeneous f * dehomogenize_ne_zero_of_is_homogeneous g := by rw [← hfg]; exact Polynomial.map_mul _
    obtain ⟨h_ne_zero_260, h_mem_2233⟩ := hp curve_field_criterion_holds (padic_matrix_set_transform p) p a N _ (dehomogenize_ne_zero_of_is_homogeneous f) (dehomogenize_ne_zero_of_is_homogeneous g) hfac (hf.map _) (hg.map _)
      (by unfold dehomogenize_ne_zero_of_is_homogeneous; rw [hf.natDegree_map]; omega) (by unfold dehomogenize_ne_zero_of_is_homogeneous; rw [hg.natDegree_map]; omega) hnp h_lt_359 hwp
    rcases h_mem_2233 with ⟨u, w, hu, hw', hR, eva_108⟩ | ⟨x, y, hx, hy, hxy, eva_108⟩
    · have := h_arg_5604 h_ne_zero_260 u w hu hw' hR eva_108; omega
    · have := h_arg_4244 x y hx hy hxy eva_108; omega

end w_arith.AllDegreesForm_1
