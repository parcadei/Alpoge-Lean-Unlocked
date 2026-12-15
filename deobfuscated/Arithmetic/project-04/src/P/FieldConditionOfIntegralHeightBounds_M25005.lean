module

public import P.GeometricDifferentialCondition_M76138
public import P.GeometricDifferentialCondition_M87237
public import P.FiniteDifferentialHypothesis_M34564
public import P.ComplexMatrixCondition_M80372

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain Module

lemma ereal_le_of_nat_mul_le {n y : ℝ} (hn : 0 < n) {x : EReal}
    (h : (n : EReal) * x ≤ ((n * y : ℝ) : EReal)) : x ≤ (y : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | coe a =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.2 (le_of_mul_le_mul_left h hn)
  | top =>
    rw [EReal.coe_mul_top_of_pos hn] at h
    exact absurd h (not_le.2 (EReal.coe_lt_top _))

theorem height_one_condition_of_galois (h : arithmetic_model_condition_1)
    (hT : galois_extension_condition_1) : integral_height_condition_1 :=
  h hT

theorem field_condition_of_integral_height_bounds (hA : local_height_base_change_ramification_inertia) (hB : dedekind_number_field_condition_2) :
    height_threshold_le_finrank_mul := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m m' hm hm' hc hf
  exact (hB K L (fun w => m.local_height_contribution w) (fun w' => m'.local_height_contribution w')
    fun w w' h => hA g K L E E' φ hφ hE m m' hm hm' hc hf w w' h).le

theorem integrality_of_field_conditions (h : dedekind_coordinate_condition_4) (h₁ : dedekind_field_extension_condition)
    (h₂ : sum_restricted_embeddings_eq_finrank_mul_sum) (h₃ : height_threshold_le_finrank_mul) : lang_silverman_constant_base_change_le :=
  h h₁ h₂ h₃

theorem dedekind_field_criterion_12 (hθ : lang_silverman_constant_discr_bound) (h₁ : dedekind_field_condition_94)
    (h₂ : dedekind_field_domain_condition) (h₃ : lang_silverman_constant_base_change_le)
    (h₄ : integral_height_condition_1) (h₅ : integral_coordinate_mem_base_field_range)
    (h₆ : theta_period_matrix_criterion) : lang_silverman_bound_by_bad_primes := by
  intro g ε hε d
  obtain ⟨M₀, h_loc_3537, h_loc_10794⟩ := hθ g ε hε
  have hM : 0 < 8 * M₀ := by positivity
  obtain ⟨D, hD, h_loc_7392⟩ := h₁ (8 * M₀) hM (dvd_mul_right 8 M₀) g d
  obtain ⟨ConvexCoordinateChart, h_loc_18780⟩ := h₄ D d
  choose h_arg_1317 h_arg_6204 using fun d' => h_loc_10794 (8 * M₀) hM (dvd_mul_left M₀ 8) d'
  refine ⟨(g + ε) * |ConvexCoordinateChart| + ∑ d' ∈ Finset.range (D * d + 1), |h_arg_1317 d'|, ?_⟩
  intro K _ A hd hg mem_adjoint_orbit_approximation_1 S hS m hm
  obtain ⟨σ, Ω, h_mem_2487, h_loc_20120⟩ := mem_adjoint_orbit_approximation_1
  subst hg
  obtain ⟨L, _, _, _, j, i, y, h_loc_22745, exists_weighted_homogeneous_monic_relation, hi, hy, hζ, h_loc_13670, hunr⟩ := h_loc_7392 K A σ Ω S hd rfl h_mem_2487 h_loc_20120 hS
  obtain ⟨F, _, _, ρ, φ, hρ, hφ⟩ :=
    h₂ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω h_mem_2487 h_loc_20120 L j i y hi hy h_loc_13670
  obtain ⟨m', hm', hle⟩ :=
    h₃ A.dim K L A.coordinate_field_of_two_families (evaluation_field hM ρ) φ hφ (h₅ K A) m hm
  obtain ⟨U, t, u, N, h_loc_8880⟩ := id h_loc_20120
  have h_loc_20176 := h₆ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω U t u N h_mem_2487 h_loc_8880 L j i y hi hy h_loc_13670
  have hL := h_arg_6204 (finrank ℚ L) Ω h_mem_2487 L i y rfl hy hζ h_loc_20176 F ρ hρ m' hm'
  have hdisc := h_loc_18780 K L hd exists_weighted_homogeneous_monic_relation S hunr
  have h_le_6417 : finrank ℚ L ≤ D * d := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd, mul_comm]
    exact Nat.mul_le_mul_right d exists_weighted_homogeneous_monic_relation
  have h_le_8566 : |h_arg_1317 (finrank ℚ L)| ≤ ∑ d' ∈ Finset.range (D * d + 1), |h_arg_1317 d'| :=
    Finset.single_le_sum (f := fun d' => |h_arg_1317 d'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h_le_6417))
  have hn : (1 : ℝ) ≤ (finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  set X := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  set T := ∑ d' ∈ Finset.range (D * d + 1), |h_arg_1317 d'|
  set n : ℝ := (finrank K L : ℝ) with h_arg_13580
  set B : ℝ := (A.dim : ℝ) + ε
  have hB : 0 ≤ B := by positivity
  have h_le_2249 : B * ConvexCoordinateChart ≤ B * |ConvexCoordinateChart| := mul_le_mul_of_nonneg_left (le_abs_self ConvexCoordinateChart) hB
  have h_le_4756 : h_arg_1317 (finrank ℚ L) ≤ T := (le_abs_self _).trans h_le_8566
  have h_mem_588 : 0 ≤ B * |ConvexCoordinateChart| + T := add_nonneg (mul_nonneg hB (abs_nonneg _))
    ((abs_nonneg _).trans h_le_8566)
  have h_loc_17422 : B * Real.log |(discr L : ℝ)| + h_arg_1317 (finrank ℚ L) ≤ n * (B * X + (B * |ConvexCoordinateChart| + T)) := by
    have h1 : B * Real.log |(discr L : ℝ)| ≤ B * (n * X + ConvexCoordinateChart) := mul_le_mul_of_nonneg_left hdisc hB
    nlinarith
  have key : (n : EReal) * m.lang_silverman_constant ≤ ((n * (B * X + (B * |ConvexCoordinateChart| + T)) : ℝ) : EReal) :=
    hle.trans (hL.trans (EReal.coe_le_coe_iff.2 h_loc_17422))
  exact ereal_le_of_nat_mul_le (by linarith) key

theorem symplectic_block_matrix_identity (hD : period_point_open_set_condition)
    (hE : exists_coordinate_pullback_of_density) (hU : scheme_differential_condition)
    (blo_104 : scheme_derivation_condition) : period_uniformization_condition := by
  intro F _ A σ U t u N M hM hu hN
  exact ⟨hE hD F A σ U t u N M hM hu hN, hU F A σ U t u N M hM hu hN, blo_104 F A σ U t u N M hM hu hN⟩

theorem dedekind_of_differential_matrix (hD : period_point_open_set_condition) (hL : dedekind_extension_condition_8)
    (h_arg_10771 : finite_differential_hypothesis) (h_loc_22416 : finite_coordinate_differentiability)
    (h_loc_3274 : exponential_twist_translation_condition) (hqa : matrix_differential_condition_13)
    (hqb : polynomial_differential_condition_14) (hLP : periodic_entire_constancy) (coefficient_norm_4 : polynomial_differential_relation_1)
    (h_loc_14464 : matrix_derivation_condition) (h_loc_3728 : matrix_differential_relation)
    (h_arg_1353 : complex_matrix_relation) (hKC : complex_matrix_condition_3)
    (h_loc_11628 : complex_matrix_condition_7)
    (h_arg_5535 : complex_matrix_condition_21) (h_arg_3019 : matrix_derivative_condition)
    (hqc : polynomial_differential_condition) (hq : multivariate_derivative_condition_1)
    (h_arg_4561 : geometric_differentiability_condition) (h_arg_9516 : geometric_differential_condition_5)
    (h_arg_13625 : geometric_differential_condition) (hr : scheme_derivative_condition)
    (hc : scheme_differentiability_condition) : intermediate_field_condition_98 :=
  have hPQ := hq (hqa (h_loc_22416 h_arg_10771) h_loc_3274) hqb (hqc hLP coefficient_norm_4 (h_arg_3019 h_loc_14464 h_loc_3728 (h_arg_5535 h_arg_1353 (h_loc_11628 hKC))))
  have h_le_784 := hr hD (h_arg_13625 hD (h_arg_4561 hD) h_arg_9516)
  hc hL hPQ h_le_784

theorem dedekind_matrix_criterion (hθ : lang_silverman_constant_discr_bound) (h₁ : dedekind_field_condition_94)
    (hb : period_point_number_field_extension_condition) (hgen : intermediate_field_condition_98) (hD : period_point_open_set_condition)
    (hT : galois_extension_condition_1)
    (hL : dedekind_extension_condition_8) (hP : number_field_integrality_condition_6) (hN : period_variable_not_mem_relation_ideal)
    (hH : arithmetic_lattice_condition_1)
    (hE : exists_coordinate_pullback_of_density) (hU' : scheme_differential_compatibility)
    (hCD : affine_sections_complex_base_change_is_domain) (h_loc_8922 : scheme_condition_5) (h_arg_8679 : scheme_morphism_condition)
    (h_mem_412 : geometric_differential_condition_3) (h_loc_22387 : scheme_differential_condition_1)
    (h_loc_4021 : geometric_derivation_condition) (h_arg_7447 : scheme_fiber_condition)
    (h_arg_187 : geometric_span_condition) (blo_104 : scheme_differential_extension)
    (hd : period_evaluation_compositum_of_uniformization)
    (hm : dedekind_field_extension_condition) (he : sum_restricted_embeddings_eq_finrank_mul_sum) (hA : local_height_base_change_ramification_inertia)
    (hB : dedekind_number_field_condition_2) (hO : dedekind_coordinate_condition_4) (hU : arithmetic_model_condition_1)
    (h₅ : integral_coordinate_mem_base_field_range) (h_arg_9335 : period_matrix_condition_of_uniformization) : lang_silverman_bound_by_bad_primes :=
  have h_loc_752 := h_arg_7447 hCD (h_arg_8679 hCD h_loc_8922) (h_loc_4021 h_mem_412 h_loc_22387)
  have wed_100 := symplectic_block_matrix_identity hD hE (hU' hD) (blo_104 (h_arg_187 h_loc_752))
  dedekind_field_criterion_12 hθ h₁ (hd hL hP hN wed_100 hb hgen h₅)
    (integrality_of_field_conditions hO hm he (field_condition_of_integral_height_bounds hA hB))
    (height_one_condition_of_galois hU hT) h₅ (h_arg_9335 hL hH wed_100 hb h₅)

end w_arith.AbelianHeights_1
