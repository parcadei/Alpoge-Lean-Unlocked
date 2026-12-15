import P.ExistsQuarticDuplicationMatrix_M93528
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.StandardDeterminantEquations_M22567
import P.MatrixMembershipDescentOfFieldMap_M02416
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.ValuedPolynomialModules
open Matrix finite_scale_index.L binary_lie_comparison_property IsLocalRing
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open RankedValueSpace (IsTerm)
variable {n l : ℕ} {H : WeightedLieBasis n l} {Λ : IntegralLieBracketBasis l} {p ε : ℕ} {K F : Type} [Field K] [Field F] {ϱ h_loc_11591 t : transform_compatible n F}
variable (E : IsTerm p ε K F)
theorem integral_domain_valuation_estimate : RankedValueSpace.matrix_valuation_condition_2 := fun la ta n l H σ => by
  obtain ⟨c0, p0, h0⟩ := σ.standard_determinant_equations
  obtain ⟨c1, -, h1⟩ := la n l H σ
  obtain ⟨c2, -, h2⟩ := ta n l H σ
  refine ⟨c0 + c1 + c2, by omega, fun Λ p ε K F _ _ E μ b ϱ hp c hb bs h d a => ?_⟩
  have pr := E.valuation_of_independent_coordinates.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => eventually_distance_bound_of_rationality E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : PolynomialMatrixConditions H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have h_loc_13039 := (preserves_sum_symplectic_forms E γ).d.toPairedRepresentationBounds
  have h_loc_14258 := (pol_113 E γ).d.toPairedRepresentationBounds
  have h_loc_18904 := valuation_matrix_structure E γ
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := inv_mem_and_mul_eq_one h_loc_14258 h
  obtain ⟨w, m, hw, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, ⟨s, s1, w', s2, mul_vec_eq_zero_of_det_ne_zero⟩, g, symmetric_shear_conjugation, ν, hν, ⟨k, shifted_commutator_sandwich_eq_zero, r⟩, y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := compare_etale_solutions E γ
    (reduction_to_complete_local_rings E γ (u c2 (by omega)) (eventually_distance_bound_of_rationality E (Nat.coprime_of_lt_prime E.valuation_of_independent_coordinates.2.2.2.2.2.ne' (by omega) pr).symm) h2)
    (local_transfer_of_factorial_unit E γ (u c1 (by omega)) h1) (by omega) c hb bs h r2 d (a _ (.inl rfl)) (a _ (.inr rfl))
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := inv_mem_and_mul_eq_one h_loc_13039 symmetric_shear_conjugation
  obtain ⟨mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := inv_mem_and_mul_eq_one h_loc_14258 shifted_commutator_sandwich_eq_zero
  have h_loc_8123 := mul_reverse_mul_eq_one (rpow_two_div_eq (H := H) ν E.v) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have r' : ϱ⁻¹ = k⁻¹ * H.exists_uniform_valuation_bound_of_is_algebraic (-ν) E.v * g⁻¹.map E.ι := inv_eq_right_inv (r ▸ mul_reverse_mul_eq_one (map_mul_eq_one_1 E.ι g2) h_loc_8123)
  obtain ⟨t, t1, t2, k₀, matrix_submodule_bound_combined, integral_base_of_positive_level, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := o097893 E h_loc_8123 (w := w) (by
    rwa [r', r, Matrix.map_mul, OrthogonalParitySystem, mul_assoc, analytic_growth_of_local_bounds (map_mul_eq_one_1 E.ι lift_compatibility_of_intertwining)] at hw) γ hν shifted_commutator_sandwich_eq_zero rfl m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply (fun i f => f.2) (by omega)
  replace matrix_submodule_bound_combined := filtration_antitone inf_le_left matrix_submodule_bound_combined
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := inv_mem_and_mul_eq_one h_loc_13039 (mul_mem matrix_submodule_bound_combined s1)
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → M.map E.σ ∈ G H Λ E.W.toSubring := map_mem_of_maps_to_subring (E.σ : K →+* K) h_loc_13039.two (sigma_mem_subring E)
  have pl : ∀ j ∈ G H Λ (⊤ : Subring K), IterateGrowthBounds E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 →
      (g * (k₀ * s))⁻¹ * j * (g * (k₀ * s)) ∈ G H Λ E.W.toSubring := fun j a b => by
    have := mul_mem (mul_mem bracket_quadratic_form_le (plane_curve_parametrization_sum E γ hν (mul_mem (mul_mem g1 a) symmetric_shear_conjugation) (by
      have := b.exists_alg_equiv_of_fixed_values (mem_matrix_set_of_mem_group h_loc_18904 shifted_commutator_sandwich_eq_zero) (mem_matrix_set_of_mem_group h_loc_18904 mul_106)
      rw [mul_one, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, r', r] at this
      simpa only [multilinear_map_list_sum, Matrix.map_mul, mul_assoc, analytic_growth_of_local_bounds ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_one] using this))) (mul_mem matrix_submodule_bound_combined s1)
    rw [Matrix.mul_inv_rev g]
    simpa only [mul_assoc] using this
  have h1 := mul_mem symmetric_shear_conjugation (g_mono_of_inseparable_residue_comparison le_top (mul_mem matrix_submodule_bound_combined s1))
  have f : b * g = y * g * t := map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ add_le_mul_add_div).mul_left_cancel
    ((IsUnit.of_mul_eq_one _ h_loc_8123).mul_right_cancel (show ϱ⁻¹ * Matrix.map _ _ * _ = ϱ⁻¹ * Matrix.map _ _ * _ by
      rw [Matrix.map_mul, ← mul_assoc ϱ⁻¹, mul_assoc _ (g.map _), ← r, ← h_le_4472, Matrix.map_mul, Matrix.map_mul, t2, mul_assoc ϱ⁻¹ _ (_ * k),
        mul_assoc _ _ (_ * k), mul_assoc _ _ (_ * k), mul_eq_one_comm.1 h_loc_8123, mul_one, ← mul_assoc (_ * g.map _), mul_assoc _ (g.map _), ← r]
      simp only [mul_assoc])))
  obtain ⟨determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators⟩ := inv_mem_and_mul_eq_one h_loc_14258 (map_mem_valuation_group E γ s1)
  have inv_seven_mem_valuation_subring : Mat_100 H w' (s.map E.ι) := fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero
  refine ⟨_, h1, ⟨_, mul_mem (mul_mem bracket_quadratic_form_le mixed_anticommutator_eq_scaled_delta) (sg (mul_mem (filtration_antitone inf_le_left integral_base_of_positive_level) s1)), ?_⟩, mem_matrix_set_iff (A := E.O.toSubring)
    (M := (p : F) • _).1 ?_, fun j a b => pl j a (correction_integrality_iff_growth.1 b), twisted_conjugation_group_condition E γ h h1 (a _ (.inl rfl)) bs ?_ y2 h_le_4472 pl rfl, s.map E.ι,
    ⟨g_mono_of_inseparable_residue_comparison le_top (map_mem_valuation_group E γ s1), fun j f => (inv_seven_mem_valuation_subring.ex h_loc_14258 (map_mem_valuation_group E γ s1) j).imp fun i e => inv_seven_mem_valuation_subring.homogeneous_gradient_estimate f e.1⟩, _,
    mul_mem (mul_mem (map_mem_valuation_group E γ bracket_quadratic_form_le) (filtration_antitone inf_le_left map_zeta_ratio_inv_action)) (map_mem_valuation_group E γ s1), correction_integrality_iff_growth.2 ?_, ?_⟩
  · rw [← filtration_map_fixed E μ, Matrix.mul_inv_rev g, ← bs]
    simp only [mul_assoc, ← Matrix.map_mul, s2.exists_uniform_valuation_bound_of_is_algebraic mul_vec_eq_zero_of_det_ne_zero, analytic_growth_of_local_bounds (weight_neg_mul_weight _ _)]
    rw [← mul_assoc b, f, mul_assoc, mul_assoc]
  · rw [r', Matrix.map_mul, mul_assoc, analytic_growth_of_local_bounds (map_mul_eq_one_1 E.ι lift_compatibility_of_intertwining), ← smul_mul_assoc, ← mul_smul_comm]
    refine mul_mem (mul_mem (mem_matrix_set_of_mem_group h_loc_18904 mul_106) (mem_matrix_set_iff.2 fun i j => ?_)) (mem_matrix_set_of_mem_group h_loc_18904 (map_mem_valuation_group E γ (mul_mem matrix_submodule_bound_combined s1)))
    rw [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, ← E.valuation_of_independent_coordinates.2.2.2.1, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
      exact ((valuation_ideal_data_of_condition E.valuation_of_independent_coordinates.2.1).pow _).2 (by rw [dotProduct_neg]; have := abs_le.1 (hν i); omega)
    · simp
  · rw [Matrix.mul_inv_rev g]
    simpa only [Matrix.map_mul, mul_assoc] using mul_mem (mul_mem bracket_quadratic_form_le mixed_anticommutator_eq_scaled_delta) (sg (mul_mem matrix_submodule_bound_combined s1))
  · have := determinant_product_equations_of_fintype.exists_alg_equiv_of_fixed_values (mem_matrix_set_of_mem_group h_loc_18904 (map_mem_valuation_group E γ bracket_quadratic_form_le)) (mem_matrix_set_of_mem_group h_loc_18904 (map_mem_valuation_group E γ s1))
    rwa [mul_assoc _ (k₀.map _), ← Matrix.map_mul, map_mul_eq_one_1 E.ι eva_104] at this
  · convert weight_inequality_of_eventual_comparison inv_seven_mem_valuation_subring det_102 unit_equation_ratio_height_le mul_vec_eq_zero_of_det_ne_zero using 1
    rw [Matrix.mul_inv_rev ϱ, r', Matrix.map_mul]
    generalize k₀ * s = x at definable_formula_exists_arrays
    simp only [mul_assoc, analytic_growth_of_local_bounds (map_mul_eq_one_1 E.ι lift_compatibility_of_intertwining), analytic_growth_of_local_bounds (map_mul_eq_one_1 E.ι definable_formula_exists_arrays)]
end finite_scale_index.growth_subalgebra.ValuedPolynomialModules
