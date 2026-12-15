import P.AnalyticFamilyDerivativeBound_M15482
import P.PolynomialMatrixDifferentiability_M75275
import P.StableFieldBound_M52484
import P.DotProductSingletonWords_M27608

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMatrix_4.P
open SiegelGeometry Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid)
variable {g : ℕ}

theorem exists_bounded_analytic_family (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (alg : exists_bounded_relation_for_ratio_and_exp) {M b : ℕ} (g_of_lefschetz_and_symmetric_operators : Num_100 g M b) :
    ∃ (φ : Option (is_compatible_lie_extension g M) → invariant_forms_submodule g → ℂ), ∃ δ s, (∀ a, φ (some a) = normalized_coordinate_ratio M a) ∧ BoundedAnalyticFamily M (E 2 b) φ (exists_bounded_degree_map M) δ (configuration_permutation_subgroup M) s := by
  classical
  have hM : RationalMatrixFamilyBounds g M := ⟨g_of_lefschetz_and_symmetric_operators.low, dvd_trans ⟨16, rfl⟩ g_of_lefschetz_and_symmetric_operators.dvd⟩
  obtain ⟨e1, e2, spe_100⟩ := eval_sum_smul_basis g M hM
  obtain ⟨ana_103, d⟩ := aev_100 g M hM
  have op : IsOpen (ReductionCompatible g) := (exists_eq_of_mixed_moments g).2.2.2.2.1
  have definable_vector_combination := g_of_lefschetz_and_symmetric_operators.exi_138
  have gb := g_of_lefschetz_and_symmetric_operators.standard_growth_le
  set N := Fintype.card (right_index_finset g)
  have hN : N ≤ g * g := by simpa using Fintype.card_subtype_le fun p : Fin g × Fin g => p.1 ≤ p.2
  have h_le_2509 : N * 200 ≤ b := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (g + g + 8) ≤ exists_ring_maps_with_nilpotent_images 2 (g + 8) := Nat.pow_le_pow_right two_pos (by
      show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (refinement_mono_left (show 2 ≤ 3 by norm_num) (g + 8)).trans (g_of_lefschetz_and_symmetric_operators.low.trans g_of_lefschetz_and_symmetric_operators.le.1)
    rw [pow_add, pow_add] at h2
    nlinarith
  have def_100 : ∀ {a}, a ≤ b * 9 → a ≤ E 2 b := fun h => up (valuation_comparison_of_relations definable_vector_combination (((Le.measure_singleton_eq_zero le_rfl).mul Le.exists_exponential_counting_parameters).hei_100 h))
  have exi_122 : 65536 ≤ b := definable_vector_combination
  let φ : Option (is_compatible_lie_extension g M) → invariant_forms_submodule g → ℂ := fun o => o.elim (fun v => (invariant_form_matrix M v).det⁻¹) (normalized_coordinate_ratio M)
  have weighted_product_pos_and_bound : ∀ {k f}, PadicComplexValuation (normalized_coordinate_ratio M) k f → PadicComplexValuation φ k f := fun h => h.rename some fun _ => rfl
  have pd : PadicComplexValuation (normalized_coordinate_ratio M) (N * 200) fun v => (invariant_form_matrix M v).det := PadicComplexValuation.det fun p k => (d p).2.1 k
  have measure_element : ∀ v ∈ ReductionCompatible g, (invariant_form_matrix M v).det ≠ 0 := fun v wed_100 => (spe_100 v wed_100).2.2.1
  have differential_lie_comparison_reindex : ∀ k p, PadicComplexValuation φ (1 + N * 200) fun v => (invariant_form_matrix M v)⁻¹ k p := fun k p =>
    ((PadicComplexValuation.exists_complex_lattice_realization (φ := φ) none).mul (weighted_product_pos_and_bound (PadicComplexValuation.det (A := fun v => (invariant_form_matrix M v).updateRow p (Pi.single k 1)) fun i j => by
      simp only [updateRow_apply]; split_ifs
      exacts [PadicComplexValuation.const _, (d i).2.1 j]))).congr fun v _ => algebraic_size_matrix_entry _ k p
  let δ : right_index_finset g → invariant_forms_submodule g → invariant_forms_submodule g := fun k v => ∑ p, (invariant_form_matrix M v)⁻¹ k p • vector_action_mul_apply M p v
  have fd : ∀ (f : invariant_forms_submodule g → ℂ) k v, fderiv ℂ f v (δ k v) = ∑ p, (invariant_form_matrix M v)⁻¹ k p * fderiv ℂ f v (vector_action_mul_apply M p v) := fun f k v => by
    simp only [δ, map_sum, map_smul, smul_eq_mul]
  have ad := (analytic_family_derivative_bound (X := 0) (b' := 0) op ana_103 (fun a => (PadicComplexValuation.const 0).congr fun _ _ => by simp) pd).1
  choose Ω h_arg_7639 h_mem_2487 using fun p => (d p).2.2
  refine ⟨φ, δ, fun v => (adjoint_relation_of_local_coordinates M v)⁻¹, fun _ => rfl, ?_, ?_, e1, fun k v wed_100 => ?_,
    fun a k => ?_, fun k => ⟨fun v => ∑ p, (invariant_form_matrix M v)⁻¹ k p • Ω p v, fun i j => ?_, fun v wed_100 i j => ?_⟩, fun v wed_100 => ?_,
    fun i j v wed_100 => ?_, ?_, fun c => ⟨some (.inl c), fun v wed_100 => ⟨inv_ne_zero (automorphic_norm_ne_zero_1 eval_sum_smul_basis hM wed_100 0), ?_⟩⟩⟩
  · have hm : M ^ (g + g) ≤ b := by rw [← two_mul]; exact g_of_lefschetz_and_symmetric_operators.le.2
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine up (valuation_comparison_of_relations definable_vector_combination ?_)
    repeat' first | exact Le.measure_singleton_eq_zero hm | exact Le.measure_singleton_eq_zero gb | (apply Le.bounded_projection_nat_cast; decide) | apply Le.add | apply Le.mul
  · rintro (_ | a)
    exacts [fun v wed_100 => (ad v wed_100).fun_inv (measure_element v wed_100), ana_103 a]
  · funext k'
    have := congrFun (congrFun (nonsing_inv_mul _ (measure_element v wed_100).isUnit) k) k'
    rw [Matrix.one_apply] at this
    rw [Pi.single_apply, if_congr eq_comm rfl rfl, ← this, Matrix.mul_apply]
    simp only [δ, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  · have : ∀ p, PadicComplexValuation φ (N * 200 + 200 + 2) fun v => fderiv ℂ (φ a) v (vector_action_mul_apply M p v) := fun p => by
      rcases a with _ | a
      · refine (((weighted_product_pos_and_bound (analytic_family_derivative_bound op ana_103 (d p).1 pd).2).mul ((PadicComplexValuation.exists_complex_lattice_realization none).mul (PadicComplexValuation.exists_complex_lattice_realization none))).exi_106).congr fun v wed_100 => ?_
        exact (has_matrix_derivative_at.comp ⟨ad v wed_100, rfl⟩ (analyticAt_inv (measure_element v wed_100)) (hasDerivAt_inv (measure_element v wed_100))).2.trans (by
          simp only [φ, Option.elim]; ring)
      · exact (weighted_product_pos_and_bound ((d p).1 a)).mono (by omega)
    exact ((PadicComplexValuation.pol_100 Finset.univ fun p => (differential_lie_comparison_reindex k p).mul (this p)).mono (def_100 (by omega))).congr fun v _ => fd _ k v
  · exact ((PadicComplexValuation.pol_100 Finset.univ fun p => (differential_lie_comparison_reindex k p).mul (weighted_product_pos_and_bound (h_arg_7639 p i j))).mono (def_100 (by omega))).congr fun v _ => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [fd, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [h_mem_2487 p v wed_100, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · have power_bounds_of_rank_le := (spe_100 v wed_100).2.1
    have h2 := mul_nonsing_inv _ power_bounds_of_rank_le.isUnit
    have h3 : (transpose_pair_matrix_mul_self M v)⁻¹ᵀ * (transpose_pair_matrix_mul_self M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have hm : (local_number_field_estimate M v)ᵀ = local_number_field_estimate M v := by ext i j; simp [local_number_field_estimate, mul_comm]
    refine ⟨SymplecticGroup.mem_iff'.1 (mul_mem (mul_mem ?_ ?_) ?_), ?_, ?_⟩
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, succ_above_approximation]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, hm]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, h2, h3]
    · simp [configuration_permutation_subgroup, fromBlocks_multiply]
    · simpa [configuration_permutation_subgroup, fromBlocks_multiply] using power_bounds_of_rank_le
  · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := e2 i j v wed_100
    have : (4 : ℝ) ≤ E 2 b := by exact_mod_cast def_100 (a := 4) (by omega)
    exact ⟨shifted_commutator_sandwich_eq_zero, mul_106.trans this, fun Δ => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection Δ).trans
      (mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity))⟩
  · rintro (_ | a)
    · obtain ⟨P, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := alg g M b g_of_lefschetz_and_symmetric_operators _ _ (PadicComplexValuation.const 1) (pd.mono h_le_2509) measure_element
      exact ⟨P, shifted_commutator_sandwich_eq_zero, up mul_106, fun v wed_100 => by have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection v wed_100; simp only [one_div] at this; exact this⟩
    · obtain ⟨P, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := alg g M b g_of_lefschetz_and_symmetric_operators _ _ ((PadicComplexValuation.exists_complex_lattice_realization a).mono (by omega)) (PadicComplexValuation.const 1) fun _ _ => one_ne_zero
      exact ⟨P, shifted_commutator_sandwich_eq_zero, up mul_106, fun v wed_100 => by have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection v wed_100; simp only [div_one] at this; exact this⟩
  · rw [← ((exists_eq_of_mixed_moments g).2.2.2.2.2.2.2 M c v).2.1, mul_comm]; rfl

theorem block_entry_formulas (M : ℕ) (v : invariant_forms_submodule g) (i j : Fin g) : transpose_pair_matrix_mul_self M v i j = configuration_permutation_subgroup M v (.inr j) (.inr i) ∧
    transfer_derivation_bounds M v i j = (2 * Real.pi * I)⁻¹ * ((configuration_permutation_subgroup M v).toBlocks₂₂.det⁻¹ * ((configuration_permutation_subgroup M v).toBlocks₂₂.adjugate * (configuration_permutation_subgroup M v).toBlocks₂₁) i j) := by
  have a : (configuration_permutation_subgroup M v).toBlocks₂₂ = (transpose_pair_matrix_mul_self M v)ᵀ := by simp [configuration_permutation_subgroup, fromBlocks_multiply]
  have b : (configuration_permutation_subgroup M v).toBlocks₂₁ = (2 * Real.pi * I : ℂ) • (local_number_field_estimate M v * (transpose_pair_matrix_mul_self M v)⁻¹) := by simp [configuration_permutation_subgroup, fromBlocks_multiply]
  refine ⟨(congrFun₂ a j i).symm, ?_⟩
  rw [a, b, transfer_derivation_bounds, transpose_nonsing_inv, Matrix.mul_assoc, Matrix.inv_def (transpose_pair_matrix_mul_self M v)ᵀ, Ring.inverse_eq_inv', Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm,
    inv_mul_cancel_left₀ two_pi_I_ne_zero]

end PolynomialMatrix_4.P

namespace differentiable_function_integral_estimate.C
open SiegelGeometry PolynomialMatrix_4 PolynomialMatrix_4.P PolynomialMatrix_4.AnalyticDegreeBounds Matrix
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym)

theorem sym_injective_1 {g : ℕ} {u v : invariant_forms_submodule g} (e : sym u = sym v) : u = v :=
  funext fun p => (norm_sym_entry_le _ p.2).symm.trans ((congrFun₂ e _ _).trans (norm_sym_entry_le _ p.2))

theorem combined_theta_reduction_compatible {g : ℕ} (t : AnalyticDegreeBounds.BoundedCoefficientFamily g → ℝ) : exists_combined_theta_data t ∈ ReductionCompatible g := (exists_reduced_jet_bound (Metric.mem_closedBall_self (by positivity))).1

theorem mem_reduction_compatible_of_sym (g : ℕ) (v : invariant_forms_submodule g) (h : is_reduced_period_matrix (sym v)) : v ∈ ReductionCompatible g := by
  obtain ⟨t, e⟩ := exists_preimage_under_symmetrization (ψ := fun _ => 0) (T := exists_combined_theta_data) (fun p u _ => ⟨analyticAt_const, by simp, fun Δ => by
    rw [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)⟩) (fun t => ⟨combined_theta_reduction_compatible t, add_zero _⟩) h
  exact sym_injective_1 e ▸ combined_theta_reduction_compatible t

theorem finite_list_of_derivative_bounds (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (alg : exists_bounded_relation_for_ratio_and_exp) (derivative_condition_of_polynomial_bounds : analytic_derivative_condition_17) : differentiable_chart_condition := by
  refine ⟨mem_reduction_compatible_of_sym, fun g M b₀ g_of_lefschetz_and_symmetric_operators => ?_⟩
  obtain ⟨dot_product_ad_eq, adj, lin, -, h_loc_1412⟩ := analytic_function_continuity_condition.all
  obtain ⟨φ, δ, s, hφ, h⟩ := exists_bounded_analytic_family exists_eq_of_mixed_moments eval_sum_smul_basis aev_100 alg g_of_lefschetz_and_symmetric_operators
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := factorial_growth_estimate_1 (exists_alg_hom_of_relations 2 (g_of_lefschetz_and_symmetric_operators.low.trans g_of_lefschetz_and_symmetric_operators.le.1))
  have definable_vector_combination : 65536 ≤ E 2 b₀ := g_of_lefschetz_and_symmetric_operators.exi_138.E 2
  have par_102 : E (1 + 2) b₀ ≤ E 4 b₀ := up le_rfl
  rw [exp_iterate_add] at polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube
  change _ ≤ E 3 b₀ at polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube
  change E 3 b₀ ≤ _ at par_102
  generalize E 3 b₀ = B at polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube par_102 ⊢
  generalize E 4 b₀ = B' at par_102 ⊢
  generalize E 2 b₀ = b at h n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube definable_vector_combination
  have evr_100 : 500 * b ≤ B := by nlinarith
  obtain ⟨T, Adj_100, monomial_parameter_count_condition, AnalyticAutomorphyFactor, Ti, converges_adically, automorphy_factor_submodule⟩ := stable_field_bound h.small h.dual
  obtain ⟨L₁, a1, a2, a3, le_one_sub_inv_mul⟩ := rational_function_derivation_identity dot_product_ad_eq adj h_loc_1412 h n1 polynomial_bound_by_sixth_power Adj_100 monomial_parameter_count_condition converges_adically
  obtain ⟨L₂, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := rat_func_derivation_identity lin h_loc_1412 h n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube Adj_100 monomial_parameter_count_condition converges_adically (fun t ξ =>
    have k := fun l => Finset.single_le_sum (f := fun l => |fderiv ℝ (pro_100 g l) t ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    automorphy_factor_submodule t ξ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun p => k (.inl p)) (fun i j => k (.inr (.inl (i, j))))
      fun i => k (.inr (.inr i))) a1 a2 a3 le_one_sub_inv_mul
  have g2 : ∀ i j, satisfies_lie_constraints L₂ 4 fun t => (configuration_permutation_subgroup M (T t)).toBlocks₂₂ i j := fun i j => c2 _ _
  have sp := fun t => (h.sp _ (monomial_parameter_count_condition t).1).2
  obtain ⟨L₃, d1, d2, d3, analytic_complexity_bound⟩ := exists_extension_with_inverse_constraints adj h_loc_1412 (by omega) (show 4 * b ≤ B by omega)
    (divisor_bound_mono (lie_constraints_det g2) (by rw [Fintype.card_fin]; omega)) (fun t => (sp t).2) curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation
  refine ⟨AnalyticDegreeBounds.BoundedCoefficientFamily g, inferInstance, inferInstance, L₃, T, by rw [Fintype.card_sum, two_mul], analytic_complexity_bound, fun f hf => (d3 f hf).1,
    fun t => ⟨(monomial_parameter_count_condition t).1, Ti t⟩, fun v wed_100 => (AnalyticAutomorphyFactor _ wed_100).imp fun _ => sym_injective_1, fun p => ?_, fun a => ?_⟩
  · have e : ∀ t, T t p = ((configuration_permutation_subgroup M (T t)).toBlocks₂₂.det)⁻¹ *
        ((configuration_permutation_subgroup M (T t)).toBlocks₁₂ * (configuration_permutation_subgroup M (T t)).toBlocks₂₂.adjugate) p.1.1 p.1.2 := fun t => by
      rw [(sp t).1, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (sp t).2, norm_sym_entry_le _ p.2]
    rw [funext e]
    exact divisor_bound_mono (degree_bound_mul d2 (satisfies_lie_constraints_mono d1 (lie_constraints_mul (fun i j => c2 (.inl i) (.inr j)) (lie_constraints_adjugate g2) _ _)))
      (by rw [Fintype.card_fin]; omega)
  · obtain ⟨P, p1, p2⟩ := derivative_condition_of_polynomial_bounds g M ⟨g_of_lefschetz_and_symmetric_operators.low, dvd_trans ⟨16, rfl⟩ g_of_lefschetz_and_symmetric_operators.dvd⟩ a.1 a.2.1 a.2.2 none none
    have e : ∀ t, local_congruence_of_intertwining M a (T t, 0) = MvPolynomial.eval (fun c => invariant_form_functional M c (T t)) P := fun t => by
      rw [← p2 _ (monomial_parameter_count_condition t).1]
      simp only [local_congruence_of_intertwining, specialize_integer_variables, dotProduct_zero, Complex.exp_zero, mul_one, show ∀ u, exi_136 (g := g) none u = 1 from fun _ => rfl]
    rw [funext e]
    refine divisor_bound_mono ((h_loc_1412 _ L₃ (5 * b) 100 0 0).2.2.2.1 _ (fun c t => invariant_form_functional M c (T t)) P ?_ p1) (by omega)
    rintro (c | c | c)
    · exact divisor_bound_mono (satisfies_lie_constraints_mono d1 (satisfies_lie_constraints_mono c1 (hφ c ▸ a2 (some c)))) (by omega)
    · simp only [invariant_form_functional, Sum.elim_inr, Sum.elim_inl, (block_entry_formulas M _ c.1 c.2).1]
      exact divisor_bound_mono (satisfies_lie_constraints_mono d1 (c2 _ _)) (by omega)
    · simp only [invariant_form_functional, Sum.elim_inr, (block_entry_formulas M _ c.1 c.2).2]
      exact divisor_bound_mono (closed_under_const_mul _ (degree_bound_mul d2 (satisfies_lie_constraints_mono d1 (lie_constraints_mul (lie_constraints_adjugate g2) (fun i j => c2 (.inr i) (.inl j)) _ _))))
        (by rw [Fintype.card_fin]; omega)

end differentiable_function_integral_estimate.C
