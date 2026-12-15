import P.SpecializeRenameEqAevalMap_M06571
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
local instance (priority := 500) PolynomialMethods.FiniteVariableFamily.h_arg_8591 {Sₜ h_arg_4810} {h_arg_1623 : Type} {h_arg_14485 : h_arg_1623 → ℝ} {n : h_arg_1623 → ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => delta% finite_scale_index.polynomial_differentiation_condition_1.U.e2 (n h_arg_2744)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => finite_scale_index.polynomial_differentiation_condition_1.U.e2 (n h_arg_2744)) h_arg_4810 := h_arg_10291
local instance (priority := 500) PolynomialMethods.FiniteVariableFamily.h_arg_1537 {Sₜ h_arg_4810} {h_arg_1623 : Type} {h_arg_14485 : h_arg_1623 → ℝ} {n : h_arg_1623 → ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => delta% finite_scale_index.polynomial_differentiation_condition_1.U.spe_100 (n h_arg_2744)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => finite_scale_index.polynomial_differentiation_condition_1.U.spe_100 (n h_arg_2744)) h_arg_4810 := h_arg_10291
local instance (priority := 500) PolynomialMethods.FiniteVariableFamily.h_arg_13258 {Sₜ h_arg_4810} {h_arg_1623 : Type} {h_arg_14485 : h_arg_1623 → ℝ} {n : h_arg_1623 → ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => delta% finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation (n h_arg_2744)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation (n h_arg_2744)) h_arg_4810 := h_arg_10291
local instance PolynomialMethods.FiniteVariableFamily.h_arg_3454 {Sₜ h_arg_4810} {n : ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (delta% finite_scale_index.polynomial_differentiation_condition_1.U.e2 n)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (finite_scale_index.polynomial_differentiation_condition_1.U.e2 n)) h_arg_4810 := h_arg_10291
local instance PolynomialMethods.FiniteVariableFamily.h_arg_162 {Sₜ h_arg_4810} {n : ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (delta% finite_scale_index.polynomial_differentiation_condition_1.U.spe_100 n)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (finite_scale_index.polynomial_differentiation_condition_1.U.spe_100 n)) h_arg_4810 := h_arg_10291
local instance PolynomialMethods.FiniteVariableFamily.h_arg_9637 {Sₜ h_arg_4810} {n : ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (delta% finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation n)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation n)) h_arg_4810 := h_arg_10291
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix finite_scale_index.L
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses SubspaceDivisorData GermExpressionBound valuative_differential_condition)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates BoundedLieFiltration Dual OrbitChartFamily PolynomialExpressionBound transfer_invariant_valuation_predicate mem_orbit_chart_family_iff orbit_chart_family_le orbit_chart_family_antitone mem_orbit_chart_family_self approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift matrix_family_regular_at quotient_mk_eq_of_eventually_eq exists_image_pair_of_cartier)
open scoped N.monodromy_comparison_condition
open N.A (indexed_subspace intertwiner_subalgebra ev mem_matrix_space_eval uniformized_torsion_subgroup IndicatorDecomposition matrix_transform_compatible GradedDomain)
open Module (finrank)
variable {n : ℕ} {D : IsHypersurfacePresentation} {x u E w h : complex_coordinate_condition D.n ℝ} {P : matrix_transformation_group D.n} {T : ℝ} {S : Submodule ℝ (complex_coordinate_condition D.n ℝ)}
theorem submodule_log_bound : differential_basis_criterion := fun n => by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 + (n + n + spe_100 n) + 1 + 1 := ⟨_, rfl⟩
  try have h_loc_15278 := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq hδ
  refine ⟨2 * δ + 3 * n + 14, by omega, fun D l T C y x h s τ κ C0 g exists_valuation_comparison_family => ?_⟩
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := exists_bounded_witt_lift g
  have M := (auxiliary_minor_bound D).minimal_prime_eq_ker_aeval x B.1
  have C := Z.C
  have t := B.2.1
  have symmetric_shear_conjugation := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith))
  obtain ⟨φ, r⟩ := N.monodromy_comparison_condition.definable_coordinate_bounds (D := D)
  obtain ⟨_, e, b, -, O, F, -, evr_100, blm_100, def_100⟩ := (auxiliary_minor_bound D).valuation_comparison_of_linear_forms r Z.F Z.D
    (fun b => orbit_chart_restriction (P := P) a b ▸ fun φ _ m => rational_cast_mem_real_span (mem_real_span_of_rational_duals.1 m φ)) B.1
  obtain ⟨st, weighted_product_pos_and_bound⟩ := def_100 Finset.univ (by simp)
  have R := O.exi_200 M F Finset.univ
  have differential_subsystem_condition := F.differential_subsystem_condition Finset.univ
  have e1 : ∑ i, e i ∈ OrbitChartFamily (exists_common_pullback_ring P) a 1 := sum_mem fun i _ => orbit_chart_family_antitone (evr_100 i).1 (evr_100 i).2.2.1
  replace blm_100 := blm_100.1
  rw [Finset.sum_add_distrib, ← map_sum] at blm_100
  generalize ∑ i, e i = E, N.A.DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e (coordinate_field_condition_matrix D x ∘ e) Finset.univ = w at R differential_subsystem_condition st weighted_product_pos_and_bound e1 blm_100
  have com_109 : ∀ j, coordinate_field_condition_matrix D x (κ j) = -κ j := fun j => mem_positive_part_iff.1 (exists_valuation_comparison_family.pos j).2.2.1
  obtain ⟨ε, f1, f2⟩ := N.A.exists_homogeneous_of_bounded_polynomial M (τ := τ) com_109 (fun j => by
    have := (exists_valuation_comparison_family.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) exists_valuation_comparison_family.mul_vec_eq_zero_iff_of_intertwining
  rw [← exists_valuation_comparison_family.sum] at f1 f2
  have key : ∀ g, N.ProductFieldAutomorphism D g → g *ᵥ x = x → g *ᵥ h = h → g *ᵥ ∑ j, ε j = E := fun g u p q => by
    refine N.A.lift_unique_of_jacobian C Z.F Z.D ?_ e1 (Z.homogeneous_pullback_vanishing symmetric_shear_conjugation ?_) blm_100
    · rw [mulVec_sum]
      exact sum_mem fun j _ => (Z.localized_indicator_weight_sub_eq (by rw [← mulVec_smul, ← (f1 j).1, map_commutator_expansion_1 u, q]) (exists_valuation_comparison_family.pos j).1).1
    · have := congrArg (g *ᵥ ·) f2
      simpa only [map_commutator_expansion_1 u, q, mulVec_zero, mulVec_sub, mulVec_add, ← coordinate_matrix_equivariant u, p] using this
  have e0 := key 1 ⟨by simp, fun _ => by simp⟩ (one_mulVec _) (one_mulVec _)
  rw [one_mulVec] at e0
  rw [e0] at key
  have sq : ∀ v, coordinate_field_condition_matrix D x v = -v → ⁅⁅v, x⁆, x⁆ = -v := fun v p => by
    rw [← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact adjoint_condition_iff.1 p
  have valuation_specialization_of_integral_generator : coordinate_field_condition_matrix D x (∑ j, κ j) = -∑ j, κ j := by simp only [map_sum, com_109, Finset.sum_neg_distrib]
  have e2 : E - coordinate_field_condition_matrix D x E = ⁅∑ j, κ j, x⁆ := by
    rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
    exact Finset.sum_congr rfl fun j _ => (f1 j).2
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have analytic_at_of_local_condition := (R.analytic_at_of_local_condition M (mem_matrix_space_eval.2 R.top)).2
    have l1 := congrArg (coordinate_field_condition_matrix D x) analytic_at_of_local_condition
    have exists_square_decomposition_of_quartic := sq _ valuation_specialization_of_integral_generator
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← e2, sub_lie, analytic_at_of_local_condition, l1] at exists_square_decomposition_of_quartic
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • exists_square_decomposition_of_quartic
  have G := gen Z B l R differential_subsystem_condition st weighted_product_pos_and_bound
  have sum_vanishes_iff_on_uniqueness_sets : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ ⁅∑ j, κ j, v⁆ = v := fun v => by
    rw [mem_matrix_space_eval, smul_lie, smul_right_inj (two_ne_zero' ℝ)]
  have p : (0 : ℝ) < T ^ (2 + (δ + n) + 1) := by positivity
  obtain ⟨m, ν, li, sp, galois_valuation_estimate⟩ := exists_independent_spanning_family_1 B.1 l t ((N.A.indexed_subspace_extremes M R differential_subsystem_condition).2.2 ▸ G 2)
    (Submodule.smul_mem _ (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) (mem_matrix_space_eval.2 R.top))
  rw [← hδ] at galois_valuation_estimate
  have indexed_univariate_polynomial := (quadratic_value_le_dimension (mem_homogeneous_system_1 B.1)).trans (nat_cast_le_pow_of_le l t)
  have t2 := pow_le_pow_left₀ zero_le_two t 2
  have nm : ∀ j, projective_line_zero_count (ν j) ∈ ev _ 2 := fun j => sp.ge (Submodule.subset_span ⟨j, rfl⟩)
  have cn := fun j => (zero_free_polydisc_mul t t2 (zero_free_polydisc_mul t (galois_valuation_estimate j) indexed_univariate_polynomial (C.dot_mul_vec_nonneg_of_mem _)) (mul_nonneg (C.dot_mul_vec_nonneg_of_mem _) (C.dot_mul_vec_nonneg_of_mem _))).trans_lt
    ((pow_lt_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul (T : ℝ) (2 + (δ + n) + 1) 2))
  have padic_valuation_scale : ∀ j, 𝐐[D, x] (projective_line_zero_count (ν j)) (projective_line_zero_count (ν j)) ≤ T ^ (2 * δ + 3 * n + 8 + 1 + 1) := fun j => by
    have d := zero_free_polydisc_add t (i := 2 * δ + 3 * n + 8) ((galois_valuation_estimate j).trans (pow_le_restrict_scalars t (by omega))) ((zero_free_polydisc_mul t (zero_free_polydisc_mul t t2 (sq_le_pow_add_of_le_pow t p.le le_rfl) (sq_nonneg _))
      ((R.matrix_intertwines_complexification M).trans indexed_univariate_polynomial) (C.dot_mul_vec_nonneg_of_mem _)).trans (pow_le_restrict_scalars t (by omega)))
    have := C.quadratic_add_rat_smul (projective_line_zero_count (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E) ((-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E)
    rw [sub_add_cancel, approximate_quadratic_form_smul_diag, mul_pow, neg_sq] at this
    linarith [zero_free_polydisc_add t d d]
  refine ⟨fun j => (Z.localized_indicator_weight_sub_eq (f1 j).1 (exists_valuation_comparison_family.pos j).1).2 fun z => (exists_valuation_comparison_family.pos j).2.1 (neg_eq_zero.1 ?_), fun μ => ?_,
    ⟨filtered_independent_frame B.1 R Z.F Z.D st li fun j => (N.A.mem_torsion_of_quadratic_bound M R p (nm j) (by linarith [cn j])).1, ⟨⟨B.1, (mem_fiber_iff (mem_homogeneous_system_1 B.1)).2 valuation_specialization_of_integral_generator⟩, ?_,
      by simpa only [Pi.one_apply, one_smul] using exists_valuation_comparison_family.differential_bound_of_chart_power 1, fun v => (sum_vanishes_iff_on_uniqueness_sets v).symm.trans (SetLike.ext_iff.1 sp v)⟩,
        fun j => (quadratic_form_eq_neg_dot_product _ _).trans_le ((padic_valuation_scale j).trans (pow_le_restrict_scalars t (by omega)))⟩, fun α s0 u mem_subfield_of_algebraic_sequence ⟨q, q0, bracket_quadratic_form_le, d⟩ triple_sub_one_mul_eq_zero u4 => ?_⟩
  · rw [← sq _ (com_109 j), ← (f1 j).2, z, map_zero, sub_zero, zero_lie]
  · obtain ⟨S, s1, s2⟩ := G ⌈2 * μ⌉
    refine ⟨projective_line_zero_count ⁻¹' S, fun v m => (quadratic_form_eq_neg_dot_product _ _).trans_le ((s1 _ m).2.trans (pow_le_restrict_scalars t (by omega))), (N.A.i_sup_eigenspaces_eq_scaled_filtration differential_subsystem_condition μ).trans ?_⟩
    rw [s2, Set.image_preimage_eq_of_subset (f := projective_line_zero_count) fun v m => (s1 v m).1]
  · have shifted_commutator_sandwich_eq_zero := (sum_vanishes_iff_on_uniqueness_sets E).1 (mem_matrix_space_eval.2 R.top)
    have mul_106 := C.bracket_involution_eigenvector valuation_specialization_of_integral_generator (shifted_commutator_sandwich_eq_zero.trans (one_smul ℝ E).symm)
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    show ⁅∑ j, κ j, ⁅∑ j, κ j, ⁅∑ j, κ j, x⁆⁆⁆ = ⁅∑ j, κ j, x⁆
    simp only [← e2, lie_sub, shifted_commutator_sandwich_eq_zero, mul_106, neg_one_smul, lie_neg, neg_neg]
  replace triple_sub_one_mul_eq_zero : bifiltration_and_deriv_compatibility_of_over α *ᵥ x = x := triple_sub_one_mul_eq_zero
  have a1 := key _ u.1 triple_sub_one_mul_eq_zero u4
  have a2 : ∀ v, 𝐐[D, x] (v + bifiltration_and_deriv_compatibility_of_over α *ᵥ v) (v + bifiltration_and_deriv_compatibility_of_over α *ᵥ v) ≤ 4 * 𝐐[D, x] v v := fun v => by
    have := quadratic_form_map_mul_vec u.1 x v v
    rw [triple_sub_one_mul_eq_zero] at this
    linarith [C.quadratic_add_rat_smul v (bifiltration_and_deriv_compatibility_of_over α *ᵥ v)]
  have a3 : bifiltration_and_deriv_compatibility_of_over α *ᵥ (2 : ℝ) • ∑ j, κ j = (2 : ℝ) • ∑ j, κ j := by rw [R.eq, mulVec_smul, map_commutator_expansion_1 u.1, ← coordinate_matrix_equivariant u.1, triple_sub_one_mul_eq_zero, a1]
  have inverse_matrix_relations : E ≠ 0 := fun z => (exists_valuation_comparison_family.pos ⟨0, s0⟩).2.1 (neg_eq_zero.1 (by
    have shifted_commutator_sandwich_eq_zero := (exists_valuation_comparison_family.pos ⟨0, s0⟩).2.2.2
    have mul_106 := congrArg (⁅κ ⟨0, s0⟩, ·⁆) e2
    simp only [z, map_zero, sub_zero, lie_zero, sum_lie, lie_sum] at mul_106
    replace mul_106 := mul_106.trans (Finset.sum_eq_single ⟨0, s0⟩ (fun j _ v => (exists_valuation_comparison_family.mul_vec_eq_zero_iff_of_intertwining ⟨0, s0⟩ j v.symm).2) (by simp))
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at shifted_commutator_sandwich_eq_zero
    rw [← sq _ (com_109 _), ← show ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, x⁆⁆⁆ = ⁅κ ⟨0, s0⟩, x⁆ from shifted_commutator_sandwich_eq_zero, ← mul_106, lie_zero, zero_lie]))
  obtain ⟨j⟩ : Nonempty (Fin m) := not_isEmpty_iff.1 fun _ => inverse_matrix_relations (by
    simpa only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] using sp.le (mem_matrix_space_eval.2 R.top))
  obtain ⟨V, hV⟩ := add_mem (smul_mem_laurent_space (c := q) ⟨q, rfl⟩ (integer_point_mem_laurent_series (ν j))) (smul_mul_vec_mem_laurent_space d (integer_point_mem_laurent_series (ν j)))
  replace hV : projective_line_zero_count V = (q : ℝ) • (projective_line_zero_count (ν j) + bifiltration_and_deriv_compatibility_of_over α *ᵥ projective_line_zero_count (ν j)) := hV.trans (smul_add _ _ _).symm
  have q' : (0 : ℝ) < q := Nat.cast_pos.2 q0
  have v1 : projective_line_zero_count V ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 := hV ▸ Submodule.smul_mem _ _ (add_mem (nm j) (mem_matrix_space_eval.2 (by
    rw [← mulVec_smul, ← mem_matrix_space_eval.1 (nm j), map_commutator_expansion_1 u.1, a3])))
  obtain ⟨v2, v3⟩ := N.A.mem_torsion_of_quadratic_bound M R (s := 2 * q * T ^ (2 + (δ + n) + 1)) (by positivity) v1 (by
    obtain ⟨z, hz⟩ : ∃ z, z = projective_line_zero_count (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E := ⟨_, rfl⟩
    have := cn j
    rw [← hz] at this
    rw [show projective_line_zero_count V - _ = (q : ℝ) • (z + bifiltration_and_deriv_compatibility_of_over α *ᵥ z) by rw [hV, hz, mulVec_sub, mulVec_smul, a1]; module, approximate_quadratic_form_smul_diag]
    nlinarith [mul_lt_mul_of_pos_left this (pow_pos q' 2),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a2 z) (C.dot_mul_vec_nonneg_of_mem x)) (sq_nonneg (q : ℝ))])
  refine ⟨filtered_independent_frame B.1 R Z.F Z.D st (ν := fun _ : Fin 1 => V) (linearIndependent_unique_iff.2 fun z => v3 inverse_matrix_relations
    ((congrArg projective_line_zero_count z).trans (map_zero (int_coordinate_cast _)))) fun _ => v2, (0 : Fin 1), ?_, ?_⟩
  · show bifiltration_and_deriv_compatibility_of_over α *ᵥ projective_line_zero_count V = projective_line_zero_count V
    rw [hV, mulVec_smul, mulVec_add, mulVec_mulVec, ← over_mul, mem_subfield_of_algebraic_sequence, show bifiltration_and_deriv_compatibility_of_over 1 = 1 from trace_ratio_one, one_mulVec, add_comm]
  have le_mul_pow_succ_of_div_le : projective_line_zero_count V ∈ OrbitChartFamily (exists_common_pullback_ring P) a (- -1) := (Z.D _ _).2 fun z k => (C.symm _ _).trans (((N.A.indexed_subspace_bounded_and_dual M R differential_subsystem_condition).2 0 z).1
    ((N.A.mem_zero_iff_transform M R differential_subsystem_condition).2 (st z k)) _ (N.A.mem_indexed_subspace_of_eigenvector (by norm_num) (mem_matrix_space_eval.1 v1)))
  have integer_height_one_prime := exi_145 Z le_mul_pow_succ_of_div_le fun i k => (Z.field_tower_derivation_property_of_uniformity i none (by have := Z.z.1; omega)).trans_eq (by rw [Z.z.1, Z.z.2.1, sub_zero])
  have v6 : 𝐐[D, x] (projective_line_zero_count V) (projective_line_zero_count V) ≤ T ^ (2 * δ + 3 * n + 14) := by
    rw [hV, approximate_quadratic_form_smul_diag]
    exact (zero_free_polydisc_mul t (pow_le_pow_left₀ q'.le (Nat.cast_le.2 bracket_quadratic_form_le) 2) ((a2 _).trans (zero_free_polydisc_mul t (i := 2) (by linarith) (padic_valuation_scale j) (C.dot_mul_vec_nonneg_of_mem _)))
      (C.dot_mul_vec_nonneg_of_mem _)).trans (pow_le_restrict_scalars t (by omega))
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), inv_pow, le_inv_mul_iff₀ (by positivity)] at integer_height_one_prime
  refine le_trans ?_ (integer_height_one_prime.trans v6)
  rw [quadratic_form_eq_neg_dot_product]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero) ((matrix_reduction_of_auxiliary_bounds ((auxiliary_minor_bound D).mem _ _ B.1)).dot_mul_vec_nonneg_of_mem _)
end finite_scale_index.polynomial_differentiation_condition_1.U
