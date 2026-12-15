import P.ExistsIndependentIteratedPreimage_M51263
import P.ExistsPositiveTraceRatio_M89270
import P.CoefficientFamilyExtensionCompatibilit_M71153
import P.ExistsBoundedAnnihilatorOfAeval_M63363
import P.PadicComplexValuationPartialDeriv_M44838
import P.PadicComplexValuationPartialDeriv_M09368
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.M
open Matrix Filter Topology finite_scale_index.L finite_scale_index.E finite_scale_index.E.comm_ring_condition MeasureTheory RealInnerProductSpace
open W (BoundedCentralizerWitness bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation SubspaceDivisorData WronskianValuationBounds)
open SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1 (Int_100)
open H.PolynomialValuations (mem_of_pow_mem_3)
theorem height_reduction_of_zilber_pink (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (gp : prime_power_residue_ring) (num : bounded_presentation_pair_estimates) (block_diag_mem_symplectic_lie : measure_family_condition) (split_frame_polynomial_bound : is_adjoint_weight_basis.differential_integrality_property) (tr : monomial_parameter_count_condition) (exists_valuation_comparison_family : polynomial_extension_criterion) (pow_100 : PolynomialMethods.FiniteVariableFamily.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (matrix_condition_of_eq_one : analytic_continuity_criterion)
    (analytic_polynomial_of_matrix_bounds : graded_fraction_analytic_polynomial_bound) (compact_chart_density_gluing : divisor_orbit_reciprocal_sum_bound) (exists_common_valuation_denominator : matrix_measure_condition_1) : quadratic_form_comparison_condition := by
  intro D₀ y₀ t₀ cut n
  obtain ⟨s₀, -, block_perturbation_estimate, frame_residual⟩ := cut.exists_limit_polynomial_system
  obtain ⟨r, hr, linear_bound_le_ack, Z₀, T₀, hz⟩ := frequently_adjoint_generating_prime block_perturbation_estimate
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, eval_eq_zero_of_aeval_eq_zero_of_indep⟩ := adjoint_triple_of_prime T₀ hz
  obtain ⟨d, exists_rational_intertwiner_of_weight_vanishing⟩ := is_adjoint_weight_basis.Int_101.coefficient_family_extension_compatibility num exists_common_valuation_denominator s₀ frame_residual n
  obtain ⟨c1, -, num⟩ := num n
  obtain ⟨c2, block_diag_mem_symplectic_lie⟩ := block_diag_mem_symplectic_lie n
  obtain ⟨integer_ring_criterion_of_saturation, compact_chart_density_gluing⟩ := compact_chart_density_gluing n
  have := Fact.mk gp
  obtain ⟨c, hc⟩ := finite_variable_determinant_bound n r d c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation
  refine ⟨c, (), trivial, fun D ι X t sp le b _ Z h hh integer_matrix_certificate_spec => ?_⟩
  obtain ⟨Z', ν, T, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep D ι X b
  replace exists_rational_intertwiner_of_weight_vanishing := exists_rational_intertwiner_of_weight_vanishing D ι X sp le b
  replace block_diag_mem_symplectic_lie := block_diag_mem_symplectic_lie D X le sp b.2.2.2.2.1 3
  obtain ⟨p, m, v1, v2, v3⟩ := compact_chart_density_gluing D X le sp b.2.2.2.2.1
  have hu := fun α => isogeny_mem_bounded_centralizer (r := r) (α := α) (by omega) fun α q => split_frame_polynomial_bound D α q sp
  replace hc := hc (X + Z + 2) (by omega)
  generalize aeval_eq_zero_iff_of_prime_relation ι y₀ = y at exists_rational_intertwiner_of_weight_vanishing integer_matrix_certificate_spec ⊢
  have hy := exists_rational_intertwiner_of_weight_vanishing.1
  have nn : ∀ v, 0 ≤ quadratic_forms_eq_sum_embeddings D y v := fun v => (mem_homogeneous_system_1 hy).2.posSemidef.dotProduct_mulVec_nonneg v
  try dsimp only at hc
  generalize hW : (X + Z + 2 + (X + Z + 2) ^ d) ^ c2 = W at hc
  generalize hE : 16 * c1 * W + 2 + 16 * (X + Z + 2) = E at hc
  generalize hY : 2 * ((2 * ((2 * n ^ 4 * (1 + integer_ring_criterion_of_saturation) ^ c1 * E + 1) * (1 + integer_ring_criterion_of_saturation) ^ c1) + 1) ^ n) ^ n * (X + Z + 2) ^ integer_ring_criterion_of_saturation = Y at hc
  have op : ∀ x ∈ D.X, ∀ x' ∈ D.X, deriv_div_sub_of_eigenvectors D x' x ≤ integer_ring_criterion_of_saturation ^ 2 → ∀ v, 0 ≤ quadratic_forms_eq_sum_embeddings D x' v → quadratic_forms_eq_sum_embeddings D x v ≤ ((1 + integer_ring_criterion_of_saturation) ^ c1 : ℕ) ^ 2 * quadratic_forms_eq_sum_embeddings D x' v :=
    fun x a x' b l v p => ((num D le x a x' b).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (le_trans (by
      have := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg integer_ring_criterion_of_saturation, l⟩
      push_cast; gcongr) (le_self_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) two_ne_zero)) p)
  have derivative_transformed_section : ∀ (Z' : ℕ) x, WronskianValuationBounds D Z' x → X + Z' + 2 ≤ X + Z + 2 + (X + Z + 2) ^ d → ∀ γ ∈ D.norm_kronecker_eq_mul 3, γ ≠ 1 →
      1 ≤ W * deriv_div_sub_of_eigenvectors D x (arithmeticAction_1 γ x) := fun Z' x a l γ m n => (((block_diag_mem_symplectic_lie Z' x a).2 γ m n dvd_rfl).1).trans (mul_le_mul_of_nonneg_right
    (by rw [← hW]; exact_mod_cast Nat.pow_le_pow_left l c2) ((mem_homogeneous_system_1 a.1).2.posSemidef.dotProduct_mulVec_nonneg _))
  obtain ⟨α, a1, g, a2, a3, le_one_sub_inv_mul⟩ := padic_adjoint_generation_bound (augmented_variable_weight pow_100 exists_square_decomposition_of_quartic) matrix_condition_of_eq_one analytic_polynomial_of_matrix_bounds sp linear_bound_le_ack T n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power hu hy ⟨h, hh⟩ (c := integer_ring_criterion_of_saturation) (V := (X + Z + 2) ^ integer_ring_criterion_of_saturation)
    (R := (1 + integer_ring_criterion_of_saturation) ^ c1) (E := E) (W := W) (num D le y hy y hy).2.2.2.2.2.2.1 (by omega) (fun g l => by
      have gy := (algebraic_adjoin_of_dimension_gap g).2 y hy
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have := op y hy _ gy (((exists_bounded_integer_kernel_generators D y hy).2.2.1 _ gy).2.2.1 ▸ l) (g.1 *ᵥ v)
        rw [quadratic_form_action_invariant_1] at this
        exact this (nn v)
      exact (lie_matrix_subgroup.Int_100.quadratic_form_change_basis (algebraic_adjoin_of_dimension_gap g).1 y v).ge.trans (op _ gy y hy l v (nn v)))
    (fun x e => e.elim (fun e => e ▸ derivative_transformed_section _ y exists_rational_intertwiner_of_weight_vanishing (by
      have : (X + 2) ^ d ≤ (X + Z + 2) ^ d := by gcongr; omega
      omega)) fun e => e ▸ derivative_transformed_section Z _ integer_matrix_certificate_spec (by omega)) v1 v2 (fun s => (v3 s).trans (by push_cast; gcongr; simp))
    (j := Nat.log 2 Y + 1) (lt_of_le_of_lt (by
      rw [← hY]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow (pow_le_pow (by gcongr) (by omega) le)
        (Nat.one_le_pow _ _ (by omega)) le))) (Nat.lt_pow_succ_log_self one_lt_two Y))
  refine ⟨α, ⟨ordered_family_iso_of_period_isogeny a1, hu α a1, (isogeny_norm_bound a1 (Nat.succ_ne_zero _) (a3.trans ?_)).imp fun q h => ⟨h.1, h.2.1.trans hc, h.2.2⟩⟩, fun v => ?_⟩
  · have : ((2 ^ curve_point_vanishing_of_fiber_hypotheses) ^ 4) ^ (Nat.log 2 Y + 1 + 1) * (X + 2) ^ curve_point_vanishing_of_fiber_hypotheses ≤ (4 * Y) ^ (curve_point_vanishing_of_fiber_hypotheses * 4) * (X + Z + 2) ^ curve_point_vanishing_of_fiber_hypotheses := by
      have := Nat.pow_log_le_self 2 (show Y ≠ 0 by rw [← hY]; positivity)
      rw [← pow_mul 2, pow_right_comm]
      gcongr <;> omega
    rw [Nat.cast_succ]
    exact add_le_add_left ((eight_mul_sq_le_add_three_cube g _ a2).trans (by exact_mod_cast this)) 1
  have decode_assignment : (16 * Z + 1 : ℝ) ≤ E := by exact_mod_cast (by omega : 16 * Z + 1 ≤ E)
  have ScaledDerivationConditions : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  refine (mul_le_mul_of_nonneg_left (le_one_sub_inv_mul v) ScaledDerivationConditions).trans (mul_assoc _ _ (quadratic_forms_eq_sum_embeddings D y v) ▸ mul_le_of_le_one_left (nn v) ?_)
  rw [div_pow, mul_div_assoc', div_le_one (pow_pos (by linarith) 2)]
  nlinarith
end finite_scale_index.polynomial_differentiation_condition_1.M
