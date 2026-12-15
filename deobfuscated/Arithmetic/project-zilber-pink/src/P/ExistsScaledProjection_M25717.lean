import P.TrdegOfIndependentCoordinatePolynomial_M14075
import P.ExistsUniformValuationBoundOfIsAlgebra_M06671

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.H.G
open finite_scale_index finite_scale_index.H finite_scale_index.lie_matrix_subgroup Matrix PolynomialMethods.K
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data)
variable {s : Sc} {i j n : ℕ} {D : IsHypersurfacePresentation}
theorem exists_uniform_theta_exponent (z : Z s D) (y : complex_coordinate_condition D.n ℝ) (B : ℝ) (b : 2 ≤ B) (q : ‖y‖ ≤ B) :
    has_normalized_inverse_data (B ^ s.arithmetic_function_family_of_intertwining 7) (D.exists_exponential_summability y) ∧ (y ∈ D.X → has_normalized_inverse_data (B ^ s.arithmetic_function_family_of_intertwining 7) (D.exists_exponential_summability y)⁻¹) := by
  have := z.o153732
  have a : uniform_transform_bound_at_index s (fun (y : complex_coordinate_condition D.n ℝ) B => ‖y‖ ≤ B) 1 3 fun y => ad D.L ℝ y := .exists_spanning_families_of_power_bound z fun _ _ _ => Or.inr
  have t : uniform_transform_bound_at_index s (fun (y : complex_coordinate_condition D.n ℝ) B => ‖y‖ ≤ B) 1 6 fun y => L.affine_map_intertwines D.L y := by
    simp only [L.affine_map_intertwines, pow_two]
    exact uniform_transform_bound_at_index.tendsto_of_flat_valuation_transfer.add ((a.matrix_evaluations_eq_on_domain a).smul 2)
  have h := ((uniform_transform_bound_at_index.const z.exists_bounded_integer_kernel_generators.1).matrix_evaluations_eq_on_domain t).exi_106 y B b q
  have h' := (t.matrix_evaluations_eq_on_domain (.const z.exists_bounded_integer_kernel_generators.2)).exi_106 y B b q
  rw [Pi.one_apply, abs_one, mul_one] at h h'
  exact ⟨h, fun m => Ab.affine_map_inv_formula m ▸ h'⟩
theorem coordinate_sq_le_inv_diag {M : transform_compatible n ℝ} (h : M.PosDef) (x : complex_coordinate_condition n ℝ) (i : Fin n) : x i ^ 2 ≤ M⁻¹ i i * (x ⬝ᵥ M *ᵥ x) := by
  have e : M *ᵥ M⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (M⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from h.1, e, single_one_dotProduct]
  rw [show M⁻¹ i i = (M⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize M⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ M *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    exact this.trans_eq (by ring)
  rw [discrim] at this
  linarith
end PolynomialMethods.H.G

namespace finite_scale_index.lie_matrix_subgroup.Int_100
open Matrix Complex finite_scale_index.IsHypersurfacePresentation finite_scale_index.H Filter Topology Metric PolynomialMethods.H PolynomialMethods.H.G
open PolynomialMethods.K (Sc ScaleDominates o097893)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data ArithmeticHypotheses GeneratedSublattice arithmetic_zero_iff_eq chain_succ_iff arithmetic_hypotheses_one_iff)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
open finite_scale_index.N (ProductFieldAutomorphism)
open finite_scale_index.L (exists_congruent_lift_of_small_coordinates)
variable {s : Sc} {D : IsHypersurfacePresentation}
theorem determinant_product_of_solution (z : Z s D) : determinant_product_equations s 15 (finite_index_type D) := by
  have := z.o153732
  have lo : ∀ y ∈ D.X, ∀ B : ℝ, 2 ≤ B → ‖y‖ ≤ B → ∀ x i, x i ^ 2 ≤ B ^ s.arithmetic_function_family_of_intertwining 7 * (x ⬝ᵥ D.exists_exponential_summability y *ᵥ x) := fun y m B b q x i =>
    (coordinate_sq_le_inv_diag (deriv_eval_eq_sum_linear_coeff_mul_deriv m) x i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((exists_uniform_theta_exponent z y B b q).2 m i i)) (dot_mul_vec_nonneg_of_mem m x))
  have en : ∀ a, ProductFieldAutomorphism D a → ∀ y, a *ᵥ y ∈ D.X → ∀ B : ℝ, 2 ≤ B → ‖y‖ ≤ B → ‖a *ᵥ y‖ ≤ B → ∀ i j, |a i j| ≤ B ^ s.arithmetic_function_family_of_intertwining 7 :=
    fun a h y m B b q q' i j => by
      have := lo _ m B b q' (a *ᵥ Pi.single j 1) i
      rw [quadratic_form_change_basis h, (inv_mul_vec_mul_vec_and_converse h _).1, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at this
      exact abs_le_of_sq_le_sq (this.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((exists_uniform_theta_exponent z y B b q).1 j j))
        (by positivity)).trans_eq (sq _).symm)) (by positivity)
  have com_109 := dot_mul_vec_nonneg_of_mem (D := D) holds_after_finite_extension.NaturalScalarFamilyCondition.base_point_mem_1 D.y₀
  have frame_residual := fun i => (norm_le_pi_norm D.y₀ i).trans z.frame_residual
  obtain ⟨c, _, hc⟩ := exists_factorial_unit_bound s (D.y₀ ⬝ᵥ D.exists_exponential_summability D.y₀ *ᵥ D.y₀) (D.n * (s.arithmetic_function_family_of_intertwining 0 * (D.n * (s.arithmetic_function_family_of_intertwining 0 ^ s.arithmetic_function_family_of_intertwining 7 * s.arithmetic_function_family_of_intertwining 0)))) (s.arithmetic_function_family_of_intertwining 7 + 1)
    (by push_cast; exact (le_abs_self _).trans (abs_dot_product_le_1 frame_residual fun i => abs_dot_product_le_1
      ((exists_uniform_theta_exponent z _ _ (by exact_mod_cast o097893 s 2 0) z.frame_residual).1 i) frame_residual))
  refine ⟨(c + 1) * s.arithmetic_function_family_of_intertwining 7, ⟨o097893 s _ _⟩, fun y m => ⟨deriv_eval_eq_sum_linear_coeff_mul_deriv m, fun y' m' => ⟨commute_local_parameter_pow m m', fun κ e => ⟨fun γ h => arithmetic_action_preserves_equiv_1 ⟨γ, h⟩ e,
    fun B h1 h2 h3 => ?_⟩⟩⟩⟩
  have evr_100 : 1 ≤ B := one_le_two.trans h1
  have blm_100 := one_le_pow₀ evr_100 (n := c + 1)
  have def_100 : B ≤ B ^ (c + 1) := le_self_pow₀ evr_100 c.succ_ne_zero
  have n1 : ‖y'‖ ≤ B ^ (c + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    obtain ⟨b, hb, rfl⟩ := trdeg_of_independent_coordinate_polynomials m'
    have := (e (b *ᵥ D.y₀)).2
    rw [quadratic_form_change_basis hb.1, (inv_mul_vec_mul_vec_and_converse hb.1 _).1] at this
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ _ := lo y m B h1 h3 _ i
      _ ≤ B ^ s.arithmetic_function_family_of_intertwining 7 * (B * (D.y₀ ⬝ᵥ D.exists_exponential_summability D.y₀ *ᵥ D.y₀)) :=
        mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right h2 com_109)) (by positivity)
      _ ≤ B ^ c := le_trans (le_of_eq (by ring)) (hc B h1)
      _ ≤ B ^ (c + 1) := pow_le_pow_right₀ evr_100 c.le_succ
      _ ≤ _ := le_self_pow₀ blm_100 two_ne_zero
  rw [pow_mul]
  refine ⟨n1.trans (le_self_pow₀ blm_100 (Nat.one_le_iff_ne_zero.1 (o097893 s 1 7))), fun γ h e' => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · subst e'
    exact en _ (finite_family_of_level h).1 y m' _ (h1.trans def_100) (h3.trans def_100) n1 i j
  · have r : exists_congruent_lift_of_small_coordinates ℝ γ⁻¹ *ᵥ y' = y := e' ▸ inverse_action_action γ y
    exact en _ (finite_family_of_level (inv_mem h)).1 y' (r.symm ▸ m) _ (h1.trans def_100) n1 (r.symm ▸ h3.trans def_100) i j
end finite_scale_index.lie_matrix_subgroup.Int_100

namespace finite_scale_index.lie_matrix_subgroup.Ab
open Matrix finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.fib_100.InvariantSubmodule Filter PolynomialMethods.H.G
open PolynomialMethods.K (Sc ScaleDominates o097893)
open finite_scale_index.local_approximation_bound (int_mul_vec_cast_rat)
open SiegelGeometry (real_matrix_of_int)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100)
open SiegelGeometry.weighted_degree_sequence_condition.G (normalized_inverse_mono normalized_inverse_data_mul_2 normalized_inverse_add normalized_inverse_neg normalized_inverse_transpose normalized_inverse_cast_iff exists_pow_bound abs_trace_le_card_mul_1 transpose_eq_of_positive_semidefinite trace_transpose_mul_pos_1 trace_pairing_symmetric block_diagonal_adjoint exists_trace_commutator_bound relative_derivation_mul_left
  relative_derivation_mul_right)
variable {s : Sc} {D : IsHypersurfacePresentation}
theorem exists_scaled_projection (lv : F.CanonicalHeights_1) (z : Z s D) : determinant_product_equations s 15 (presentation_matrix_norm D) := by
  have := z.o153732
  obtain ⟨k, _, hk⟩ := exists_factorial_unit_bound s (Fintype.card (Fin D.n)) _ (s.arithmetic_function_family_of_intertwining 7 * 2) le_rfl
  refine ⟨k, ⟨o097893 s _ _⟩, fun U y N v o p => ⟨fun B b q => ?_, domain_scale_zero_iff_ad_stable p o, fun γ m => homogeneous_metric_conjugate (((lv D 3).1 γ).1 m).1 p⟩⟩
  refine normalized_inverse_mono (normalized_inverse_cast_iff.1 ((exists_trace_commutator_bound (local_approximation_bound.matrix_pos_def_of_mem o.1) (ad_sq_sub_two_i_smul_ad_eq_zero p) (transpose_mul_form_eq_form_mul p o) (exists_coordinate_slice_degree_lt_three p o)).2 _ (exists_uniform_theta_exponent z y B b q).1
    ((exists_uniform_theta_exponent z y B b q).2 o.1))) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk B b) (ad_sq_sub_two_i_smul_ad_eq_zero p).le))
  ring
end finite_scale_index.lie_matrix_subgroup.Ab
