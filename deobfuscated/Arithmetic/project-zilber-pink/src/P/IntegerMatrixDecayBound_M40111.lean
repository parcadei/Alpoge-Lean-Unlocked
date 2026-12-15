import P.ContDiffAtSmulFderivApply_M06169
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.AbelianUniformizationData_1
open Matrix Filter Topology Metric differential_continuity_condition.ClosedProjectiveEmbedding
open analytic_on_complex_ball (local_parameter smooth_continuity_condition_2)
open analytic_on_complex_ball.P (matrix_action_mem_of_maps_le one_matrix_action matrix_mul_action_eq_comp_apply local_parameter_mul valuation_subring_coordinate_criterion one_le_log_norm_discr_sum)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)
theorem summable_inv_pow_of_coordinates {G ι : Type} [Fintype ι] (z : G → ι → ℤ) (hz : Function.Injective z) (ρ : G → ℝ) (C : ℝ) (c : ℕ)
    (h1 : ∀ γ, 1 ≤ ρ γ) (h : ∀ γ i, |(z γ i : ℝ)| ≤ C * ρ γ ^ c) : Summable fun γ => (ρ γ)⁻¹ ^ (c * (Fintype.card ι + 2)) := by
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Option ι)))
  let w : G → L := fun γ => ⟨fun i => ((i.elim 1 (z γ) : ℤ) : ℝ),
    ((Pi.basisFun ℝ (Option ι)).mem_span_iff_repr_mem ℤ _).2 fun i => ⟨_, rfl⟩⟩
  have hw : Function.Injective w := fun γ δ e => hz (funext fun i =>
    Int.cast_injective (α := ℝ) (congrFun (congrArg Subtype.val e) (some i)))
  have hr : Module.finrank ℤ L < Fintype.card ι + 2 :=
    lt_of_le_of_lt (finrank_range_le_card (R := ℤ) (Pi.basisFun ℝ (Option ι))) (by rw [Fintype.card_option]; omega)
  have hs := ((ZLattice.summable_norm_pow_inv (L := L) _ hr).comp_injective hw).mul_left ((1 + |C|) ^ (Fintype.card ι + 2))
  refine hs.of_nonneg_of_le (fun γ => by have := h1 γ; positivity) fun γ => ?_
  have a1 := h1 γ
  have a2 := one_le_pow₀ (n := c) a1
  have a3 : 1 ≤ ‖w γ‖ := le_trans (by simp [w]) (norm_le_pi_norm (w γ).1 none)
  have le_one_sub_inv_mul : ‖w γ‖ ≤ (1 + |C|) * ρ γ ^ c := (pi_norm_le_iff_of_nonneg (x := (w γ).1) (by positivity)).2 (by
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans a2)
    rintro (_ | i)
    · exact le_trans (by simp [w]) (one_le_mul_of_one_le_of_one_le (by simp) a2)
    · exact (h γ i).trans (by linarith))
  rw [pow_mul, Function.comp, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rwa [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
theorem integer_matrix_decay_bound (n : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 3) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (m : ℕ) => ∀ d ≤ n, Summable fun A : transform_compatible d ℤ => (1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)|)⁻¹ ^ m := by
  have o : ∀ d (A : transform_compatible d ℤ), 1 ≤ 1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)| := fun d A => le_add_of_nonneg_right (by positivity)
  have h := fun d => summable_inv_pow_of_coordinates (fun (A : transform_compatible d ℤ) (p : Fin d × Fin d) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
    congrFun e (i, j)) _ 1 1 (o d) fun A p => by
      linarith [Finset.single_le_sum (f := fun p : Fin d × Fin d => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
  exact ⟨n * n + 2, fun d l => (h d).of_nonneg_of_le (fun _ => by positivity) fun A => pow_le_pow_of_le_one
    (by positivity) (inv_le_one_of_one_le₀ (o d A)) (by rw [one_mul, Fintype.card_prod, Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul l l) 2)⟩
theorem derivative_independence_of_continuity (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) : derivation_rank_condition_2 := fun n => by
  obtain ⟨m, integer_matrix_decay_bound⟩ := integer_matrix_decay_bound n
  refine ⟨4 * m + 2, by omega, fun D l M a k h C _ _ hh b dot_product_ad_eq => ?_⟩
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := analytic_on_complex_ball.P.exists_arithmetic_entry_bound (D := D) L.lie_norm_bound
  obtain ⟨u, hu, h1⟩ : ∃ u : D.norm_kronecker_eq_mul M → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖arithmeticAction_1 γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, ((integer_matrix_decay_bound _ l).comp_injective (i := fun γ : D.norm_kronecker_eq_mul M => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
      ((1 + D.n * D.n * C₂) ^ m), fun γ x hx => by
        rw [Function.comp, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul]
        exact add_le_add (one_le_mul_of_one_le_of_one_le (one_le_log_norm_discr_sum _) (one_le_log_norm_discr_sum _)) ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          z γ.1 (admissible_of_mem_level γ.2) x hx p.1 p.2).trans_eq (by simp [mul_assoc]))⟩
  have q : ∀ y ∈ D.X, √(analytic_on_complex_ball.sum_100 D y) ^ 2 * (1 + ‖y‖) ≤ 1 + |C₁| := fun y hy => by
    rw [Real.sq_sqrt (g y hy).1.le]
    linarith [(g y hy).2.1, (g y hy).2.2.1, le_abs_self C₁]
  have K : FiniteScaleParameters D.X (fun γ : D.norm_kronecker_eq_mul M => arithmeticAction_1 γ.1) (fun γ => D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1)) (fun y => √(analytic_on_complex_ball.sum_100 D y)) fun y => 1 + ‖y‖ :=
    ⟨fun γ _ u => matrix_action_mem_of_maps_le (admissible_of_mem_level γ.2) u, fun y _ => one_matrix_action y, fun γ δ y u => ⟨matrix_mul_action_eq_comp_apply _ _ y,
      (congrArg (D.automorphy_factor_pow_ne_zero_and_continuous · y) (local_parameter_mul γ.1 δ.1)).trans ((valuation_subring_coordinate_criterion cn (admissible_of_mem_level δ.2) u).2.1 _)⟩, fun γ y u => by
        rw [← (valuation_subring_coordinate_criterion cn (admissible_of_mem_level γ.2) u).2.2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm],
      fun y u => ⟨Real.sqrt_pos.2 (g y u).1, one_le_log_norm_discr_sum y⟩, ⟨_, 2, two_pos, q⟩, m, u, hu, h1⟩
  obtain ⟨E, inverse_matrix_relations, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖h y‖ * √(analytic_on_complex_ball.sum_100 D y) ^ k ≤ E * (1 + ‖y‖)⁻¹ ^ (2 * m) :=
    ⟨|C| * (1 + |C₁|) ^ (a + 2 * m), by positivity, fun y hy => by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((b y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (g y hy).2.1) (show 2 * (a + 2 * m) ≤ k by nlinarith))
        (by positivity) (by positivity)) (by positivity)).trans (le_of_eq_of_le (by
          generalize 1 + ‖y‖ = t, √(analytic_on_complex_ball.sum_100 D y) = s
          ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q y hy) _) (abs_nonneg C)))⟩
  have ho : ∀ γ : D.norm_kronecker_eq_mul M, D.DifferentiablePointGerm (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ.1 k h) := fun γ => analytic_on_complex_ball.P.differentiable_germ_div_pow (analytic_on_complex_ball.P.arithmetic_pullback_mem c (admissible_of_mem_level γ.2) ⟨hh, C, a, b⟩).1
    (analytic_on_complex_ball.P.automorphy_factor_mem cn _).1 (fun y hy => (valuation_subring_coordinate_criterion cn (admissible_of_mem_level γ.2) hy).1) k
  have norm_sq_mul_pow_le_sum_of_squares : ∀ γ : D.norm_kronecker_eq_mul M, 0 ≤ E * |C₁| ^ k * u γ ∧ ∀ y ∈ D.X, ‖analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ.1 k h y‖ ≤ E * |C₁| ^ k * u γ * (1 + ‖y‖) ^ (m + e * k) :=
    fun γ => ⟨mul_nonneg (by positivity) (le_trans (by positivity) (h1 γ _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)), fun y hy => by
      obtain ⟨symmetric_shear_conjugation, g1, -, g2, -⟩ := g y hy
      have shifted_commutator_sandwich_eq_zero := (K.norm (h := h) k γ hy).trans_le ((hE _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ (one_le_log_norm_discr_sum _)) (show m ≤ 2 * m by omega)).trans (le_of_eq_of_le (by
          rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]) (mul_le_mul_of_nonneg_left (h1 γ y hy)
            (pow_nonneg (zero_le_one.trans (one_le_log_norm_discr_sum y)) m)))) inverse_matrix_relations))
      refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (g2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self C₁) (by positivity)) (Real.le_sqrt_of_sq_le (pow_le_of_le_one symmetric_shear_conjugation.le g1 two_ne_zero)) symmetric_shear_conjugation.le
          (by positivity))))).trans ?_
      rw [mul_pow, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left shifted_commutator_sandwich_eq_zero (by positivity)).trans_eq ?_
      generalize 1 + ‖y‖ = t
      ring⟩
  obtain ⟨B, hB⟩ := derivation_coordinate_valuation K hu h1 inverse_matrix_relations hE
  exact ⟨⟨(analytic_on_complex_ball.P.tsum_mem_affine_pullback c ho (hu.mul_left _) norm_sq_mul_pow_le_sum_of_squares).1, fun γ i y hy => K.exists_computable_theta_level k ⟨γ, i⟩ hy⟩, ⟨B ^ 2, fun y hy => by
    rw [← Real.sq_sqrt (g y hy).1.le, pow_right_comm, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hB y hy) 2⟩, fun y hy v e => summable_on_cone_of_polynomial_bound c ho (hu.mul_left _) norm_sq_mul_pow_le_sum_of_squares hy e⟩
end finite_scale_index.polynomial_differentiation_condition_1.AbelianUniformizationData_1
