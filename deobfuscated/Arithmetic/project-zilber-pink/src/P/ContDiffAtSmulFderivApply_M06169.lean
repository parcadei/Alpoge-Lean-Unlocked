import P.AdjointOrbitApproximation_M06423
import P.ExistsExponentialCountingParameters_M64142
import P.ExistsUniformTraceBound_M45529
import P.LieNormBound_M15518
import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.AbelianUniformizationData_1
open Matrix Filter Topology Metric differential_continuity_condition.ClosedProjectiveEmbedding
open analytic_on_complex_ball (local_parameter smooth_continuity_condition_2)
open analytic_on_complex_ball.P (matrix_action_mem_of_maps_le one_matrix_action matrix_mul_action_eq_comp_apply local_parameter_mul valuation_subring_coordinate_criterion one_le_log_norm_discr_sum)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)

theorem cont_diff_at_smul_fderiv_apply (n : ℕ) : ∃ m : ℕ, ∀ d ≤ n, Summable fun A : transform_compatible d ℤ => (1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)|)⁻¹ ^ m := by
  have o : ∀ d (A : transform_compatible d ℤ), 1 ≤ 1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)| := fun d A => le_add_of_nonneg_right (by positivity)
  choose m h using fun d => exists_summable_inverse_power (fun (A : transform_compatible d ℤ) (p : Fin d × Fin d) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
    congrFun e (i, j)) _ 1 1 (o d) fun A p => by
      linarith [Finset.single_le_sum (f := fun p : Fin d × Fin d => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
  exact ⟨(Finset.range (n + 1)).sup m, fun d l => (h d).of_nonneg_of_le (fun _ => by positivity) fun A => pow_le_pow_of_le_one
    (by positivity) (inv_le_one_of_one_le₀ (o d A)) (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l)))⟩
theorem derivation_coordinate_valuation {G A : Type} [Group G] {X : Set A} {a : G → A → A} {j : G → A → ℂ} {μ t : A → ℝ} (K : FiniteScaleParameters X a j μ t) {h : A → ℂ}
    {c k : ℕ} {u : G → ℝ} (hu : Summable u) (h1 : ∀ γ, ∀ x ∈ X, (t x * t (a γ x))⁻¹ ^ c ≤ u γ) {D : ℝ} (padic_field_derivation : 0 ≤ D)
    (hD : ∀ y ∈ X, ‖h y‖ * μ y ^ k ≤ D * (t y)⁻¹ ^ (2 * c)) : ∃ B : ℝ, ∀ y ∈ X, ‖exists_bezout_on_zero_locus a j k h y‖ * μ y ^ k ≤ B := by
  refine ⟨∑' γ, D * (2 ^ c * u γ), fun x hx => ?_⟩
  have map_polynomial_family_comp : BddBelow (Set.range fun γ : G => t (a γ x)) :=
    ⟨1, Set.forall_mem_range.2 fun γ => (K.pos _ (K.mem γ x hx)).2⟩
  obtain ⟨_, ⟨δ, rfl⟩, hδ⟩ := Real.lt_sInf_add_pos (Set.range_nonempty fun γ : G => t (a γ x)) one_pos
  have m := K.mem δ x hx
  obtain ⟨p1, a1⟩ := K.pos _ m
  have h2 : ∀ γ, ‖mul_le_small_rpow a j k h γ (a δ x) * (μ (a δ x) ^ k : ℝ)‖ ≤ D * (2 ^ c * u γ) := fun γ => by
    have a2 := (K.pos _ (K.mem γ _ m)).2
    have a3 := csInf_le map_polynomial_family_comp ⟨γ * δ, rfl⟩
    simp only [(K.mul γ δ x hx).1] at a3 hδ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), K.norm k γ m]
    refine (hD _ (K.mem γ _ m)).trans (mul_le_mul_of_nonneg_left
      (le_trans ?_ (mul_le_mul_of_nonneg_left (h1 γ _ m) (by positivity))) padic_field_derivation)
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ c
    rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 := tsum_of_norm_bounded ((hu.mul_left (2 ^ c)).mul_left D).hasSum h2
  rw [tsum_mul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show ∑' γ, mul_le_small_rpow a j k h γ (a δ x) = _ from K.exists_computable_theta_level k δ hx, norm_mul, norm_pow] at h3
  rw [← K.exists_universal_support_polynomial δ x hx]
  exact le_of_eq_of_le (by ring) h3
theorem summable_on_cone_of_polynomial_bound {D : IsHypersurfacePresentation} (c : holds_after_finite_extension.HomogeneousConePresentation D) {ι : Type} {F : ι → complex_coordinate_condition D.n ℝ → ℂ} (h : ∀ i, D.DifferentiablePointGerm (F i)) {u : ι → ℝ} (hu : Summable u) {q : ℕ}
    (b : ∀ i, 0 ≤ u i ∧ ∀ y ∈ D.X, ‖F i y‖ ≤ u i * (1 + ‖y‖) ^ q) {y} (hy : y ∈ D.X) {v} (e : D.pm D.y₀ *ᵥ v = v) :
    HasSum (fun i => W.deriv_eval_eq_sum_linear_coeff_mul_deriv D v (F i) y) (W.deriv_eval_eq_sum_linear_coeff_mul_deriv D v (fun y => ∑' i, F i y) y) := by
  obtain ⟨w, rfl⟩ : ∃ w, c.B *ᵥ w = v := e ▸ holds_after_finite_extension.AnalyticContinuation_1.is_unit_of_specialized_block_matrix c L.lie_norm_bound L.lie_matrix_norm_bound v
  obtain ⟨r, tendsto_inv_pow_at_top_zero, s, K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := analytic_on_complex_ball.P.mab_100 c (c.bij.2 y hy).1
  obtain ⟨R, hR⟩ := mul_106.isBounded.exists_norm_le
  have p : ∀ z : ℂ, c.cd y + z • w ∈ ball (c.cd y) r →
      Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + z • c.B *ᵥ w) = c.pt (c.cd y + z • w) := fun z q => by
    rw [← (c.bij.2 y hy).2.2, ← mulVec_smul, ← mulVec_add, ← holds_after_finite_extension.AnalyticMap_3.lower_right_block c (s q)]
    exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
      rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
        (c.bij.1 _ (s q)).1
  exact Complex.hasSum_deriv_of_summable_norm (U := {z : ℂ | c.cd y + z • w ∈ ball (c.cd y) r}) (hu.mul_right ((1 + R) ^ q))
    (fun i => (((analytic_on_complex_ball.P.pull_differentiable_germ_iff c).1 (h i)).comp (f := fun z : ℂ => c.cd y + z • w) (by fun_prop) fun z m => s m).congr
      fun z m => congrArg (F i) (p z m)) (isOpen_ball.preimage (f := fun z : ℂ => c.cd y + z • w) (by fun_prop))
    (fun i z m => by
      rw [p z m]
      exact ((b i).2 _ (shifted_commutator_sandwich_eq_zero (ad_mul_vec_eq_inclusion_mul_ad_mul_projection m))).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (hR _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection m))) q) (b i).1)) (by simpa using tendsto_inv_pow_at_top_zero)

theorem analytic_bound_of_differential_continuity (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) : differentiable_germ_decomposition_criterion := fun n => by
  obtain ⟨m, cont_diff_at_smul_fderiv_apply⟩ := cont_diff_at_smul_fderiv_apply n
  refine ⟨4 * m + 2, by omega, fun D l M a k h C _ _ hh b dot_product_ad_eq => ?_⟩
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := analytic_on_complex_ball.P.exists_arithmetic_entry_bound (D := D) L.lie_norm_bound
  obtain ⟨u, hu, h1⟩ : ∃ u : D.norm_kronecker_eq_mul M → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖arithmeticAction_1 γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, ((cont_diff_at_smul_fderiv_apply _ l).comp_injective (i := fun γ : D.norm_kronecker_eq_mul M => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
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
