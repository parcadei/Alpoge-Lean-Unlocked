import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.DifferentiableMvPolynomialEval_M19857
import P.SpecializeCompEq_M74788
import P.AnalyticAtMvPolynomialEval_M61621
import P.HyperbolicBoundNonneg_M38658
import P.ExistsDifferentiableLocalSection_M46288

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.Hyperbolic_1

open DifferentialIntegration.differential_measure_of_analytic_matrix

variable {n : ℕ}

private theorem scaled_square_lt {y δ N M K : ℝ} {a k L e c : ℕ} (hδ : 0 < δ)
    (hN : 2 ≤ N) (h_loc_17525 : δ ≤ N ^ e) (hM : 1 ≤ M) (hMN : M ≤ N) (hK : 0 < K) (hKc : K ^ 2 ≤ 2 ^ c)
    (ha : 2 * k + 2 * L + e + c + 1 ≤ a) (h : y ^ 2 < (δ / N ^ a) ^ a) : y * (K * M ^ L) < δ ^ k := by
  have hN1 : 1 ≤ N := by linarith
  have lie_103 : 0 < N := by linarith
  have h_ne_zero_1125 : δ ^ a ≤ δ ^ (2 * k) * N ^ (e * a) := by
    have hsplit : δ ^ a = δ ^ (2 * k) * δ ^ (a - 2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc δ ^ (a - 2 * k) ≤ (N ^ e) ^ (a - 2 * k) := pow_le_pow_left₀ hδ.le h_loc_17525 _
      _ = N ^ (e * (a - 2 * k)) := by rw [pow_mul]
      _ ≤ N ^ (e * a) := pow_le_pow_right₀ hN1 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : e * a + (c + 2 * L) ≤ a * a := by nlinarith
  have hKM : (K * M ^ L) ^ 2 ≤ N ^ (c + 2 * L) := by
    rw [mul_pow, ← pow_mul, pow_add]
    refine mul_le_mul (hKc.trans (pow_le_pow_left₀ (by norm_num) hN c)) ?_ (by positivity) (by positivity)
    calc M ^ (L * 2) ≤ N ^ (L * 2) := pow_le_pow_left₀ (by linarith) hMN _
      _ = N ^ (2 * L) := by rw [mul_comm]
  have h_lt_178 : 0 < (K * M ^ L) ^ 2 := by positivity
  have weight_difference_bound : (δ / N ^ a) ^ a = δ ^ a / N ^ (a * a) := by rw [div_pow, ← pow_mul]
  have hsq : (y * (K * M ^ L)) ^ 2 < (δ ^ k) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2]
    calc y ^ 2 * (K * M ^ L) ^ 2 < δ ^ a / N ^ (a * a) * (K * M ^ L) ^ 2 := by
          rw [← weight_difference_bound]; exact mul_lt_mul_of_pos_right h h_lt_178
      _ ≤ δ ^ a / N ^ (a * a) * N ^ (c + 2 * L) := by gcongr
      _ ≤ δ ^ (2 * k) * N ^ (e * a) / N ^ (a * a) * N ^ (c + 2 * L) := by gcongr
      _ = δ ^ (2 * k) * (N ^ (e * a + (c + 2 * L)) / N ^ (a * a)) := by rw [pow_add]; ring
      _ ≤ δ ^ (2 * k) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          exact pow_le_pow_right₀ hN1 parabolic_lie_automorphism_exp_of_nilpotent_ad
      _ = δ ^ (2 * k) := mul_one _
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private def invariant_set_functional (K : ℝ) (L : ℕ) (Z : SeparatingFormFamily n) (ξ : Space_1 n) : ℝ :=
  ‖MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral‖ / (K * (1 + ‖ξ‖) ^ L)

private def dis_100 (K : ℝ) (L : ℕ) (Z : SeparatingFormFamily n) : Prop :=
  ∀ (ξ : Space_1 n) (t t' : ℂ), MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ≠ 0 → eval_nested_mv_polynomial Z.eqn (ξ, t) = 0 →
    eval_nested_mv_polynomial Z.eqn (ξ, t') = 0 → t ≠ t' → ‖MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖t - t'‖

open Classical in
private def invariant_complex_weight (K : ℝ) (L : ℕ) (Z : SeparatingFormFamily n) (q : Space_1 (n + 1)) : ℂ :=
  if h : ∃ t, eval_nested_mv_polynomial Z.eqn (Fin.tail q, t) = 0 ∧ ‖q 0 - t‖ < invariant_set_functional K L Z (Fin.tail q) / 2 then
    h.choose else 0

private def invariant_family_transform (κ : ℝ) (A : ℕ) (Z : SeparatingFormFamily n) (q : Space_1 (n + 1)) : Space_1 (n + 1) := fun j =>
  (κ : ℂ) * eval_nested_mv_polynomial Z.eqn (Fin.tail q, q 0) * Function.update q 0 1 j ^ A /
    MvPolynomial.eval (Fin.tail q) Z.scaled_ball_mean_le_integral ^ Z.eqn.natDegree

private theorem separated_parameter_estimate {K : ℝ} {L : ℕ} {Z : SeparatingFormFamily n} (hK : 0 < K) (hsep : dis_100 K L Z)
    {ξ : Space_1 n} {t t' : ℂ} (hΔ : MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ≠ 0) (ht : eval_nested_mv_polynomial Z.eqn (ξ, t) = 0)
    (ht' : eval_nested_mv_polynomial Z.eqn (ξ, t') = 0) (hlt : ‖t - t'‖ < invariant_set_functional K L Z ξ) : t = t' := by
  by_contra eva_108
  have h1 := hsep ξ t t' hΔ ht ht' eva_108
  have hpos : 0 < K * (1 + ‖ξ‖) ^ L := by positivity
  rw [invariant_set_functional, lt_div_iff₀ hpos] at hlt
  nlinarith

private theorem root_proximity_of_separation {K : ℝ} {L : ℕ} {Z : SeparatingFormFamily n} (hK : 0 < K) (hsep : dis_100 K L Z)
    {q : Space_1 (n + 1)} {t : ℂ} (hΔ : MvPolynomial.eval (Fin.tail q) Z.scaled_ball_mean_le_integral ≠ 0)
    (ht : eval_nested_mv_polynomial Z.eqn (Fin.tail q, t) = 0) (hq : ‖q 0 - t‖ < invariant_set_functional K L Z (Fin.tail q) / 2) :
    invariant_complex_weight K L Z q = t := by
  unfold invariant_complex_weight
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := hex.choose_spec
    refine separated_parameter_estimate hK hsep hΔ h1 ht ?_
    calc ‖hex.choose - t‖ = ‖(q 0 - t) - (q 0 - hex.choose)‖ := by congr 1; ring
      _ ≤ ‖q 0 - t‖ + ‖q 0 - hex.choose‖ := norm_sub_le _ _
      _ < _ := by linarith
  · exact absurd ⟨t, ht, hq⟩ hex

private theorem analytic_at_invariant_transform (κ : ℝ) (A : ℕ) (Z : SeparatingFormFamily n) {q : Space_1 (n + 1)}
    (hq : MvPolynomial.eval (Fin.tail q) Z.scaled_ball_mean_le_integral ≠ 0) : AnalyticAt ℂ (invariant_family_transform κ A Z) q := by
  rw [analyticAt_pi_iff]
  intro j
  have hw : AnalyticAt ℂ (fun q : Space_1 (n + 1) => Function.update q 0 1 j) q := by
    by_cases hj : j = 0
    · subst hj; simp only [Function.update_self]; exact analyticAt_const
    · simp only [Function.update_of_ne hj]
      exact (ContinuousLinearMap.proj j : Space_1 (n + 1) →L[ℂ] ℂ).analyticAt q
  exact ((analyticAt_const.mul (AnalyticEvaluation_1.analytic_at_nested_eval_tail Z.eqn q)).mul (hw.pow A)).div
    ((AnalyticEvaluation_1.analytic_at_eval_tail Z.scaled_ball_mean_le_integral q).pow _) (pow_ne_zero _ hq)

private theorem nested_polynomial_value_bound {κ : ℝ} {A : ℕ} {Z : SeparatingFormFamily n} (hκ : 0 < κ) {q : Space_1 (n + 1)}
    (hΔ : MvPolynomial.eval (Fin.tail q) Z.scaled_ball_mean_le_integral ≠ 0) (hq : exists_bounded_radical_certificate (invariant_family_transform κ A Z q) < 1) :
    κ * ‖eval_nested_mv_polynomial Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A <
      2 ^ A * ‖MvPolynomial.eval (Fin.tail q) Z.scaled_ball_mean_le_integral‖ ^ Z.eqn.natDegree := by
  set w := Function.update q 0 1 with h_arg_5646
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖w j‖) Finset.univ_nonempty
  have hw0 : ‖w 0‖ = 1 := by simp [w]
  have htail : ‖Fin.tail q‖ ≤ ‖w j‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have hi : Fin.tail q i = w i.succ := by
      simp [w, Fin.tail]
    rw [hi]; exact hj _ (Finset.mem_univ _)
  have h1 : (1 : ℝ) ≤ ‖w j‖ := hw0 ▸ hj 0 (Finset.mem_univ _)
  have hM : 1 + ‖Fin.tail q‖ ≤ 2 * ‖w j‖ := by linarith
  have h_le_4490 : ‖invariant_family_transform κ A Z q j‖ < 1 := by
    have hle : ‖invariant_family_transform κ A Z q j‖ ^ 2 ≤ exists_bounded_radical_certificate (invariant_family_transform κ A Z q) :=
      Finset.single_le_sum (f := fun i => ‖invariant_family_transform κ A Z q i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j)
    nlinarith [norm_nonneg (invariant_family_transform κ A Z q j)]
  have com_102 : ‖invariant_family_transform κ A Z q j‖ = κ * ‖eval_nested_mv_polynomial Z.eqn (Fin.tail q, q 0)‖ * ‖w j‖ ^ A /
      ‖MvPolynomial.eval (Fin.tail q) Z.scaled_ball_mean_le_integral‖ ^ Z.eqn.natDegree := by
    simp [invariant_family_transform, w, norm_pow, abs_of_pos hκ]
  rw [com_102, div_lt_one (by positivity)] at h_le_4490
  calc κ * ‖eval_nested_mv_polynomial Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A
      ≤ κ * ‖eval_nested_mv_polynomial Z.eqn (Fin.tail q, q 0)‖ * (2 * ‖w j‖) ^ A := by gcongr
    _ = 2 ^ A * (κ * ‖eval_nested_mv_polynomial Z.eqn (Fin.tail q, q 0)‖ * ‖w j‖ ^ A) := by ring
    _ < _ := mul_lt_mul_of_pos_left h_le_4490 (by positivity)


private theorem analytic_growth_estimate {K h_arg_5457 : ℝ} {L h_loc_20909 : ℕ} {Z : SeparatingFormFamily n} (hK : 0 < K) (h_loc_12832 : 0 ≤ h_arg_5457)
    (h_le_4522 : ∀ ξ : Space_1 n, ‖MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral‖ ≤ h_arg_5457 * (1 + ‖ξ‖) ^ h_loc_20909) {ξ : Space_1 n} {s : ℂ}
    (hΔ : MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ≠ 0)
    (hq : ((4 * K) ^ Z.eqn.natDegree + h_arg_5457 ^ Z.eqn.natDegree) * ‖eval_nested_mv_polynomial Z.eqn (ξ, s)‖ *
      (1 + ‖ξ‖) ^ ((L + h_loc_20909) * Z.eqn.natDegree) < ‖MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral‖ ^ Z.eqn.natDegree) :
    ∃ t, eval_nested_mv_polynomial Z.eqn (ξ, t) = 0 ∧ ‖s - t‖ < 1 ∧ ‖s - t‖ < invariant_set_functional K L Z ξ / 4 := by
  set d := Z.eqn.natDegree
  set M := 1 + ‖ξ‖ with h_arg_5284
  set δ := ‖MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral‖
  set y := ‖eval_nested_mv_polynomial Z.eqn (ξ, s)‖
  have hM1 : 1 ≤ M := by simp [M]
  have h_lt_1269 : 0 < M := by linarith
  have hδ : 0 < δ := norm_pos_iff.2 hΔ
  have hy : 0 ≤ y := norm_nonneg _
  have h_lt_213 : 0 < h_arg_5457 := by
    rcases h_loc_12832.lt_or_eq with h | h
    · exact h
    · have := h_le_4522 ξ; rw [← h, zero_mul] at this; linarith
  have h_mem_252 : M ^ (h_loc_20909 * d) ≤ M ^ ((L + h_loc_20909) * d) := pow_le_pow_right₀ hM1 (by nlinarith)
  have adm_100 : M ^ (L * d) ≤ M ^ ((L + h_loc_20909) * d) := pow_le_pow_right₀ hM1 (by nlinarith)
  have bounded_field_representation_one : y < 1 := by
    have h_loc_7233 : δ ^ d ≤ h_arg_5457 ^ d * M ^ ((L + h_loc_20909) * d) := by
      calc δ ^ d ≤ (h_arg_5457 * M ^ h_loc_20909) ^ d := pow_le_pow_left₀ hδ.le (h_le_4522 ξ) d
        _ = h_arg_5457 ^ d * M ^ (h_loc_20909 * d) := by rw [mul_pow, ← pow_mul]
        _ ≤ _ := by gcongr
    have hlt : h_arg_5457 ^ d * M ^ ((L + h_loc_20909) * d) * y < h_arg_5457 ^ d * M ^ ((L + h_loc_20909) * d) * 1 := by
      have : h_arg_5457 ^ d * y * M ^ ((L + h_loc_20909) * d) ≤ ((4 * K) ^ d + h_arg_5457 ^ d) * y * M ^ ((L + h_loc_20909) * d) := by
        gcongr; exact le_add_of_nonneg_left (by positivity)
      nlinarith
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have h_loc_12738 : invariant_set_functional K L Z ξ / 4 = δ / (4 * K * M ^ L) := by
    rw [invariant_set_functional, ← h_arg_5284, div_div]; congr 1; ring
  have h_lt_1010 : y < (invariant_set_functional K L Z ξ / 4) ^ d := by
    rw [h_loc_12738, div_pow, lt_div_iff₀ (by positivity)]
    have : y * (4 * K * M ^ L) ^ d ≤ ((4 * K) ^ d + h_arg_5457 ^ d) * y * M ^ ((L + h_loc_20909) * d) := by
      rw [mul_pow, ← pow_mul]
      calc y * ((4 * K) ^ d * M ^ (L * d)) ≤ y * ((4 * K) ^ d * M ^ ((L + h_loc_20909) * d)) := by gcongr
        _ = (4 * K) ^ d * y * M ^ ((L + h_loc_20909) * d) := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
    linarith
  have h_lt_1065 : 0 < invariant_set_functional K L Z ξ / 4 := by rw [h_loc_12738]; positivity
  set ρ := min 1 (invariant_set_functional K L Z ξ / 4)
  have hρ : 0 < ρ := lt_min one_pos h_lt_1065
  have h_lt_1033 : y < ρ ^ d := by
    rcases min_choice 1 (invariant_set_functional K L Z ξ / 4) with h | h
    · rw [show ρ = 1 from h, one_pow]; exact bounded_field_representation_one
    · rw [show ρ = invariant_set_functional K L Z ξ / 4 from h]; exact h_lt_1010
  obtain ⟨t, ht, hst⟩ := PolynomialGrowth_3.exists_nearby_root Z ξ s hρ h_lt_1033
  exact ⟨t, ht, hst.trans_le (min_le_left _ _), hst.trans_le (min_le_right _ _)⟩

private theorem invariant_transform_separation {K : ℝ} {L : ℕ} {Z : SeparatingFormFamily n} (hK : 0 < K)
    (hsep : dis_100 K L Z) {q : Space_1 (n + 1)} {t : ℂ}
    (hΔ : MvPolynomial.eval (Fin.tail q) Z.scaled_ball_mean_le_integral ≠ 0) (ht : eval_nested_mv_polynomial Z.eqn (Fin.tail q, t) = 0)
    (hq : ‖q 0 - t‖ < invariant_set_functional K L Z (Fin.tail q) / 4) : DifferentiableAt ℂ (invariant_complex_weight K L Z) q := by
  obtain ⟨c, hc0, hc⟩ := AnalyticEvaluation_1.exists_nonzero_vertical_derivative Z hΔ ht
  obtain ⟨φ, hφt, h_diff_31, h_loc_19537⟩ :=
    StrictComplexDerivatives.exists_differentiable_local_section (AnalyticEvaluation_1.cont_diff_at_nested_eval Z.eqn _) hc hc0 ht
  let T : Space_1 (n + 1) →L[ℂ] Space_1 n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have hT : ∀ q', T q' = Fin.tail q' := fun q' => rfl
  have hgd : DifferentiableAt ℂ (fun q' => φ (T q')) q := h_diff_31.comp q T.differentiableAt
  have h_lt_42 : ∀ᶠ q' in 𝓝 q, eval_nested_mv_polynomial Z.eqn (Fin.tail q', φ (T q')) = 0 :=
    (T.continuous.tendsto q).eventually h_loc_19537
  have h_cont_21 : Continuous fun q' : Space_1 (n + 1) => MvPolynomial.eval (T q') Z.scaled_ball_mean_le_integral :=
    (MvPolynomial.continuous_eval Z.scaled_ball_mean_le_integral).comp T.continuous
  have h_loc_17698 : ∀ᶠ q' in 𝓝 q, MvPolynomial.eval (T q') Z.scaled_ball_mean_le_integral ≠ 0 :=
    h_cont_21.continuousAt.eventually_ne hΔ
  have h_cont_40 : Continuous fun q' : Space_1 (n + 1) => invariant_set_functional K L Z (T q') / 2 := by
    unfold invariant_set_functional
    refine ((h_cont_21.norm.div ?_ fun q' => ?_).div_const 2)
    · exact continuous_const.mul ((continuous_const.add T.continuous.norm).pow L)
    · positivity
  have h_cont_95 : ContinuousAt (fun q' : Space_1 (n + 1) => ‖q' 0 - φ (T q')‖) q :=
    ((continuous_apply 0).continuousAt.sub hgd.continuousAt).norm
  have h_lt_439 : 0 < invariant_set_functional K L Z (Fin.tail q) := by
    unfold invariant_set_functional; exact div_pos (norm_pos_iff.2 hΔ) (by positivity)
  have h_lt_1011 : ∀ᶠ q' in 𝓝 q, ‖q' 0 - φ (T q')‖ < invariant_set_functional K L Z (T q') / 2 := by
    refine h_cont_95.eventually_lt h_cont_40.continuousAt ?_
    show ‖q 0 - φ (Fin.tail q)‖ < invariant_set_functional K L Z (Fin.tail q) / 2
    rw [hφt]; linarith
  have heq : invariant_complex_weight K L Z =ᶠ[𝓝 q] fun q' => φ (T q') := by
    filter_upwards [h_lt_42, h_loc_17698, h_lt_1011] with q' h1 h2 h3
    exact root_proximity_of_separation hK hsep h2 h1 h3
  exact hgd.congr_of_eventuallyEq heq


theorem analytic_comparison_condition_holds : differential_measure_of_analytic_matrix := by
  intro hL n Z
  obtain ⟨K1, L1, hK1, hsep⟩ := PolynomialGrowth_3.root_separation_bound Z
  obtain ⟨K2, L2, hK2, h_loc_19040⟩ := PolynomialGrowth_3.eval_le_mul_dist_root Z
  obtain ⟨h_arg_5457, h_loc_20909, h_loc_12832, h_le_4522⟩ := DifferentialIntegration.polynomial_bound_of_box_measure.PolynomialDifferentiation_5.exists_norm_mv_polynomial_eval_le_pow Z.scaled_ball_mean_le_integral
  set d := Z.eqn.natDegree with hd
  set A := (L1 + h_loc_20909) * d with hA
  set κ : ℝ := 2 ^ A * ((4 * K1) ^ d + h_arg_5457 ^ d) with h_loc_12486
  have hκ : 0 < κ := by positivity
  obtain ⟨c0, hc0⟩ := pow_unbounded_of_one_lt h_arg_5457 (by norm_num : (1 : ℝ) < 2)
  obtain ⟨c1, hc1⟩ := pow_unbounded_of_one_lt ((2 * K1) ^ 2) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, hc3⟩ := pow_unbounded_of_one_lt (((n + 1 : ℝ) * κ * K2) ^ 2) (by norm_num : (1 : ℝ) < 2)
  have hlo_102 : ∀ q : Space_1 (n + 1), MvPolynomial.eval (Fin.tail q) Z.scaled_ball_mean_le_integral ≠ 0 →
      exists_bounded_radical_certificate (invariant_family_transform κ A Z q) < 1 → ((4 * K1) ^ d + h_arg_5457 ^ d) * ‖eval_nested_mv_polynomial Z.eqn (Fin.tail q, q 0)‖ *
        (1 + ‖Fin.tail q‖) ^ ((L1 + h_loc_20909) * d) < ‖MvPolynomial.eval (Fin.tail q) Z.scaled_ball_mean_le_integral‖ ^ d := by
    intro q h1 h2
    have h := nested_polynomial_value_bound hκ h1 h2
    have h_loc_10225 : (0 : ℝ) < 2 ^ A := by positivity
    refine lt_of_mul_lt_mul_left ?_ h_loc_10225.le
    calc 2 ^ A * (((4 * K1) ^ d + h_arg_5457 ^ d) * ‖eval_nested_mv_polynomial Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A)
        = κ * ‖eval_nested_mv_polynomial Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A := by rw [h_loc_12486]; ring
      _ < _ := h
  have h_lt_439 : ∀ ξ : Space_1 n, MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral ≠ 0 → 0 < invariant_set_functional K1 L1 Z ξ := fun ξ hΔ => by
    unfold invariant_set_functional; exact div_pos (norm_pos_iff.2 hΔ) (by positivity)
  refine ⟨{q | MvPolynomial.eval (Fin.tail q) Z.scaled_ball_mean_le_integral ≠ 0 ∧ exists_bounded_radical_certificate (invariant_family_transform κ A Z q) < 1}, invariant_complex_weight K1 L1 Z,
    2 * (d + 1) + 2 * (L1 + (L2 + A)) + (c0 + h_loc_20909) + c1 + curve_point_vanishing_of_fiber_hypotheses + 1, ?_, ?_, ?_, ?_⟩
  · have hT : Continuous fun q : Space_1 (n + 1) => Fin.tail q := continuous_pi fun i => continuous_apply i.succ
    exact SmoothFiniteProducts.small_certificate_locus_estimate (g := fun q => MvPolynomial.eval (Fin.tail q) Z.scaled_ball_mean_le_integral)
      hL ((MvPolynomial.continuous_eval Z.scaled_ball_mean_le_integral).comp hT)
      (fun q _ => AnalyticEvaluation_1.analytic_at_eval_tail Z.scaled_ball_mean_le_integral q) (fun q hq => analytic_at_invariant_transform κ A Z hq)
  · intro q hq
    obtain ⟨t, ht, -, hlt⟩ := analytic_growth_estimate hK1 h_loc_12832 h_le_4522 hq.1 (hlo_102 q hq.1 hq.2)
    exact (invariant_transform_separation hK1 hsep hq.1 ht hlt).differentiableWithinAt
  · intro q hq
    obtain ⟨t, ht, h1, hlt⟩ := analytic_growth_estimate hK1 h_loc_12832 h_le_4522 hq.1 (hlo_102 q hq.1 hq.2)
    have hσ := h_lt_439 _ hq.1
    rw [root_proximity_of_separation hK1 hsep hq.1 ht (by linarith)]
    exact ⟨⟨ht, hq.1⟩, h1.le⟩
  · rintro ⟨ξ, t⟩ ⟨ht, hΔ⟩ s hs
    simp only [SeparatingFormFamily.field_tower_derivation_property_of_uniformity] at ht hΔ hs ⊢
    set M := 1 + ‖ξ‖ with h_arg_5284
    set δ := ‖MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral‖ with h_arg_13908
    have hδ : 0 < δ := norm_pos_iff.2 hΔ
    have hM1 : 1 ≤ M := by simp [M]
    have h_loc_16538 : 0 ≤ exists_bounded_radical_certificate ξ := Finset.sum_nonneg fun i _ => by positivity
    have hN : 2 ≤ 2 + exists_bounded_radical_certificate ξ := by linarith
    have hMN : M ≤ 2 + exists_bounded_radical_certificate ξ := by
      have hξ : ‖ξ‖ ≤ 1 + exists_bounded_radical_certificate ξ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        have hi : ‖ξ i‖ ^ 2 ≤ exists_bounded_radical_certificate ξ := Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2)
          (fun i _ => by positivity) (Finset.mem_univ i)
        nlinarith [norm_nonneg (ξ i)]
      simp only [M]; linarith
    have h_loc_17525 : δ ≤ (2 + exists_bounded_radical_certificate ξ) ^ (c0 + h_loc_20909) := by
      calc δ ≤ h_arg_5457 * M ^ h_loc_20909 := h_le_4522 ξ
        _ ≤ 2 ^ c0 * (2 + exists_bounded_radical_certificate ξ) ^ h_loc_20909 := by gcongr
        _ ≤ (2 + exists_bounded_radical_certificate ξ) ^ c0 * (2 + exists_bounded_radical_certificate ξ) ^ h_loc_20909 := by gcongr
        _ = (2 + exists_bounded_radical_certificate ξ) ^ (c0 + h_loc_20909) := (pow_add _ _ _).symm
    have hi := scaled_square_lt (k := 1) (L := L1) (c := c1) (K := 2 * K1) hδ hN
      h_loc_17525 hM1 hMN (by positivity) hc1.le (by omega) hs
    have hii := scaled_square_lt (k := 0) (L := 0) (c := 0) (K := 1) hδ hN
      h_loc_17525 hM1 hMN one_pos (by norm_num) (by omega) hs
    have h_loc_4353 := scaled_square_lt (k := d) (L := L2 + A) (c := curve_point_vanishing_of_fiber_hypotheses) (K := (n + 1 : ℝ) * κ * K2)
      hδ hN h_loc_17525 hM1 hMN (by positivity) hc3.le (by omega) hs
    simp only [pow_zero, mul_one, pow_one] at hi hii
    have h_loc_2946 : ‖s - t‖ < invariant_set_functional K1 L1 Z ξ / 2 := by
      have : invariant_set_functional K1 L1 Z ξ / 2 = δ / (2 * K1 * M ^ L1) := by
        rw [invariant_set_functional, ← h_arg_5284, div_div]; congr 1; ring
      rw [this, lt_div_iff₀ (by positivity)]; linarith
    have hP : ‖eval_nested_mv_polynomial Z.eqn (ξ, s)‖ ≤ K2 * M ^ L2 * ‖s - t‖ := h_loc_19040 ξ t s ht hii.le
    have hw : ∀ j, ‖Function.update (Fin.cons s ξ : Space_1 (n + 1)) 0 1 j‖ ≤ M := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [M]
      · rw [Function.update_of_ne (Fin.succ_ne_zero i), Fin.cons_succ]
        exact (norm_le_pi_norm ξ i).trans (by simp [M])
    set X := κ * (K2 * M ^ L2 * ‖s - t‖) * M ^ A / δ ^ d with h_loc_21112
    have h_loc_24386 : 0 ≤ X := by positivity
    have h_loc_22134 : (n + 1 : ℝ) * X < 1 := by
      rw [h_loc_21112, mul_div_assoc', div_lt_one (by positivity)]
      calc (n + 1 : ℝ) * (κ * (K2 * M ^ L2 * ‖s - t‖) * M ^ A)
          = ‖s - t‖ * ((n + 1 : ℝ) * κ * K2 * M ^ (L2 + A)) := by rw [pow_add]; ring
        _ < δ ^ d := h_loc_4353
    have hX1 : X ≤ 1 := by nlinarith
    have h_le_4490 : ∀ j, ‖invariant_family_transform κ A Z (Fin.cons s ξ) j‖ ≤ X := by
      intro j
      have com_102 : ‖invariant_family_transform κ A Z (Fin.cons s ξ) j‖ = κ * ‖eval_nested_mv_polynomial Z.eqn (ξ, s)‖ *
          ‖Function.update (Fin.cons s ξ : Space_1 (n + 1)) 0 1 j‖ ^ A / δ ^ d := by
        simp only [invariant_family_transform, Fin.tail_cons, Fin.cons_zero, norm_mul, norm_div, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hκ, δ, ← hd]
      rw [com_102, h_loc_21112]
      gcongr
      exact hw j
    refine ⟨⟨by simpa using hΔ, ?_⟩, root_proximity_of_separation hK1 hsep (by simpa using hΔ) (by simpa using ht)
      (by simpa using h_loc_2946)⟩
    calc exists_bounded_radical_certificate (invariant_family_transform κ A Z (Fin.cons s ξ)) ≤ ∑ _j : Fin (n + 1), X ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h_le_4490 j) 2
      _ = (n + 1 : ℝ) * X ^ 2 := by simp
      _ ≤ (n + 1 : ℝ) * X := by gcongr; nlinarith
      _ < 1 := h_loc_22134

end w_arith.Hyperbolic_1
