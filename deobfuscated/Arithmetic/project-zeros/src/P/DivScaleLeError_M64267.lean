module

public import P.NegMulErrorBound_M48366
public import P.ScaleErrorLeNegMulBound_M41967
public import P.IndependentPairApproximation_M17583
public import P.IndexedPresentationEstimate_M10356

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularDensity

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

theorem div_scale_le_error (hT : modular_divisibility_data_condition_1 sc) : 32 / sc.T ≤ neg_mul_error_bound sc 1 := by
  have h_loc_21473 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_loc_21473
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos h_loc_18580 _
  have h_loc_19033 : u ≠ 0 := hu0.ne'
  have h_loc_23 : sc.T = u ^ 3 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le]; norm_num
  have hlo_101 : neg_mul_error_bound sc 1 = u⁻¹ := by
    unfold neg_mul_error_bound; rw [pow_one, Real.rpow_neg h_loc_18580.le, ← hu]
  have h_loc_2716 : 10 ≤ u := by
    by_contra h
    push_neg at h
    have hlt : u ^ 3 < 10 ^ 3 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [h_loc_23] at h_loc_21473
    exact (not_le.2 hlt) h_loc_21473
  rw [hlo_101, h_loc_23, div_le_iff₀ (by positivity)]
  have h3 : u⁻¹ * u ^ 3 = u ^ 2 := by field_simp
  rw [h3]
  nlinarith

theorem bin_entropy_add_le_sq_1 {π L x : ℝ} (h0 : 0 ≤ π) (hx : 0 < x) (hx1 : x ≤ 1 / 100) (hπ : π ≤ x ^ 4)
    (hL : π * L ≤ x ^ 2) : Real.binEntropy π + π * L ≤ (2 * x) ^ 2 := by
  have h_le_4468 : x ^ 4 ≤ 1 := pow_le_one₀ hx.le (by linarith)
  have hb := bin_entropy_le_three_mul_rpow h0 (by linarith)
  have hr : π ^ ((3 : ℝ) / 4) ≤ x ^ 3 := by
    calc π ^ ((3 : ℝ) / 4) ≤ (x ^ 4) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hπ (by norm_num)
      _ = x ^ 3 := by rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx.le]; norm_num
  have hx3 : x ^ 3 ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : x ≤ 1) (sq_nonneg x)
    nlinarith
  nlinarith

theorem joint_residue_uniformity (hT : modular_divisibility_data_condition_1 sc) {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc q a) (J' : w.InvariantPairApproximation sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : characteristic_locus → ZMod q}
    {Y' : characteristic_locus → ZMod q'} (hXY : siegel_uniformization_1 (exi_114 X Y')) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) :
    dist (J.Y (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ neg_mul_error_bound sc 1 := by
  obtain ⟨hX, hY, h_arg_29⟩ := uniform_pair_iff.1 hXY
  have hX' : siegel_uniformization_1 (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y')) :=
    (Indep.finite_polynomial_system_estimate hX h_arg_29 fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.tau_pos
  have h_loc_21473 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have he : 0 < sc.e := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / 100 := sc.ultrascale_error_le
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_ne_zero_449 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have integral_base_eq : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hlo_172 : (q' : ℝ) / q ≤ (sc.T ^ 4)⁻¹ := by
    rw [div_le_iff₀ tan_101, inv_mul_eq_div, le_div_iff₀ integral_base_eq]; exact hq
  have h_le_8607 : sc.τ ≤ (sc.T ^ 4)⁻¹ := by
    have h1 : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.tau_eq_1
    have h2 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
    calc sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := h1
      _ ≤ 1 / sc.T ^ 4 := by gcongr
      _ = (sc.T ^ 4)⁻¹ := one_div _
  have h_loc_2861 : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 integral_base_eq.le
  obtain ⟨τ₀, h_loc_6163⟩ : ∃ τ₀ : ℝ, τ₀ = sc.τ / 10 + (sc.τ / 10 + sc.τ / 10 + (sc.T ^ 4)⁻¹) := ⟨_, rfl⟩
  have h_le_5775 : 0 ≤ τ₀ := by rw [h_loc_6163]; positivity
  have h_le_2779 : τ₀ ≤ 2 * (sc.T ^ 4)⁻¹ := by rw [h_loc_6163]; linarith
  have h_loc_3384 : (sc.T ^ 4)⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (le_trans h_loc_22210 (le_self_pow₀ (by linarith) (by norm_num)))
  have h_le_139 : τ₀ ≤ 1 / 2 := by linarith
  have h_loc_11946 : exists_uniform_approximation_exponent τ₀ sc.T ≤ 4 / sc.T := by
    have hx : (0 : ℝ) < 2 / sc.T := by positivity
    have hx1 : 2 / sc.T ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h_le_4468 : (2 / sc.T) ^ 4 = 16 * (sc.T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
    have h4 : τ₀ * sc.T ^ 4 ≤ 2 := by
      have := mul_le_mul_of_nonneg_right h_le_2779 integral_base_eq.le
      rwa [mul_assoc, inv_mul_cancel₀ integral_base_eq.ne', mul_one] at this
    have hL : τ₀ * sc.T ≤ (2 / sc.T) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have h5 : τ₀ * sc.T ^ 3 ≤ τ₀ * sc.T ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) h_le_5775
      have e1 : τ₀ * sc.T * sc.T ^ 2 = τ₀ * sc.T ^ 3 := by ring
      rw [e1]; linarith
    have hb := bin_entropy_add_le_sq_1 h_le_5775 hx hx1 (by rw [h_le_4468]; linarith) hL
    unfold exists_uniform_approximation_exponent
    rw [show 4 / sc.T = √((2 * (2 / sc.T)) ^ 2) by rw [Real.sqrt_sq (by positivity)]; ring]
    exact Real.sqrt_le_sqrt hb
  have h_loc_22551 : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y'))) ⊞₂ w.A.map_105 P (J'.Y Y'))
        (w.A.map_105 P (J.Y X) ⊞₂ w.A.map_105 P (J'.Y Y')) ≤ 4 * sc.e + 4 * exists_uniform_approximation_exponent τ₀ sc.T := by
    have n₁ : sc.ω.hol_101 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.hol_101 sc.e _ := J.names X hX
    have n₃ : sc.ω.hol_101 sc.e _ := J'.names Y' hY
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω n₁ n₂) n₃)
      (by linarith) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_le_6114 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_loc_19448) (Nat.cast_nonneg _)).trans sc.log_bound_eq
    obtain ⟨E, h_arg_9144, h_loc_108, hE, h_loc_17103, hsum⟩ := uniformization_nonzero_frame hXY ((P : ℕ) ^ sc.n)
    obtain ⟨h_loc_22855, h_arg_7935, h_loc_24041⟩ := uniform_pair_iff.1 h_loc_108
    have parabolic_lie_automorphism_iff_real : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ tan_101]; push_cast; linarith only [h_mem_1963, J.hat]
    have h_loc_2278 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_ne_zero_449]; push_cast; linarith only [h_mem_1963, J'.hat]
    have h_loc_3434 : siegel_uniformization_1 fun ω => E ω + h_arg_9144 ω := (Indep.finite_polynomial_system_estimate h_arg_7935 h_loc_24041.symm fun c => Equiv.addLeft c).1
    obtain ⟨E₁, h_loc_9427⟩ := J.invariant_pair_prime_approximation w hX' P hP
    have hpr := modular_event_bound.approximation_disagreement_bound h_loc_9427 (⟨h_loc_3434, hsum⟩ : modular_event_bound _ (fun ω => E ω + h_arg_9144 ω) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y'))))
    have hc := w.uniformization_error_bound P J.concatenate_intervals J.le_one h_loc_9427.eventually_norm_sub_fderiv_le_second_variable h_loc_3434 (τ₀ := τ₀)
      (hpr.trans (by rw [h_loc_6163]; linarith)) h_le_139 h_le_6114
    have d₁ := h₁ E₁ (modular_event_bound.mono h_loc_9427 (by linarith))
    have d₂ := h₂ E ⟨h_loc_22855, by linarith⟩
    have d₃ := h₃ h_arg_9144 ⟨h_arg_7935, by linarith⟩
    have hcone : w.con_100 P sc.n a (fun ω => E ω + h_arg_9144 ω) ⊞₂ w.con_100 P sc.n a' h_arg_9144 =
        w.con_100 P sc.n a E ⊞₂ w.con_100 P sc.n a' h_arg_9144 := by
      simp only [FlatUltrafilterModel.con_100, dif_pos h7]
      rw [← (w.core P).map_pair_add, ← (w.core P).map_pair_add]
      congr 1
      have := com_125.Cone.filtration_sum_of_shift_le (w.sys P h7) J.concatenate_intervals J'.concatenate_intervals 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_loc_108
      simpa using this
    have d₁' : dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y')))) (w.con_100 P sc.n a fun ω => E ω + h_arg_9144 ω) ≤
        sc.e + 4 * exists_uniform_approximation_exponent τ₀ sc.T := (dist_triangle _ _ _).trans (add_le_add d₁ hc)
    calc dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y'))) ⊞₂ w.A.map_105 P (J'.Y Y'))
          (w.A.map_105 P (J.Y X) ⊞₂ w.A.map_105 P (J'.Y Y'))
        ≤ dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y'))) ⊞₂ w.A.map_105 P (J'.Y Y'))
            (w.con_100 P sc.n a (fun ω => E ω + h_arg_9144 ω) ⊞₂ w.con_100 P sc.n a' h_arg_9144) +
          dist (w.con_100 P sc.n a (fun ω => E ω + h_arg_9144 ω) ⊞₂ w.con_100 P sc.n a' h_arg_9144)
            (w.A.map_105 P (J.Y X) ⊞₂ w.A.map_105 P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ ((sc.e + 4 * exists_uniform_approximation_exponent τ₀ sc.T) + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (dist_translate_scaled_sum _ _ _ _) (add_le_add d₁' d₃)) ?_
          rw [hcone]
          refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
          rw [dist_comm (w.con_100 P sc.n a E), dist_comm (w.con_100 P sc.n a' h_arg_9144)]
          exact add_le_add d₂ d₃
      _ = 4 * sc.e + 4 * exists_uniform_approximation_exponent τ₀ sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_thirtieth_power sc.cubic_splitting_bound
  have h_lt_922 : sc.e ≤ 1 := by linarith
  have h_loc_10555 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [h_lt_922, hG, he]
  have key := w.ultrascale_weighted_fiber_estimate sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) h_loc_22551
  have h32 := div_scale_le_error hT
  have h_loc_451 := NonnegativeLogarithms.scale_error_le_neg_mul_bound hT
  have h_loc_17865 : 48 * sc.e ≤ 1000 * sc.T * sc.e := by nlinarith
  have h_lt_382 : 16 / sc.T = (32 / sc.T) / 2 := by ring
  have h_le_8470 : 4 * exists_uniform_approximation_exponent τ₀ sc.T ≤ 16 / sc.T := by
    have : 4 * (4 / sc.T) = 16 / sc.T := by ring
    linarith
  linarith

theorem residue_shift_le {a b : ℕ → ℝ → ℝ≥0} (hab : ∀ m μ, a m μ ≤ b m μ) {Q Q' : ℕ} [NeZero Q]
    [NeZero Q'] (J : w.InvariantPairApproximation sc Q a) (J' : w.InvariantPairApproximation sc Q' b) (hQ : (Q' : ℝ) * sc.T ^ 4 ≤ Q) (hT : modular_divisibility_data_condition_1 sc) :
    Le (residue_shift_2 Q Q') J.toEquivariantApproximation.toInv_100 J'.toEquivariantApproximation.toInv_100 (neg_mul_error_bound sc 1) := by
  refine ⟨fun d => (Equiv.addRight (((d.val : ℕ) : ZMod Q))).bijective, fun A X h_le_5470 => ?_⟩
  have h_loc_20222 : (fun o => residue_shift_2 Q Q' (A o) (X o)) = valuation_of_directional_difference A (exists_uniform_adjoint_residual_bound X) := by
    funext o; simp [residue_shift_2, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
  show dist (J.Y A ⊞₂ J'.Y X) (J.Y (fun o => residue_shift_2 Q Q' (A o) (X o)) ⊞₂ J'.Y X) ≤ neg_mul_error_bound sc 1
  rw [h_loc_20222, dist_comm]
  exact joint_residue_uniformity hT J J' hab h_le_5470 hQ

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularDensity
