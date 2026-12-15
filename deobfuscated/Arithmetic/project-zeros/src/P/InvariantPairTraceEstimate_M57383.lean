module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.IndependentPairApproximation_M17583
public import P.ApproximationExponentLe_M83637

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteResidueMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem invariant_pair_trace_estimate_1 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] {a₁ a₂ : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q₁ a₁)
    (J' : w.InvariantPairApproximation sc q₂ a₂) (ha : ∀ m μ, a₁ m μ ≤ a₂ m μ) {X : characteristic_locus → ZMod q₁} {Y' : characteristic_locus → ZMod q₂}
    (hXY : siegel_uniformization_1 (exi_114 X Y')) {τ₀ : ℝ} (h_loc_6163 : τ₀ ≤ 1 / 8) (hq : (q₂ : ℝ) ≤ τ₀ * q₁) :
    dist (J.Y (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤
      24 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
  obtain ⟨hX, hY, h_arg_29⟩ := uniform_pair_iff.1 hXY
  have hX' : siegel_uniformization_1 (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y')) :=
    (Indep.finite_polynomial_system_estimate hX h_arg_29 fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q₁)).1
  have hτ : 0 < sc.τ := sc.tau_pos
  have tan_101 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have h_ne_zero_449 : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have he : 0 < sc.e := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / 100 := sc.ultrascale_error_le
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ 1 / 100 := (div_le_self he.le (by linarith)).trans he1
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_eq_1
      _ ≤ (sc.e / sc.T) ^ 1 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by simpa using h1
  have h_le_5775 : 0 ≤ τ₀ := by
    by_contra hn
    push_neg at hn
    nlinarith only [hn, tan_101, h_ne_zero_449, hq]
  have eq_zero_of_rat_mul_integral : 0 ≤ exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have h_loc_22551 : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y'))) ⊞₂ w.A.map_105 P (J'.Y Y'))
        (w.A.map_105 P (J.Y X) ⊞₂ w.A.map_105 P (J'.Y Y')) ≤ 4 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.hol_101 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.hol_101 sc.e _ := J.names X hX
    have n₃ : sc.ω.hol_101 sc.e _ := J'.names Y' hY
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.linear_count_le_log_cube (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
    obtain ⟨E, h_arg_9144, h_loc_108, hE, h_loc_17103, hsum⟩ := uniformization_nonzero_frame hXY ((P : ℕ) ^ sc.n)
    obtain ⟨h_loc_22855, h_arg_7935, h_loc_24041⟩ := uniform_pair_iff.1 h_loc_108
    obtain ⟨E'', h_loc_129⟩ := exists_prime_power_coordinate_pair (m := ((P : ℕ) ^ sc.n)) hX'
    have parabolic_lie_automorphism_iff_real : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q₁ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ tan_101]; push_cast; linarith only [h_mem_1963, J.hat]
    have h_loc_2278 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q₂ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_ne_zero_449]; push_cast; linarith only [h_mem_1963, J'.hat]
    have hlo_172 : (q₂ : ℝ) / q₁ ≤ τ₀ := by rw [div_le_iff₀ tan_101]; linarith
    have h_ne_zero_275 : siegel_uniformization_1 (fun ω => E ω + h_arg_9144 ω) := (Indep.finite_polynomial_system_estimate h_arg_7935 h_loc_24041.symm fun c => Equiv.addLeft c).1
    have d₁ := h₁ E'' ⟨h_loc_129.1, by linarith [h_loc_129.2]⟩
    have d₂ := h₂ E ⟨h_loc_22855, by linarith⟩
    have d₃ := h₃ h_arg_9144 ⟨h_arg_7935, by linarith⟩
    have hcone : w.con_100 P sc.n a₁ (fun ω => E ω + h_arg_9144 ω) ⊞₂ w.con_100 P sc.n a₂ h_arg_9144 =
        w.con_100 P sc.n a₁ E ⊞₂ w.con_100 P sc.n a₂ h_arg_9144 := by
      simp only [FlatUltrafilterModel.con_100, dif_pos h7]
      rw [← (w.core P).map_pair_add, ← (w.core P).map_pair_add]
      congr 1
      have := com_125.Cone.filtration_sum_of_shift_le (w.sys P h7) J.concatenate_intervals J'.concatenate_intervals 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_loc_108
      simpa using this
    have hp : thi_100 (fun ω => E'' ω - (E ω + h_arg_9144 ω) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have : thi_100 (fun ω => E'' ω - (E ω + h_arg_9144 ω) ≠ 0) ≤
          thi_100 (fun ω => E'' ω ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y'))) ω) +
            thi_100 (fun ω => E ω + h_arg_9144 ω ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y'))) ω) :=
        ResidueSums.measure_le_add_of_cover (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_loc_129.2]
    have h_le_4430 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have h_le_110 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_loc_19448
      have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_bound_eq, mul_le_mul_of_nonneg_left h_le_110 form_nonneg_of_mem]
    have h_le_1153 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + h_arg_9144 ω)) ≤
        Real.binEntropy (thi_100 fun ω => E'' ω - (E ω + h_arg_9144 ω) ≠ 0) +
          (thi_100 fun ω => E'' ω - (E ω + h_arg_9144 ω) ≠ 0) * Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      entropy_le_bin_entropy_add_mul_log (ResidueSums.loc_map_two h_loc_129.1.1 h_ne_zero_275.1 (fun a b => a - b)) 0
    have hp0 := ResidueSums.frame_weight_nonneg (fun ω => E'' ω - (E ω + h_arg_9144 ω) ≠ 0)
    have h_loc_10850 : Real.binEntropy (thi_100 fun ω => E'' ω - (E ω + h_arg_9144 ω) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_le_4430 h_le_1153 (by linarith)
    have orbit_height : dist (w.con_100 P sc.n a₁ E'') (w.con_100 P sc.n a₁ (fun ω => E ω + h_arg_9144 ω)) ≤
        4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [FlatUltrafilterModel.con_100, dif_pos h7]
      rw [(w.core P).coordinate_map_isometry.dist_eq]
      refine le_trans (com_125.Cone.filtration_increment_dist_le (w.sys P h7) J.concatenate_intervals (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_loc_129.1 h_ne_zero_275) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    calc dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y'))) ⊞₂ w.A.map_105 P (J'.Y Y'))
          (w.A.map_105 P (J.Y X) ⊞₂ w.A.map_105 P (J'.Y Y'))
        ≤ dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (exists_uniform_adjoint_residual_bound Y'))) ⊞₂ w.A.map_105 P (J'.Y Y'))
            (w.con_100 P sc.n a₁ E'' ⊞₂ w.con_100 P sc.n a₂ h_arg_9144) +
          dist (w.con_100 P sc.n a₁ E'' ⊞₂ w.con_100 P sc.n a₂ h_arg_9144)
            (w.con_100 P sc.n a₁ (fun ω => E ω + h_arg_9144 ω) ⊞₂ w.con_100 P sc.n a₂ h_arg_9144) +
          dist (w.con_100 P sc.n a₁ (fun ω => E ω + h_arg_9144 ω) ⊞₂ w.con_100 P sc.n a₂ h_arg_9144)
            (w.A.map_105 P (J.Y X) ⊞₂ w.A.map_105 P (J'.Y Y')) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + sc.e) + (4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + sc.e) := by
          refine add_le_add (add_le_add (le_trans (dist_translate_scaled_sum _ _ _ _) (add_le_add d₁ d₃))
            (le_trans (dist_translate_scaled_sum _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add orbit_height le_rfl
          · rw [hcone]
            refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
            rw [dist_comm (w.con_100 P sc.n a₁ E), dist_comm (w.con_100 P sc.n a₂ h_arg_9144)]
            exact add_le_add d₂ d₃
      _ = 4 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_thirtieth_power sc.cubic_splitting_bound
  have h_lt_922 : sc.e ≤ 1 := by linarith
  have h_loc_10555 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [h_lt_922, hG, he]
  have key := w.ultrascale_weighted_fiber_estimate sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) h_loc_22551
  linarith

theorem approximation_exponent_le_div {T e τ : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he1 : e ≤ 1 / T) (h_le_4907 : 0 ≤ τ)
    (hτ : τ ≤ (e / T) ^ 4) : 24 * e + 4 * exists_uniform_approximation_exponent (2 * ((T ^ 4)⁻¹ / 2) + 2 * τ) T ≤ 100 / T := by
  have adj_101 : 0 < T := by linarith
  have hu0 : 0 < T⁻¹ := inv_pos.2 adj_101
  have h_loc_1774 : T⁻¹ * T = 1 := inv_mul_cancel₀ adj_101.ne'
  have hu1 : T⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  have he : e ≤ T⁻¹ := by rw [inv_eq_one_div]; exact he1
  have h4 : (T ^ 4)⁻¹ = T⁻¹ ^ 4 := by rw [inv_pow]
  have h_loc_6344 : e / T = e * T⁻¹ := div_eq_mul_inv e T
  rw [h_loc_6344] at hτ
  rw [h4, div_eq_mul_inv 100 T]
  have hτ' : τ ≤ T⁻¹ ^ 8 :=
    calc τ ≤ (e * T⁻¹) ^ 4 := hτ
      _ ≤ (T⁻¹ * T⁻¹) ^ 4 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he hu0.le) 4
      _ = T⁻¹ ^ 8 := by ring
  have h_lt_332 : T⁻¹ ^ 4 ≤ 1 / 100 := by
    have : T⁻¹ ^ 4 ≤ T⁻¹ := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have hu2 : 2 * T⁻¹ ^ 2 ≤ 1 := by
    have : T⁻¹ ^ 2 ≤ T⁻¹ := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have h_mem_1597 : T⁻¹ ^ 8 = T⁻¹ ^ 4 * T⁻¹ ^ 4 := by ring
  have h_le_4969 : 0 ≤ T⁻¹ ^ 4 := by positivity
  have hx0 : 0 ≤ 2 * (T⁻¹ ^ 4 / 2) + 2 * τ := by positivity
  have hx1 : 2 * (T⁻¹ ^ 4 / 2) + 2 * τ ≤ 2 * T⁻¹ ^ 4 := by nlinarith only [hτ', h_mem_1597, h_lt_332, h_le_4969]
  have hx12 : 2 * (T⁻¹ ^ 4 / 2) + 2 * τ ≤ 1 / 2 := by nlinarith only [hx1, h_lt_332]
  have h_loc_6446 : (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ≤ √(2 * (T⁻¹ ^ 4 / 2) + 2 * τ) := by
    refine (Real.le_sqrt (by positivity) hx0).2 ?_
    have h_le_1777 : (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2 ≤ 1 := by
      calc (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2 ≤ 2 * T⁻¹ ^ 4 * T ^ 2 :=
            mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ = 2 * T⁻¹ ^ 2 * (T⁻¹ * T) ^ 2 := by ring
        _ ≤ 1 := by rw [h_loc_1774, one_pow, mul_one]; exact hu2
    calc ((2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T) ^ 2
        = (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * ((2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2) := by ring
      _ ≤ (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * 1 := mul_le_mul_of_nonneg_left h_le_1777 hx0
      _ = 2 * (T⁻¹ ^ 4 / 2) + 2 * τ := mul_one _
  have hf := approximation_exponent_le hx0 hu0.le hx12 hx1 h_loc_6446
  linarith

theorem residue_bound_of_modulus_growth (h_le_4758 : ∀ m μ, a m μ ≤ g m μ) (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q')
    (hT : modular_divisibility_data_condition_1 sc) (h_loc_12365 : w.InvariantPairApproximation sc Q' a) (PrimeToLevelData : w.InvariantPairApproximation sc Q g) {W : characteristic_locus → ZMod Q'}
    {B : characteristic_locus → ZMod Q} {X : characteristic_locus → ZMod q} (h_arg_4175 : siegel_uniformization_1 fun o => (W o, (B o, X o))) :
    dist (h_loc_12365.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) ⊞₂ PrimeToLevelData.Y B)
      (h_loc_12365.Y (fun o => W o + ((X o).val : ZMod Q')) ⊞₂ PrimeToLevelData.Y B) ≤ 100 / sc.T := by
  have pol_110 : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have hp : siegel_uniformization_1 (exi_114 W (exi_114 B X)) := h_arg_4175
  obtain ⟨hW, hBX, h_integrable_60⟩ := uniform_pair_iff.1 hp
  have hs := Indep.finite_polynomial_system_estimate hW h_integrable_60 fun r : ZMod Q × ZMod q => Equiv.addRight ((r.2.val : ZMod Q'))
  have hA : siegel_uniformization_1 fun o => W o + ((X o).val : ZMod Q') := hs.1
  have h_le_8091 : Indep (fun o => W o + ((X o).val : ZMod Q')) B :=
    ResidueSums.indep_of_observable_relation (Y := B) hs.2 (fun ω ω' h => congrArg Prod.fst h)
  have hAB : siegel_uniformization_1 (exi_114 (fun o => W o + ((X o).val : ZMod Q')) B) :=
    uniform_pair_iff.2 ⟨hA, (uniform_pair_iff.1 hBX).1, h_le_8091⟩
  have integral_base_eq : 0 < sc.T ^ 4 := by positivity
  have h_loc_6163 : (sc.T ^ 4)⁻¹ / 2 ≤ 1 / 8 := by
    have h_le_1254 : 4 ≤ sc.T ^ 4 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num) : sc.T ≤ sc.T ^ 4)
    have : (sc.T ^ 4)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h_le_1254
    linarith
  have hq : (Q : ℝ) ≤ (sc.T ^ 4)⁻¹ / 2 * Q' := by
    have h_ne_zero_368 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have matrix_submodule_eq : sc.T ≤ sc.T ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have hlo_156 : (sc.T ^ 4)⁻¹ / 2 * ((Q : ℝ) * sc.T ^ 10) = Q * sc.T ^ 6 / 2 := by
      field_simp
    calc (Q : ℝ) ≤ Q * sc.T ^ 6 / 2 := by nlinarith only [h_ne_zero_368, matrix_submodule_eq, pol_110]
      _ = (sc.T ^ 4)⁻¹ / 2 * ((Q : ℝ) * sc.T ^ 10) := hlo_156.symm
      _ ≤ (sc.T ^ 4)⁻¹ / 2 * Q' := mul_le_mul_of_nonneg_left hQ' (by positivity)
  have key := invariant_pair_trace_estimate_1 h_loc_12365 PrimeToLevelData h_le_4758 hAB h_loc_6163 hq
  have h_loc_20222 : valuation_of_directional_difference (fun o => W o + ((X o).val : ZMod Q')) (exists_uniform_adjoint_residual_bound B) =
      fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') := by
    funext o
    simp only [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, Int.cast_natCast]
  rw [h_loc_20222] at key
  exact key.trans (approximation_exponent_le_div pol_110 sc.ramification_index_pos.le sc.linear_count_le_log_cube sc.tau_pos.le sc.tau_eq_1)

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteResidueMeasure_2
