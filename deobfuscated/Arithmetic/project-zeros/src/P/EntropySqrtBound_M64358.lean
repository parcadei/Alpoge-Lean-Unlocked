module

public import P.NegMulErrorBound_M48366
import P.IndependentPairApproximation_M17583
import P.ScaledEntropyErrorLeInvPow_M44968
import P.ZeroMemPolarCone_M19271
import P.SquareCornerBounds_M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.AdelicIntegration_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

private theorem independent_entropy_bound {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a)
    {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ} (int_109 : Loc Z) (hXZ : Indep X Z)
    (hH : H Z ≤ sc.G) (infinite_place_bounds_1 : Δ → ℤ) {τ₀ : ℝ} (h_loc_6163 : τ₀ ≤ 1 / 4) (hκ : ∀ c, |(infinite_place_bounds_1 c : ℝ)| ≤ τ₀ * q) {ϱ : ℝ≥0} (h_loc_1054 : ϱ ≤ 1) (h_le_7934 : ∀ μ, a 0 μ ≤ ϱ) :
    dist (J.Y (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z)) ⊞₂ ϱ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (J.Y X ⊞₂ ϱ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤
      50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hX' : siegel_uniformization_1 (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z)) :=
    (Indep.finite_polynomial_system_estimate hX hXZ fun c => Equiv.addRight ((infinite_place_bounds_1 c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.tau_pos
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have he : 0 < sc.e := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 := le_trans sc.linear_count_le_log_cube (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith only [he1, hT]
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    linarith [sc.tau_eq_1]
  have h_le_114 : 0 ≤ exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  by_cases hε : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
  swap
  ·
    push_neg at hε
    have hn₁ := FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w J hX'
    have hn₂ := FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w J hX
    have hd : dist (J.Y (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z)) ⊞₂ ϱ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (J.Y X ⊞₂ ϱ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤
        4 * √sc.T := by
      refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
      rw [dist_self, add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change isi_100 _ + isi_100 _ ≤ _
      linarith
    have congruent_one_pow : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have h_loc_10850 : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) congruent_one_pow
    have hs : √(sc.T / 4) ≤ exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [h_loc_10850, hε, hT])
    have h_le_1065 : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h_loc_23778 : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have h_loc_22551 : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ⊞₂ w.A.map_105 P (ϱ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z))
        (w.A.map_105 P (J.Y X) ⊞₂ w.A.map_105 P (ϱ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)) ≤
          2 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.hol_101 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.hol_101 sc.e _ := J.names X hX
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω n₁ n₂)
      (by linarith [le_trans sc.linear_count_le_log_cube (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    obtain ⟨E, h_loc_22855, h_subset_72, hE, hle_121⟩ := independent_shift_estimate hX hXZ infinite_place_bounds_1 hκ ((P : ℕ) ^ sc.n)
    obtain ⟨E'', h_loc_129⟩ := exists_prime_power_coordinate_pair (m := ((P : ℕ) ^ sc.n)) hX'
    have parabolic_lie_automorphism_iff_real : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ tan_101]; push_cast
      have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
      linarith only [h_mem_1963, J.hat]
    have h_ne_zero_910 : τ₀ * q / q = τ₀ := by field_simp
    rw [h_ne_zero_910] at hle_121
    have h_loc_19829 : siegel_uniformization_1 (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) :=
      (Indep.finite_polynomial_system_estimate h_loc_22855 h_subset_72 fun c => Equiv.addRight ((infinite_place_bounds_1 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have d₁ := h₁ E'' ⟨h_loc_129.1, by linarith [h_loc_129.2]⟩
    have d₂ := h₂ E ⟨h_loc_22855, by linarith⟩
    have hcone : w.con_100 P sc.n a (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        ϱ • witt_lift_matrix_condition (w.A.res P) Z = w.con_100 P sc.n a E ⊞₂ ϱ • witt_lift_matrix_condition (w.A.res P) Z := by
      simp only [FlatUltrafilterModel.con_100, dif_pos h7]
      rw [← (w.core P).map_valuation_matrix_of_loc int_109, ← (w.core P).map_nnreal_smul, ← (w.core P).map_pair_add, ← (w.core P).map_pair_add]
      congr 1
      have := com_125.Cone.filtration_shift_eq (w.sys P h7) (fun c => ((infinite_place_bounds_1 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.concatenate_intervals
        (ϱ := ϱ) (fun μ _ => h_le_7934 μ) h_loc_22855 h_subset_72
      exact this
    have hp : thi_100 (fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := ResidueSums.frame_weight_nonneg (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠
        derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ω)
      have : thi_100 (fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
          thi_100 (fun ω => E'' ω ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ω) +
            thi_100 (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠ derivation_residue_set ((P : ℕ) ^ sc.n) (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ω) :=
        ResidueSums.measure_le_add_of_cover (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_loc_129.2]
    have h_le_4430 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have h_le_110 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_loc_19448
      have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_bound_eq, mul_le_mul_of_nonneg_left h_le_110 form_nonneg_of_mem]
    have h_le_1153 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (thi_100 fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) +
          (thi_100 fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      entropy_le_bin_entropy_add_mul_log (ResidueSums.loc_map_two h_loc_129.1.1 h_loc_19829.1 (fun a b => a - b)) 0
    have hp0 := ResidueSums.frame_weight_nonneg (fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0)
    have h_loc_10850 : Real.binEntropy (thi_100 fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_le_4430 h_le_1153 (by linarith)
    have orbit_height : dist (w.con_100 P sc.n a E'') (w.con_100 P sc.n a (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [FlatUltrafilterModel.con_100, dif_pos h7]
      rw [(w.core P).coordinate_map_isometry.dist_eq]
      refine le_trans (com_125.Cone.filtration_increment_dist_le (w.sys P h7) J.concatenate_intervals (ϱ := ϱ) (fun μ _ => h_le_7934 μ) h_loc_129.1 h_loc_19829) ?_
      have hs := Real.sqrt_le_sqrt (show H (fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T by linarith)
      have h_loc_5433 : (ϱ : ℝ) ≤ 1 := by exact_mod_cast h_loc_1054
      have hs0 := Real.sqrt_nonneg (H fun ω => E'' ω - (E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))))
      have h_loc_18401 : (0 : ℝ) ≤ ϱ := ϱ.coe_nonneg
      unfold exists_uniform_approximation_exponent
      nlinarith
    rw [w.A.map_to_residue_field_smul_2, residue_map_valuation_matrix P int_109]
    calc dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ⊞₂ ϱ • witt_lift_matrix_condition (w.A.res P) Z) (w.A.map_105 P (J.Y X) ⊞₂ ϱ • witt_lift_matrix_condition (w.A.res P) Z)
        ≤ dist (w.A.map_105 P (J.Y (valuation_of_directional_difference X (infinite_place_bounds_1 ∘ Z))) ⊞₂ ϱ • witt_lift_matrix_condition (w.A.res P) Z) (w.con_100 P sc.n a E'' ⊞₂ ϱ • witt_lift_matrix_condition (w.A.res P) Z) +
          dist (w.con_100 P sc.n a E'' ⊞₂ ϱ • witt_lift_matrix_condition (w.A.res P) Z)
            (w.con_100 P sc.n a (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ ϱ • witt_lift_matrix_condition (w.A.res P) Z) +
          dist (w.con_100 P sc.n a (fun ω => E ω + ((infinite_place_bounds_1 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ ϱ • witt_lift_matrix_condition (w.A.res P) Z)
            (w.A.map_105 P (J.Y X) ⊞₂ ϱ • witt_lift_matrix_condition (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (dist_translate_scaled_sum _ _ _ _) ?_) (le_trans (dist_translate_scaled_sum _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [dist_self]; exact add_le_add orbit_height le_rfl
          · rw [hcone]
            refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_thirtieth_power sc.cubic_splitting_bound
  have hF0 : (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z).mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local int_109)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_loc_23294 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := weighted_fiber_estimate_of_entropy w int_109 hsq he he1 (by rw [h_loc_23294]; exact hH)
  rw [h_loc_23294] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have h_loc_5433 : (ϱ : ℝ) ≤ 1 := by exact_mod_cast h_loc_1054
  have h_loc_5270 := FlatUltrafilterModel.WeightedFiberEstimate.mono w (FlatUltrafilterModel.WeightedFiberEstimate.smul w hFa ϱ) (mul_le_of_le_one_left (by positivity) h_loc_5433)
    (mul_le_of_le_one_left (by positivity) h_loc_5433) (mul_le_of_le_one_left he.le h_loc_5433)
  have h_ne_zero_470 : (ϱ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hF0, mul_zero]
  have key := w.ultrascale_weighted_fiber_estimate sc (J.approx _ hX') (J.approx X hX) h_ne_zero_470 h_loc_5270
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_loc_22551
  linarith

private theorem entropy_sqrt_bound {x T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ x) (hx : x ≤ 4 / T ^ 4) :
    exists_uniform_approximation_exponent x T ≤ 4 / (T * √T) := by
  have adj_101 : 0 < T := by linarith
  have integral_base_eq : 0 < T ^ 4 := pow_pos adj_101 4
  have combined_bound_eq : 0 < T ^ 3 := pow_pos adj_101 3
  have hx1 : x ≤ 1 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 4
    exact hx.trans (by rw [div_le_one integral_base_eq]; norm_num at h; linarith)
  have hb := bin_entropy_le_three_mul_rpow h0 hx1
  have neg_three_quarters_lt_im : x ^ ((3 : ℝ) / 4) ≤ 3 / T ^ 3 := by
    have h1 := Real.rpow_le_rpow h0 hx (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [Real.div_rpow (by norm_num) integral_base_eq.le] at h1
    have h2 : (T ^ 4 : ℝ) ^ ((3 : ℝ) / 4) = T ^ 3 := by
      rw [← Real.rpow_natCast T 4, ← Real.rpow_mul adj_101.le]
      norm_num
    have h3 : (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ 3 := by
      have h4 : ((4 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 64 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have h5 : 0 ≤ (4 : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      by_contra hc
      push_neg at hc
      have abv_100 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
      rw [h4] at abv_100
      norm_num at abv_100
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right h3 combined_bound_eq.le)
  have h_loc_6446 : x * T ≤ 4 / T ^ 3 := by
    have h_ne_zero_192 : T ≠ 0 := adj_101.ne'
    calc x * T ≤ 4 / T ^ 4 * T := mul_le_mul_of_nonneg_right hx adj_101.le
      _ = 4 / T ^ 3 := by field_simp
  have hs : (4 / (T * √T)) ^ 2 = 16 / T ^ 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt adj_101.le]
    ring
  have hsum : Real.binEntropy x + x * T ≤ (4 / (T * √T)) ^ 2 := by
    rw [hs]
    have e1 : 3 * (3 / T ^ 3) = 9 / T ^ 3 := by ring
    have e2 : 9 / T ^ 3 + 4 / T ^ 3 ≤ 16 / T ^ 3 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) combined_bound_eq.le
    nlinarith
  unfold exists_uniform_approximation_exponent
  calc √(Real.binEntropy x + x * T) ≤ √((4 / (T * √T)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 4 / (T * √T) := Real.sqrt_sq (div_nonneg (by norm_num) (mul_nonneg adj_101.le (Real.sqrt_nonneg _)))

theorem uniformization_of_modular_divisibility (hT : modular_divisibility_data_condition_1 sc) {Q : ℕ} [NeZero Q] (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc Q a) {θ : ℝ≥0} (h_arg_4851 : ∀ m μ, a m μ ≤ θ) {A : characteristic_locus → ZMod Q}
    (hA : siegel_uniformization_1 A) {Δ : Type} [Fintype Δ] {β : characteristic_locus → Δ} (hβ : Loc β) (h_loc_15456 : Indep A β)
    (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ)) (κ : Δ → ℤ) (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ Q) :
    dist (J.Y (valuation_of_directional_difference A (κ ∘ β)) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) (J.Y A ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) ≤
      neg_mul_error_bound sc 1 := by
  have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_loc_22210 : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have h_le_1936 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  obtain ⟨s, h_arg_4937⟩ : ∃ s : ℝ, s = sc.T ^ ((1 : ℝ) / 6) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [h_arg_4937]; exact Real.rpow_nonneg adj_101.le _
  have h_lt_1280 : s ^ 6 = sc.T := by
    rw [h_arg_4937, ← Real.rpow_mul_natCast adj_101.le]
    norm_num
  have h_lt_303 : 100 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have h := pow_lt_pow_left₀ hlt hs0 (by norm_num : (6 : ℕ) ≠ 0)
    rw [h_lt_1280] at h
    have : (100 : ℝ) ^ 6 = 10 ^ 12 := by norm_num
    linarith
  have h_lt_710 : 0 < s := by linarith
  have h_loc_24654 : √sc.T = s ^ 3 := by
    rw [← h_lt_1280, show s ^ 6 = (s ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hlo_101 : neg_mul_error_bound sc 1 = (s ^ 2)⁻¹ := by
    unfold neg_mul_error_bound
    rw [pow_one, Real.rpow_neg adj_101.le]
    congr 1
    rw [h_arg_4937, ← Real.rpow_mul_natCast adj_101.le]
    norm_num
  have h_le_6118 : sc.e ≤ (s ^ 9)⁻¹ := by
    have h_le_6587 : sc.T ^ (-20 : ℝ) = (s ^ 120)⁻¹ := by
      rw [Real.rpow_neg adj_101.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← h_lt_1280, ← pow_mul]
    have h := hT.2.2
    rw [h_le_6587] at h
    exact h.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num)))
  obtain ⟨τ₀, h_arg_3466⟩ : ∃ τ₀ : ℝ, τ₀ = 1 / sc.T ^ 4 := ⟨_, rfl⟩
  have integral_base_eq : 0 < sc.T ^ 4 := pow_pos adj_101 4
  have h_le_5775 : 0 ≤ τ₀ := by rw [h_arg_3466]; positivity
  have hκ' : ∀ d, |(κ d : ℝ)| ≤ τ₀ * Q := fun d => by
    have h := hκ d
    rw [h_arg_3466, one_div, ← div_eq_inv_mul, le_div_iff₀ integral_base_eq]
    linarith
  have h_loc_6163 : τ₀ ≤ 1 / 4 := by
    rw [h_arg_3466]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_loc_22210 4
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by norm_num at h; linarith)
  have hx : 2 * τ₀ + 2 * sc.τ ≤ 4 / sc.T ^ 4 := by
    have hτ := sc.tau_eq_1
    have he1 : sc.e ≤ 1 := le_trans sc.linear_count_le_log_cube (by rw [div_le_one adj_101]; linarith)
    have h1 : (sc.e / sc.T) ^ 4 ≤ 1 / sc.T ^ 4 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (pow_le_one₀ he.le he1) integral_base_eq.le
    have h2 : 2 * (1 / sc.T ^ 4) + 2 * (1 / sc.T ^ 4) = 4 / sc.T ^ 4 := by ring
    rw [h_arg_3466]
    linarith
  have hf := entropy_sqrt_bound h_loc_22210 (by linarith [sc.tau_pos]) hx
  have h_loc_16118 : 50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T ≤ 130 * (s ^ 9)⁻¹ := by
    have h : 4 / (sc.T * √sc.T) = 4 * (s ^ 9)⁻¹ := by
      rw [h_loc_24654, ← h_lt_1280, ← pow_add]
      ring
    rw [h] at hf
    linarith
  have h_le_7456 : H β ≤ sc.T := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    exact hH.trans h
  have hHG : H β ≤ sc.G := h_le_7456.trans sc.cubic_splitting_bound
  have hA' : siegel_uniformization_1 (valuation_of_directional_difference A (κ ∘ β)) := (Indep.finite_polynomial_system_estimate hA h_loc_15456 fun c => Equiv.addRight ((κ c : ℤ) : ZMod Q)).1
  have hinv : ∀ k : ℕ, (s ^ k)⁻¹ = s⁻¹ ^ k := fun k => (inv_pow s k).symm
  have hu0 : 0 < s⁻¹ := inv_pos.2 h_lt_710
  have hu : s⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h_lt_303
  rw [hlo_101]
  rcases le_or_gt θ 1 with hθ | hθ
  · have h := independent_entropy_bound J hA hβ h_loc_15456 hHG κ h_loc_6163 hκ' hθ (fun μ => h_arg_4851 0 μ)
    have h7 : 130 * s⁻¹ ^ 7 ≤ 1 := by
      have := pow_le_pow_left₀ hu0.le hu 7
      nlinarith
    have key : 130 * (s ^ 9)⁻¹ ≤ (s ^ 2)⁻¹ := by
      rw [hinv, hinv]
      have h2 := pow_pos hu0 2
      calc 130 * s⁻¹ ^ 9 = (130 * s⁻¹ ^ 7) * s⁻¹ ^ 2 := by ring
        _ ≤ 1 * s⁻¹ ^ 2 := mul_le_mul_of_nonneg_right h7 h2.le
        _ = s⁻¹ ^ 2 := one_mul _
    linarith
  · have h1 := FlatUltrafilterModel.InvariantPairApproximation.independent_pair_approximation_1 w J hA hβ h_loc_15456 hHG κ h_loc_6163 hκ'
    have hn : |isi_100 (J.Y (valuation_of_directional_difference A (κ ∘ β))) ^ 2 - isi_100 (J.Y A) ^ 2| ≤ 0 := by
      rw [show isi_100 (J.Y (valuation_of_directional_difference A (κ ∘ β))) = isi_100 (J.Y A) from ExtendedRiemannHypothesis_1.FiniteIndexData.int_108 J.toEquivariantApproximation.toInv_100 _ _ hA' hA]
      simp
    have hr := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.bounded_parameter_height_comparison w.A.toNormalizedMeasureAction hβ hA.1 h_loc_15456 (J.mean _ hA') (J.mean _ hA)
      (mem_polar_cone_of_eq_zero w.A.prod (J.mean _ hA)) (J.fix _ hA) h_le_7456 (FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w J hA')
      (FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w J hA) h1 hn hθ.le
    rw [h_loc_24654] at hr
    have h_ne_zero_84 : 0 ≤ 50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
      have := Real.sqrt_nonneg (Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T)
      unfold exists_uniform_approximation_exponent
      linarith
    have h3 : 4 * (50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) * s ^ 3 ≤ 520 * s⁻¹ ^ 6 := by
      have h := mul_le_mul_of_nonneg_right h_loc_16118 (by positivity : (0 : ℝ) ≤ 4 * s ^ 3)
      have e1 : 130 * (s ^ 9)⁻¹ * (4 * s ^ 3) = 520 * s⁻¹ ^ 6 := by
        rw [hinv]
        field_simp
        ring
      nlinarith
    have h4 : 520 * s⁻¹ ^ 6 ≤ (s⁻¹ ^ 2) ^ 2 := by
      have h2 : 520 * s⁻¹ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ hu0.le hu 2
        nlinarith
      have h5 := pow_pos hu0 4
      calc 520 * s⁻¹ ^ 6 = (520 * s⁻¹ ^ 2) * s⁻¹ ^ 4 := by ring
        _ ≤ 1 * s⁻¹ ^ 4 := mul_le_mul_of_nonneg_right h2 h5.le
        _ = (s⁻¹ ^ 2) ^ 2 := by ring
    rw [hinv]
    have hsq : dist (J.Y (valuation_of_directional_difference A (κ ∘ β)) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) (J.Y A ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) ^ 2 ≤
        (s⁻¹ ^ 2) ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (pow_pos hu0 2).le two_ne_zero).1 hsq

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.AdelicIntegration_1
