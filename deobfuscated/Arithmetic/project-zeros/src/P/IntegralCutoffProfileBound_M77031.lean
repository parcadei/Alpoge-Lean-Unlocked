module

public import P.TargetDecayBound_M85071
public import P.IntervalIntegrableOfBounded_M80473
public import P.LogAbsSubNegLe_M70207
public import P.IntervalLogIntegralConstMul_M30337
public import P.IntervalIntegrableOfMeasurableBounded_M42210

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem integral_cutoff_profile_bound {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ β : ℝ} {R : ℕ} (τ : G)
    (hu0 : 1 ≤ u0) (h_ne_zero_829 : 0 < Δ) (h_loc_7337 : Δ ≤ 1 / 4) (hβ : 0 < β) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (hM1 : 1 ≤ integral_cutoff u0 T)
    (h : ℕ → ℝ → ℝ) (c norm_kronecker_eq_mul : ℕ → ℝ) (hc0 : ∀ r : ℕ, 0 ≤ c r)
    (h_monic_45 : ∀ r : ℕ, Measurable (h r)) (log_height_linear_family : ∀ r u, 0 ≤ h r u ∧ h r u ≤ norm_kronecker_eq_mul r)
    (h_loc_3445 : ∀ (r : ℕ) (u : ℝ), u ∉ Set.Ico ((r : ℝ) * Δ) ((r : ℝ) * Δ + Δ) → h r u = 0)
    (h_loc_13423 : ∀ r : ℕ, eVariationOn (h r) Set.univ ≤ ENNReal.ofReal (4 * norm_kronecker_eq_mul r))
    (h_arg_3902 : ∀ r : ℕ, norm_kronecker_eq_mul r * Δ / 8 ≤ ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r u)
    (h_arg_106 : ∀ r : ℕ, ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ,
      |h r u - (∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v) / Δ| ≤
        64 * β / Δ * ∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v)
    (hc : ∀ r : ℕ, r < R → c r * (∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r u) =
      ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) :
    Measurable (fun u => ∑ r ∈ Finset.range R, c r * h r u) ∧ BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) ∧
      (∀ u, u ∉ Set.Icc 0 T → ∑ r ∈ Finset.range R, c r * h r u = 0) ∧
      (∀ u, 0 ≤ ∑ r ∈ Finset.range R, c r * h r u ∧ ∑ r ∈ Finset.range R, c r * h r u ≤ 16) ∧
      ∫ u in (0 : ℝ)..T, (∑ r ∈ Finset.range R, c r * h r u) ^ 2 ≤ 512 * u0 ∧
      (∀ t, ‖truncated_transform_integrand T (fun u => ∑ r ∈ Finset.range R, c r * h r u - weighted_group_profile_1 γ ψ u0 T Δ R τ u) t‖ ≤ 128 * (1 / Δ) * integral_cutoff u0 T * β) ∧
      (∀ t, t ≠ 0 → ‖truncated_transform_integrand T (fun u => ∑ r ∈ Finset.range R, c r * h r u - weighted_group_profile_1 γ ψ u0 T Δ R τ u) t‖ ≤ 208 * (1 / Δ) * integral_cutoff u0 T / |t|) := by
  have h_le_4522 : Δ ≤ 1 := by linarith
  have h_lt_837 : 0 < u0 := by linarith
  have adj_101 : 0 ≤ T := le_trans (by positivity) hRT
  obtain ⟨htm, denominator_mul_height_le_prod, hto, h_le_2318⟩ := target_decay_bound hψ (γ := γ) h_lt_837 adj_101 τ
  have h_loc_18524 : ∀ r : ℕ, (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := fun r => by nlinarith
  have h_loc_8369 : ∀ r : ℕ, ((r : ℝ) + 1) * Δ = (r : ℝ) * Δ + Δ := fun r => by ring
  have h_le_6800 : ∀ u, |target γ ψ u0 T τ u| ≤ 2 := fun u => by
    rw [abs_of_nonneg (denominator_mul_height_le_prod u).1]
    have h1 := (denominator_mul_height_le_prod u).2
    have h2 : u0 / (u0 + max u 0) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [le_max_right u 0]
    linarith
  have h_mem_796 : ∀ a b, IntervalIntegrable (target γ ψ u0 T τ) volume a b :=
    interval_integrable_of_measurable_bounded_1 htm h_le_6800
  have h_le_3450 : ∀ r : ℕ, 0 ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u :=
    fun r => intervalIntegral.integral_nonneg (h_loc_18524 r) (fun u _ => (denominator_mul_height_le_prod u).1)
  have h_le_5096 : ∀ r : ℕ, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) ≤
      2 * (u0 / (u0 + r * Δ)) * Δ := by
    intro r
    calc _ ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, 2 * (u0 / (u0 + r * Δ)) := by
          refine intervalIntegral.integral_mono_on (h_loc_18524 r) (h_mem_796 _ _) intervalIntegrable_const ?_
          intro u hu
          refine (denominator_mul_height_le_prod u).2.trans ?_
          have h0 : (0 : ℝ) ≤ r * Δ := by positivity
          have h1 : (r : ℝ) * Δ ≤ max u 0 := le_trans hu.1 (le_max_left _ _)
          have h2 : u0 / (u0 + max u 0) ≤ u0 / (u0 + r * Δ) :=
            div_le_div_of_nonneg_left h_lt_837.le (by positivity) (by linarith)
          linarith
      _ = 2 * (u0 / (u0 + r * Δ)) * Δ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have h_lt_1303 : ∀ r : ℕ, u0 / (u0 + r * Δ) ≤ 1 := fun r => by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ r * Δ := by positivity
    linarith
  have h_lt_888 : ∀ r : ℕ, 0 ≤ u0 / (u0 + r * Δ) := fun r => by positivity
  have h_loc_7833 : ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) ≤
      2 * integral_cutoff u0 T := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := target γ ψ u0 T τ)
      (μ := volume) (a := fun k : ℕ => (k : ℝ) * Δ) (n := R) (fun k _ => h_mem_796 _ _)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] at hsum
    rw [hsum]
    refine le_trans ?_ h_le_2318
    exact intervalIntegral.integral_mono_interval le_rfl (by positivity) hRT
      (Filter.Eventually.of_forall fun u => (denominator_mul_height_le_prod u).1) (h_mem_796 _ _)
  have nonvanishing_on_closed_ball_of_frequently : ∀ r : ℕ, r < R → c r * norm_kronecker_eq_mul r ≤ 16 * (u0 / (u0 + r * Δ)) := by
    intro r hr
    have h1 := mul_le_mul_of_nonneg_left (h_arg_3902 r) (hc0 r)
    rw [hc r hr] at h1
    have h2 := h_le_5096 r
    have h3 : c r * norm_kronecker_eq_mul r * Δ ≤ 16 * (u0 / (u0 + r * Δ)) * Δ := by nlinarith
    exact le_of_mul_le_mul_right h3 h_ne_zero_829
  have h_loc_19099 : ∀ r : ℕ, r < R → c r * norm_kronecker_eq_mul r * Δ ≤
      8 * ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := by
    intro r hr
    have h1 := mul_le_mul_of_nonneg_left (h_arg_3902 r) (hc0 r)
    rw [hc r hr] at h1
    nlinarith
  have hch : ∀ r : ℕ, r < R → ∀ u, 0 ≤ c r * h r u ∧ c r * h r u ≤ 16 * (u0 / (u0 + r * Δ)) :=
    fun r hr u => ⟨mul_nonneg (hc0 r) (log_height_linear_family r u).1,
      (mul_le_mul_of_nonneg_left (log_height_linear_family r u).2 (hc0 r)).trans (nonvanishing_on_closed_ball_of_frequently r hr)⟩
  have h_le_8312 : ∀ u, 0 ≤ ∑ r ∈ Finset.range R, c r * h r u := fun u =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hc0 r) (log_height_linear_family r u).1
  have h_lt_231 : ∀ u, 0 ≤ u → u < (R : ℝ) * Δ →
      ∃ r, r < R ∧ (r : ℝ) * Δ ≤ u ∧ u < (r : ℝ) * Δ + Δ := by
    intro u hu0 h_mem_55
    refine ⟨⌊u / Δ⌋₊, ?_, ?_, ?_⟩
    · exact (Nat.floor_lt (by positivity)).2 ((div_lt_iff₀ h_ne_zero_829).2 h_mem_55)
    · exact (le_div_iff₀ h_ne_zero_829).1 (Nat.floor_le (by positivity))
    · have := Nat.lt_floor_add_one (u / Δ)
      rw [div_lt_iff₀ h_ne_zero_829] at this
      linarith
  have h_le_6508 : ∀ u, ∑ r ∈ Finset.range R, c r * h r u ≤ 16 := by
    intro u
    by_cases hu : 0 ≤ u ∧ u < (R : ℝ) * Δ
    · obtain ⟨r, hr, h1, h2⟩ := h_lt_231 u hu.1 hu.2
      rw [sum_supported_intervals_eq_term h_ne_zero_829 hr h c h_loc_3445 h1 h2]
      linarith [(hch r hr u).2, h_lt_1303 r]
    · rw [sum_supported_intervals_eq_zero h_ne_zero_829 h c h_loc_3445 (by by_contra hh; push_neg at hh; exact hu ⟨hh.1, hh.2⟩)]
      norm_num
  have h_loc_18366 : ∀ u, (R : ℝ) * Δ ≤ u → ∑ r ∈ Finset.range R, c r * h r u = 0 := fun u hu =>
    sum_supported_intervals_eq_zero h_ne_zero_829 h c h_loc_3445 (Or.inr hu)
  have h_monic_9 : Measurable (fun u => ∑ r ∈ Finset.range R, c r * h r u) :=
    Finset.measurable_sum _ fun r _ => measurable_const.mul (h_monic_45 r)
  have h_le_7016 : ∀ u, |∑ r ∈ Finset.range R, c r * h r u| ≤ 16 := fun u => by
    rw [abs_of_nonneg (h_le_8312 u)]
    exact h_le_6508 u
  have h_le_2287 : ∀ u, |weighted_group_profile_1 γ ψ u0 T Δ R τ u| ≤ 2 := by
    intro u
    by_cases hu : 0 ≤ u ∧ u < (R : ℝ) * Δ
    · obtain ⟨r, hr, h1, h2⟩ := h_lt_231 u hu.1 hu.2
      rw [profile_eq_cell_integral h_ne_zero_829 hr τ h1 (by rw [h_loc_8369]; exact h2)]
      rw [abs_of_nonneg (div_nonneg (h_le_3450 r) h_ne_zero_829.le), div_le_iff₀ h_ne_zero_829]
      nlinarith [h_le_5096 r, h_lt_1303 r]
    · rw [profile_zero_outside h_ne_zero_829 τ (by by_contra hh; push_neg at hh; exact hu ⟨hh.1, hh.2⟩)]
      norm_num
  have h_loc_22687 : Measurable (weighted_group_profile_1 γ ψ u0 T Δ R τ) := by
    unfold weighted_group_profile_1
    refine Finset.measurable_sum _ fun r _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_Ici.inter measurableSet_Iio)
  have h_loc_15202 : eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) ≤
      ENNReal.ofReal (64 * (1 / Δ) * integral_cutoff u0 T) := by
    refine (variation_sum_le _ _ _).trans ?_
    calc ∑ r ∈ Finset.range R, eVariationOn (fun u => c r * h r u) (Set.Icc 0 T)
        ≤ ∑ r ∈ Finset.range R, ENNReal.ofReal (32 / Δ *
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          refine Finset.sum_le_sum fun r hrR => ?_
          refine (variation_const_mul_le _ _ _).trans ?_
          refine le_trans (b := ENNReal.ofReal |c r| * ENNReal.ofReal (4 * norm_kronecker_eq_mul r)) (by
            gcongr
            exact (eVariationOn.mono _ (Set.subset_univ _)).trans (h_loc_13423 r)) ?_
          rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (hc0 r)]
          apply ENNReal.ofReal_le_ofReal
          rw [div_mul_eq_mul_div, le_div_iff₀ h_ne_zero_829]
          nlinarith [h_loc_19099 r (Finset.mem_range.1 hrR)]
      _ = ENNReal.ofReal (32 / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by positivity) (h_le_3450 r)),
            Finset.mul_sum]
      _ ≤ ENNReal.ofReal (64 * (1 / Δ) * integral_cutoff u0 T) := by
          apply ENNReal.ofReal_le_ofReal
          have : 32 / Δ * (2 * integral_cutoff u0 T) ≤ 64 * (1 / Δ) * integral_cutoff u0 T :=
            le_of_eq (by ring)
          exact le_trans (mul_le_mul_of_nonneg_left h_loc_7833 (by positivity)) this
  have h_loc_24510 : eVariationOn (weighted_group_profile_1 γ ψ u0 T Δ R τ) (Set.Icc 0 T) ≤
      ENNReal.ofReal (4 * (1 / Δ) * integral_cutoff u0 T) := by
    unfold weighted_group_profile_1
    refine (variation_sum_le _ _ _).trans ?_
    calc _ ≤ ∑ r ∈ Finset.range R, ENNReal.ofReal (2 *
            ((∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) / Δ)) :=
          Finset.sum_le_sum fun r _ => variation_interval_indicator_le (div_nonneg (h_le_3450 r) h_ne_zero_829.le) (h_loc_18524 r)
      _ = ENNReal.ofReal (2 / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by norm_num)
            (div_nonneg (h_le_3450 r) h_ne_zero_829.le)), Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
      _ ≤ ENNReal.ofReal (4 * (1 / Δ) * integral_cutoff u0 T) := by
          apply ENNReal.ofReal_le_ofReal
          have : 2 / Δ * (2 * integral_cutoff u0 T) = 4 * (1 / Δ) * integral_cutoff u0 T := by ring
          rw [← this]
          exact mul_le_mul_of_nonneg_left h_loc_7833 (by positivity)
  have h_loc_15179 : BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_loc_15202
  refine ⟨h_monic_9, h_loc_15179, ?_, fun u => ⟨h_le_8312 u, h_le_6508 u⟩, ?_, ?_, ?_⟩
  · intro u hu
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · exact sum_supported_intervals_eq_zero h_ne_zero_829 h c h_loc_3445 (Or.inl hu)
    · exact h_loc_18366 u (by linarith)
  ·
    have hsq : ∀ a b, IntervalIntegrable (fun u => (∑ r ∈ Finset.range R, c r * h r u) ^ 2) volume a b :=
      interval_integrable_of_measurable_bounded_1 (h_monic_9.pow_const 2) (K := 256) fun u => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [h_le_8312 u, h_le_6508 u]
    rw [interval_integral_eq_sum h_ne_zero_829 hRT hsq (fun u hu _ => by rw [h_loc_18366 u hu]; norm_num)]
    calc ∑ r ∈ Finset.range R, ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ,
          (∑ r ∈ Finset.range R, c r * h r u) ^ 2
        ≤ ∑ r ∈ Finset.range R, 256 * (Δ * (u0 / (u0 + r * Δ)) ^ 2) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [interval_integral_congr_open (h_loc_18524 r) (g' := fun u => (c r * h r u) ^ 2) (fun u hu => by
            simp only
            rw [sum_supported_intervals_eq_term h_ne_zero_829 (Finset.mem_range.1 hr) h c h_loc_3445 hu.1.le (by rw [← h_loc_8369]; exact hu.2)])]
          calc _ ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (16 * (u0 / (u0 + r * Δ))) ^ 2 := by
                refine intervalIntegral.integral_mono_on (h_loc_18524 r) ?_ intervalIntegrable_const ?_
                · exact interval_integrable_of_measurable_bounded_1 ((measurable_const.mul (h_monic_45 r)).pow_const 2)
                    (K := (16 * (u0 / (u0 + r * Δ))) ^ 2) (fun u => by
                      rw [abs_of_nonneg (sq_nonneg _)]
                      exact pow_le_pow_left₀ (hch r (Finset.mem_range.1 hr) u).1
                        (hch r (Finset.mem_range.1 hr) u).2 2) _ _
                · intro u _
                  exact pow_le_pow_left₀ (hch r (Finset.mem_range.1 hr) u).1
                    (hch r (Finset.mem_range.1 hr) u).2 2
            _ = 256 * (Δ * (u0 / (u0 + r * Δ)) ^ 2) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                ring
      _ = 256 * ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 256 * (Δ + u0) := by
          gcongr
          exact sum_inverse_square_mesh_le h_lt_837 h_ne_zero_829 R
      _ ≤ 512 * u0 := by linarith
  ·
    intro t
    have h_integrable_12 : ∀ a b, IntervalIntegrable (fun u => ∑ r ∈ Finset.range R, c r * h r u - weighted_group_profile_1 γ ψ u0 T Δ R τ u) volume a b :=
      interval_integrable_of_measurable_bounded_1 (h_monic_9.sub h_loc_22687) (K := 18) fun u => by
        have := abs_sub (∑ r ∈ Finset.range R, c r * h r u) (weighted_group_profile_1 γ ψ u0 T Δ R τ u)
        linarith [h_le_7016 u, h_le_2287 u]
    refine (norm_truncated_integrand_le_integral adj_101 (h_integrable_12 0 T) t).trans ?_
    have h_integrable_2 : ∀ a b, IntervalIntegrable (fun u => |∑ r ∈ Finset.range R, c r * h r u -
        weighted_group_profile_1 γ ψ u0 T Δ R τ u|) volume a b := fun a b => (h_integrable_12 a b).abs
    rw [interval_integral_eq_sum h_ne_zero_829 hRT h_integrable_2 (fun u hu _ => by
      rw [h_loc_18366 u hu, profile_zero_outside h_ne_zero_829 τ (Or.inr hu)]
      norm_num)]
    calc ∑ r ∈ Finset.range R, ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ,
          |∑ r ∈ Finset.range R, c r * h r u - weighted_group_profile_1 γ ψ u0 T Δ R τ u|
        ≤ ∑ r ∈ Finset.range R, 64 * β / Δ *
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' := Finset.mem_range.1 hr
          rw [interval_integral_congr_open (h_loc_18524 r) (g' := fun u => c r *
              |h r u - (∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v) / Δ|) (fun u hu => by
            simp only
            rw [sum_supported_intervals_eq_term h_ne_zero_829 hr' h c h_loc_3445 hu.1.le (by rw [← h_loc_8369]; exact hu.2),
              profile_eq_cell_integral h_ne_zero_829 hr' τ hu.1.le hu.2, ← hc r hr', ← abs_of_nonneg (hc0 r), ← abs_mul,
              abs_of_nonneg (hc0 r)]
            congr 1
            ring)]
          rw [intervalIntegral.integral_const_mul, ← hc r hr', h_loc_8369]
          have := mul_le_mul_of_nonneg_left (h_arg_106 r) (hc0 r)
          linarith
      _ = 64 * β / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := (Finset.mul_sum _ _ _).symm
      _ ≤ 64 * β / Δ * (2 * integral_cutoff u0 T) := by gcongr
      _ = 128 * (1 / Δ) * integral_cutoff u0 T * β := by ring
  ·
    intro t ht
    have h_loc_3980 : eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - weighted_group_profile_1 γ ψ u0 T Δ R τ u) (Set.Icc 0 T) ≤ ENNReal.ofReal (68 * (1 / Δ) * integral_cutoff u0 T) := by
      refine (variation_sub_le_2 _ _ _).trans ?_
      refine (add_le_add h_loc_15202 h_loc_24510).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      linarith
    have hbv : BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - weighted_group_profile_1 γ ψ u0 T Δ R τ u) (Set.Icc 0 T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_loc_3980
    have h_le_3929 : ∀ u ∈ Set.Icc 0 T, |∑ r ∈ Finset.range R, c r * h r u - weighted_group_profile_1 γ ψ u0 T Δ R τ u| ≤ 18 :=
      fun u _ => by
        have := abs_sub (∑ r ∈ Finset.range R, c r * h r u) (weighted_group_profile_1 γ ψ u0 T Δ R τ u)
        linarith [h_le_7016 u, h_le_2287 u]
    refine (norm_truncated_integrand_le_variation adj_101 (h_monic_9.sub h_loc_22687) hbv h_le_3929 ht).trans ?_
    have h_loc_306 : (eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - weighted_group_profile_1 γ ψ u0 T Δ R τ u) (Set.Icc 0 T)).toReal ≤ 68 * (1 / Δ) * integral_cutoff u0 T :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) h_loc_3980
    have hmM : 1 ≤ (1 / Δ) * integral_cutoff u0 T := by
      have : 1 ≤ 1 / Δ := by rw [le_div_iff₀ h_ne_zero_829]; linarith
      nlinarith
    rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
    have e1 : 208 * (1 / Δ) * integral_cutoff u0 T = 208 * ((1 / Δ) * integral_cutoff u0 T) := by ring
    have e2 : 68 * (1 / Δ) * integral_cutoff u0 T = 68 * ((1 / Δ) * integral_cutoff u0 T) := by ring
    rw [e1]
    rw [e2] at h_loc_306
    show 2 * (2 * 18 + (eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - weighted_group_profile_1 γ ψ u0 T Δ R τ u) (Set.Icc 0 T)).toReal) ≤ 208 * ((1 / Δ) * integral_cutoff u0 T)
    linarith

end ExtendedRiemannHypothesis_1.IntegrableSums
