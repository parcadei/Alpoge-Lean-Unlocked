module

public import P.FiniteMeshEstimate_M75958
public import P.ProfileKernelMeasurableAndBounded_M08832
public import P.TargetDecayBound_M85071

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

set_option maxHeartbeats 800000 in
theorem bounded_character_interval_estimate {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 C1 δ γ : ℝ} {ψ : G → ℂ}
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (hη : 0 < η) (h_le_2958 : η ≤ β) (h_le_7025 : β ≤ 1 / 16) (h_le_5024 : 4 * β ≤ Δ)
    (h_loc_7337 : Δ ≤ 1 / 4) (hε : 0 < ε) (h_loc_5674 : ε < 1 / 8) (hc1 : 0 < c1) (hδ : 0 ≤ δ)
    (hu0 : 1 ≤ 2 * ε * T) (h_loc_16402 : 4 * Real.log (1 / ε + 1) ≤ T)
    (h_loc_7993 : ∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n)
    (h_loc_21117 : ∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → φ τ b n k = 0)
    (h_measurable_34 : ∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
      c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k)
    {r : ℕ} (hr : (r : ℝ) * Δ + Δ ≤ T) (τ : G)
    (h_loc_441 : ∀ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊) :
    (∀ s : ℕ, 0 ≤ weighted_group_error φ η β ε T Δ γ ψ τ r * finite_error_bound ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) ∧
      ∑ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ, weighted_group_error φ η β ε T Δ γ ψ τ r * finite_error_bound ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) ≤ 1 ∧
      ∑ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ, weighted_group_error φ η β ε T Δ γ ψ τ r * finite_error_bound ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
          ((finite_approximation_bound_1 ε T Δ r : ℝ) ^ 2 * Real.exp (-((s : ℝ) * η)) *
              (C1 * Real.log (finite_approximation_bound_1 ε T Δ r) + δ * T) +
            interval_log_integral T (scaled_family_function η φ τ (finite_approximation_bound_1 ε T Δ r) s) *
              paired_integrals_eq_diagonal T (scaled_family_function η φ τ (finite_approximation_bound_1 ε T Δ r) s) / Fintype.card G) ≤
        finite_error_bound ε T Δ c1 ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 *
          ((2 * ε * T / (2 * ε * T + r * Δ)) ^ 2 +
            ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) *
          (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) := by
  classical
  have h_ne_zero_1056 : 0 < β := lt_of_lt_of_le hη h_le_2958
  have hΔ : 0 < Δ := by linarith
  have adj_101 : 0 < T := by nlinarith
  have hr0 : (0 : ℝ) ≤ r * Δ := by positivity
  have h_mem_771 : (r : ℝ) * Δ ≤ T := by linarith
  obtain ⟨hn1, hn2, eva_108, h_le_8414, exh_100, h_lt_530, h_loc_9611, h_le_831⟩ :=
    finite_mesh_estimate (φ := φ) (c1 := c1) hη h_le_2958 h_le_7025 hε h_loc_5674 hc1 hΔ hu0 h_loc_16402 h_loc_7993 h_measurable_34 h_mem_771 τ
  have h_ne_zero_999 : ∀ k, 0 ≤ group_profile_sequence φ ε T Δ τ r k := fun k => (h_loc_7993 _ _ _ _).1
  have h_lt_119 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → group_profile_sequence φ ε T Δ τ r k = 0 :=
    fun k hk => h_loc_21117 _ _ _ _ hk
  obtain ⟨h_monic_45, h_loc_13043, h_loc_3445, h_arg_11809, h_loc_13423, h_arg_3902, h_arg_106, h_arg_12484⟩ :=
    profile_kernel_measurable_and_bounded (a := (r : ℝ) * Δ) hη h_le_2958 h_le_5024 (by linarith) hr0 h_ne_zero_999 h_lt_119
  obtain ⟨htm, denominator_mul_height_le_prod, -, -⟩ := target_decay_bound hψ (γ := γ) (u0 := 2 * ε * T) (by linarith) adj_101.le τ
  have h_le_7606 : Real.exp (Δ / 2) ≤ 73 / 64 := by
    have h1 : |Δ / 2| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
    have h2 := Real.abs_exp_sub_one_sub_id_le h1
    have h3 := le_abs_self (Real.exp (Δ / 2) - 1 - Δ / 2)
    nlinarith
  set n : ℝ := (finite_approximation_bound_1 ε T Δ r : ℝ) with hn
  set norm_kronecker_eq_mul := weighted_sequence_bound_1 η β (group_profile_sequence φ ε T Δ τ r) with h_arg_8035
  set N := finite_error_bound ε T Δ c1 with h_loc_22791
  set b := 2 * ε * T / (2 * ε * T + r * Δ) with h_arg_12842
  set I := ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, profile_kernel η β ((r : ℝ) * Δ) Δ
    (group_profile_sequence φ ε T Δ τ r) u with h_arg_6165
  set W := ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ (2 * ε * T) T τ u with h_loc_14994
  have analytic_polynomial_condition_of_special_linear : 0 < b := by positivity
  have hb1 : b ≤ 1 := by rw [h_arg_12842, div_le_one (by positivity)]; linarith
  have form_nonneg_of_mem : 0 < n := lt_of_lt_of_le (Real.exp_pos _) eva_108
  have h_loc_6540 : 1 ≤ n := le_trans (Real.one_le_exp (by positivity)) eva_108
  have lie_103 : 0 < N := by rw [h_loc_22791]; unfold finite_error_bound; positivity
  have h_lt_314 : 0 < I := lt_of_lt_of_le (by positivity) h_arg_3902
  have h_ne_zero_699 : 0 ≤ W := intervalIntegral.integral_nonneg (by nlinarith) (fun u _ => (denominator_mul_height_le_prod u).1)
  have hW : W ≤ 2 * b * Δ := by
    have hI : IntervalIntegrable (target γ ψ (2 * ε * T) T τ) MeasureTheory.volume
        ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ) := by
      refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun htm.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun u => ?_
      show ‖target γ ψ (2 * ε * T) T τ u‖ ≤ ‖(2 : ℝ)‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (denominator_mul_height_le_prod u).1]
      have h1 := (denominator_mul_height_le_prod u).2
      have h2 : 2 * ε * T / (2 * ε * T + max u 0) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [le_max_right u 0]
      norm_num; linarith
    calc W ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, 2 * b := by
          refine intervalIntegral.integral_mono_on (by nlinarith) hI intervalIntegrable_const ?_
          intro u hu
          refine (denominator_mul_height_le_prod u).2.trans ?_
          have h1 : (r : ℝ) * Δ ≤ max u 0 := le_trans hu.1 (le_max_left _ _)
          have h2 : 2 * ε * T / (2 * ε * T + max u 0) ≤ b :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
          linarith
      _ = 2 * b * Δ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcc : weighted_group_error φ η β ε T Δ γ ψ τ r = W / I := rfl
  set cc := weighted_group_error φ η β ε T Δ γ ψ τ r with h_arg_11961
  have h_loc_16871 : 0 ≤ cc := by rw [hcc]; exact div_nonneg h_ne_zero_699 h_lt_314.le
  have h_le_6004 : cc * norm_kronecker_eq_mul ≤ 16 * b := by
    have h1 : norm_kronecker_eq_mul * Δ ≤ 8 * I := by linarith [h_arg_3902]
    have h2 : cc * (norm_kronecker_eq_mul * Δ) ≤ cc * (8 * I) := mul_le_mul_of_nonneg_left h1 h_loc_16871
    have h3 : cc * (8 * I) = 8 * W := by rw [hcc]; field_simp
    have h4 : cc * norm_kronecker_eq_mul * Δ ≤ 16 * b * Δ := by linarith [h2, h3, hW]
    exact le_of_mul_le_mul_right h4 hΔ
  have h_le_8011 : cc * n * c1 ≤ 16 * b * η := by
    have h1 : cc * (c1 * n) ≤ cc * (η * norm_kronecker_eq_mul) := mul_le_mul_of_nonneg_left h_loc_9611 h_loc_16871
    have h2 : cc * (η * norm_kronecker_eq_mul) = η * (cc * norm_kronecker_eq_mul) := by ring
    have h3 : η * (cc * norm_kronecker_eq_mul) ≤ η * (16 * b) := mul_le_mul_of_nonneg_left h_le_6004 hη.le
    linarith
  have hw0 : ∀ s : ℕ, 0 ≤ cc * N * Real.exp ((s : ℝ) * η / 2) := fun s =>
    mul_nonneg (mul_nonneg h_loc_16871 lie_103.le) (Real.exp_pos _).le
  have hsS : ∀ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ, (r : ℝ) * Δ ≤ (s : ℝ) * η := by
    intro s hs
    unfold admissible_scales at hs
    exact (Finset.mem_filter.1 hs).2.1
  have h_loc_17139 : N * (Δ / η * Real.exp (((r : ℝ) * Δ + Δ) / 2)) =
      c1 * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε) * Real.exp (Δ / 2) /
        (40 * b * η) := by
    rw [show ((r : ℝ) * Δ + Δ) / 2 = (r : ℝ) * Δ / 2 + Δ / 2 by ring, Real.exp_add, h_loc_22791]
    unfold finite_error_bound
    field_simp
  have h_le_7449 : ∑ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) ≤ 1 := by
    rw [← Finset.mul_sum]
    calc cc * N * ∑ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ, Real.exp ((s : ℝ) * η / 2)
        ≤ cc * N * (Δ / η * Real.exp (((r : ℝ) * Δ + Δ) / 2)) :=
          mul_le_mul_of_nonneg_left h_arg_12484 (mul_nonneg h_loc_16871 lie_103.le)
      _ = cc * (c1 * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε)) *
            Real.exp (Δ / 2) / (40 * b * η) := by rw [mul_assoc cc N, h_loc_17139]; ring
      _ ≤ cc * (c1 * n) * Real.exp (Δ / 2) / (40 * b * η) := by
          gcongr
      _ ≤ 16 * b * η * Real.exp (Δ / 2) / (40 * b * η) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith [h_le_8011]) (Real.exp_pos _).le
      _ = 2 / 5 * Real.exp (Δ / 2) := by field_simp; ring
      _ ≤ 1 := by linarith
  refine ⟨hw0, h_le_7449, ?_⟩
  have h_loc_5194 : 0 < Real.log (2 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have h_loc_24386 : 0 ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1 := by
    have h1 : 0 ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) :=
      mul_nonneg (abs_nonneg _) (by positivity)
    have h2 : 0 ≤ δ * T := mul_nonneg hδ adj_101.le
    linarith
  set X := |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1 with h_loc_21112
  have h_le_7356 : 0 ≤ Real.log n := Real.log_nonneg h_loc_6540
  have h_loc_5629 : ∀ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ,
      n ^ 2 * Real.exp (-((s : ℝ) * η)) * (C1 * Real.log n + δ * T) +
          interval_log_integral T (scaled_family_function η φ τ (finite_approximation_bound_1 ε T Δ r) s) *
            paired_integrals_eq_diagonal T (scaled_family_function η φ τ (finite_approximation_bound_1 ε T Δ r) s) / Fintype.card G ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) * X := by
    intro s hs
    obtain ⟨hcs, h_le_4142, hci, h_loc_7900⟩ := extrapolation_support_bound hη hr0 h_ne_zero_999 h_lt_119 hs (T := T) (by linarith)
    have aev_102 : ∀ τ' u, scaled_family_function η φ τ (finite_approximation_bound_1 ε T Δ r) s τ' u =
        if τ = τ' then distance_sq_extrapolation_bound η (group_profile_sequence φ ε T Δ τ r) s u else 0 := by
      intro τ' u
      unfold scaled_family_function
      by_cases h : τ = τ'
      · subst h
        rw [if_pos rfl, if_pos rfl, h_loc_441 s hs]
        rfl
      · rw [if_neg h, if_neg h]
    have h_le_7173 : interval_log_integral T (scaled_family_function η φ τ (finite_approximation_bound_1 ε T Δ r) s) =
        ∫ u in (0 : ℝ)..T, distance_sq_extrapolation_bound η (group_profile_sequence φ ε T Δ τ r) s u * Real.exp (-u) := by
      unfold interval_log_integral
      simp_rw [aev_102]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ h
        simp [Ne.symm h]
      · intro h
        exact absurd (Finset.mem_univ τ) h
    have submodule_integrality : paired_integrals_eq_diagonal T (scaled_family_function η φ τ (finite_approximation_bound_1 ε T Δ r) s) =
        ∫ u in (0 : ℝ)..T, distance_sq_extrapolation_bound η (group_profile_sequence φ ε T Δ τ r) s u := by
      unfold paired_integrals_eq_diagonal
      simp_rw [aev_102]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ h
        simp [Ne.symm h]
      · intro h
        exact absurd (Finset.mem_univ τ) h
    rw [h_le_7173, submodule_integrality]
    have h_loc_6609 : 0 ≤ ∫ u in (0 : ℝ)..T, distance_sq_extrapolation_bound η (group_profile_sequence φ ε T Δ τ r) s u :=
      intervalIntegral.integral_nonneg adj_101.le (fun u _ => h_le_4142 u)
    have h_le_2320 : 0 ≤ ∫ u in (0 : ℝ)..T, distance_sq_extrapolation_bound η (group_profile_sequence φ ε T Δ τ r) s u * Real.exp (-u) :=
      intervalIntegral.integral_nonneg adj_101.le (fun u _ => mul_nonneg (h_le_4142 u) (Real.exp_pos _).le)
    have hlo_200 : 0 ≤ η * norm_kronecker_eq_mul := by positivity
    have uniform_points_of_dehomogenization : 0 < Real.exp (-((s : ℝ) * η)) := Real.exp_pos _
    have hdiag : (∫ u in (0 : ℝ)..T, distance_sq_extrapolation_bound η (group_profile_sequence φ ε T Δ τ r) s u * Real.exp (-u)) *
        (∫ u in (0 : ℝ)..T, distance_sq_extrapolation_bound η (group_profile_sequence φ ε T Δ τ r) s u) ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) := by
      calc _ ≤ (Real.exp (-((s : ℝ) * η)) * (η * norm_kronecker_eq_mul)) * (η * norm_kronecker_eq_mul) :=
            mul_le_mul h_loc_7900 hci h_loc_6609 (by positivity)
        _ = Real.exp (-((s : ℝ) * η)) * (η * norm_kronecker_eq_mul) ^ 2 := by ring
        _ ≤ Real.exp (-((s : ℝ) * η)) * n ^ 2 := by
            gcongr
        _ = _ := by ring
    have h_le_5071 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    have h_le_5130 : (∫ u in (0 : ℝ)..T, distance_sq_extrapolation_bound η (group_profile_sequence φ ε T Δ τ r) s u * Real.exp (-u)) *
        (∫ u in (0 : ℝ)..T, distance_sq_extrapolation_bound η (group_profile_sequence φ ε T Δ τ r) s u) / Fintype.card G ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) :=
      (div_le_self (mul_nonneg h_le_2320 h_loc_6609) h_le_5071).trans hdiag
    have hlo_101 : C1 * Real.log n ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C1) h_le_7356).trans
        (mul_le_mul_of_nonneg_left exh_100 (abs_nonneg _))
    have hne2 : 0 ≤ n ^ 2 * Real.exp (-((s : ℝ) * η)) := by positivity
    have := mul_le_mul_of_nonneg_left (show C1 * Real.log n + δ * T ≤
      |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T by linarith) hne2
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : n ^ 2 * Real.exp (-((s : ℝ) * η)) * X = n ^ 2 * Real.exp (-((s : ℝ) * η)) *
        (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T) +
          n ^ 2 * Real.exp (-((s : ℝ) * η)) := by rw [h_loc_21112]; ring
    linarith [this, h_le_5130, parabolic_lie_automorphism_exp_of_nilpotent_ad]
  have h_mem_621 : ((admissible_scales η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp ((r : ℝ) * Δ / 2) ≤
      ∑ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ, Real.exp ((s : ℝ) * η / 2) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun s hs =>
      Real.exp_le_exp.2 (by linarith [hsS s hs])
  have hcard : ((admissible_scales η β ((r : ℝ) * Δ) Δ).card : ℝ) ≤ Δ / η * Real.exp (Δ / 2) := by
    have h1 := h_mem_621.trans h_arg_12484
    rw [show ((r : ℝ) * Δ + Δ) / 2 = (r : ℝ) * Δ / 2 + Δ / 2 by ring, Real.exp_add] at h1
    have h2 : 0 < Real.exp ((r : ℝ) * Δ / 2) := Real.exp_pos _
    have h3 : ((admissible_scales η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp ((r : ℝ) * Δ / 2) ≤
        (Δ / η * Real.exp (Δ / 2)) * Real.exp ((r : ℝ) * Δ / 2) := by linarith
    exact le_of_mul_le_mul_right h3 h2
  have h_mem_2116 : ∑ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ, Real.exp (-((s : ℝ) * η / 2)) ≤
      Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) := by
    calc _ ≤ (admissible_scales η β ((r : ℝ) * Δ) Δ).card • Real.exp (-((r : ℝ) * Δ / 2)) :=
          Finset.sum_le_card_nsmul _ _ _ fun s hs => Real.exp_le_exp.2 (by linarith [hsS s hs])
      _ = ((admissible_scales η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp (-((r : ℝ) * Δ / 2)) :=
          nsmul_eq_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  have double_block_equiv_1 : b * n * Real.exp (-((r : ℝ) * Δ / 2)) ≤
      Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2)) := by
    have h1 : b * n * Real.exp (-((r : ℝ) * Δ / 2)) ≤
        b * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε + 1) *
          Real.exp (-((r : ℝ) * Δ / 2)) := by gcongr
    have h2 : Real.exp ((r : ℝ) * Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : b * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε + 1) *
        Real.exp (-((r : ℝ) * Δ / 2)) = Real.exp (ε * T) * b ^ 2 / ε *
          (Real.exp ((r : ℝ) * Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) +
            b * Real.exp (-((r : ℝ) * Δ / 2)) := by ring
    rw [h3, h2, mul_one] at h1
    have h4 : b * Real.exp (-((r : ℝ) * Δ / 2)) ≤ Real.exp (-((r : ℝ) * Δ / 2)) := by
      have := Real.exp_pos (-((r : ℝ) * Δ / 2))
      nlinarith
    linarith
  have h_loc_24558 : N * Δ / c1 * (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2))) =
      N ^ 2 * (40 * Δ ^ 2 / c1 ^ 2) *
        (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) := by
    rw [Real.exp_neg (ε * T), h_loc_22791]
    unfold finite_error_bound
    field_simp
  have h_le_3375 : cc * n ≤ 16 * b * η / c1 := by rw [le_div_iff₀ hc1]; linarith [h_le_8011]
  have h_ne_zero_368 : 0 ≤ N * n * X * (Δ / η) * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) := by
    positivity
  have h_loc_14291 : cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) ≤
      N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 *
        (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by
    calc cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)))
        = (cc * n) * (N * n * X * (Δ / η) * Real.exp (Δ / 2) *
            Real.exp (-((r : ℝ) * Δ / 2))) := by ring
      _ ≤ (16 * b * η / c1) * (N * n * X * (Δ / η) * Real.exp (Δ / 2) *
            Real.exp (-((r : ℝ) * Δ / 2))) := mul_le_mul_of_nonneg_right h_le_3375 h_ne_zero_368
      _ = 16 * Real.exp (Δ / 2) * X * (N * Δ / c1) * (b * n * Real.exp (-((r : ℝ) * Δ / 2))) := by
          field_simp
      _ ≤ 16 * Real.exp (Δ / 2) * X * (N * Δ / c1) *
            (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2))) := by
          gcongr
      _ = 16 * Real.exp (Δ / 2) * X * (N * Δ / c1 *
            (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2)))) := by ring
      _ = 16 * Real.exp (Δ / 2) * X * (N ^ 2 * (40 * Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2)))) := by rw [h_loc_24558]
      _ = (640 * Real.exp (Δ / 2)) * (N ^ 2 * (Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by ring
      _ ≤ 730 * (N ^ 2 * (Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by
          gcongr
          linarith
      _ = _ := by ring
  calc ∑ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) *
        (n ^ 2 * Real.exp (-((s : ℝ) * η)) * (C1 * Real.log n + δ * T) +
          interval_log_integral T (scaled_family_function η φ τ (finite_approximation_bound_1 ε T Δ r) s) *
            paired_integrals_eq_diagonal T (scaled_family_function η φ τ (finite_approximation_bound_1 ε T Δ r) s) / Fintype.card G)
      ≤ ∑ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) *
          (n ^ 2 * Real.exp (-((s : ℝ) * η)) * X) :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (h_loc_5629 s hs) (hw0 s)
    _ = cc * N * (n ^ 2 * X) * ∑ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ, Real.exp (-((s : ℝ) * η / 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h : Real.exp ((s : ℝ) * η / 2) * Real.exp (-((s : ℝ) * η)) =
            Real.exp (-((s : ℝ) * η / 2)) := by rw [← Real.exp_add]; ring_nf
        calc _ = cc * N * (n ^ 2 * X) * (Real.exp ((s : ℝ) * η / 2) * Real.exp (-((s : ℝ) * η))) := by
              ring
          _ = _ := by rw [h]
    _ ≤ cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) :=
        mul_le_mul_of_nonneg_left h_mem_2116 (by positivity)
    _ ≤ _ := h_loc_14291

end ExtendedRiemannHypothesis_1.IntegrableSums
