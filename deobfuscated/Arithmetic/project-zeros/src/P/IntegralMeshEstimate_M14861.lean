module

public import P.BoundedCharacterIntervalEstimate_M35510
public import P.ScaledIntervalProductEstimate_M47311
public import P.ScaledIntervalSumReindex_M43218
public import P.ShiftedWeightErrorEstimate_M34637
public import P.SumIntervalErrorLe_M53280
public import P.IntervalLogIntegralConstMul_M30337

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem integral_mesh_estimate {sh : G → ℕ → ℝ} {K0 : ℕ} {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 γ : ℝ} {ψ : G → ℂ} {m R : ℕ}
    (hm : 4 ≤ m) (hΔ : Δ = 1 / (m : ℝ)) (hη : 0 < η) (h_le_2958 : η ≤ β) (h_mem_307 : β ≤ 1 / (4 * m))
    (hRT : (R : ℝ) * Δ ≤ T) {C1 δ : ℝ}
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (hε : 0 < ε) (h_loc_5674 : ε < 1 / 8) (hc1 : 0 < c1) (hδ : 0 < δ)
    (hu0 : 1 ≤ 2 * ε * T) (h_loc_16402 : 4 * Real.log (1 / ε + 1) ≤ T)
    (h_loc_7993 : ∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n)
    (h_loc_21117 : ∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → φ τ b n k = 0)
    (h_measurable_34 : ∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
      c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k)
    (hQ : ∀ (ι : Type) [Fintype ι] (scaled_pair_sum : ι → G) (num start : ι → ℕ),
      (∀ i, Real.exp (ε * T) ≤ num i ∧ (num i : ℝ) ≤ Real.exp (9 / 10 * T)) →
      (∀ i, (start i : ℝ) * η + β ≤ T) →
      (∀ i j, i ≠ j → scaled_pair_sum i = scaled_pair_sum j →
        (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
      shifted_function_average sh K0 T (scaled_interval_sum η φ scaled_pair_sum num start) ≤
        interval_log_integral T (scaled_interval_sum η φ scaled_pair_sum num start) * paired_integrals_eq_diagonal T (scaled_interval_sum η φ scaled_pair_sum num start) /
            Fintype.card G +
          ∑ i, (num i : ℝ) ^ 2 * Real.exp (-((start i : ℝ) * η)) * (C1 * Real.log (num i) + δ * T) +
          Real.exp (ε * T) * (1 + interval_log_integral T (scaled_interval_sum η φ scaled_pair_sum num start)))
    (h_le_6508 : ∀ τ u, 0 ≤ weighted_group_profile φ η β ε T Δ γ ψ R τ u ∧ weighted_group_profile φ η β ε T Δ γ ψ R τ u ≤ 16) :
    shifted_function_average sh K0 T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R)) ≤
      interval_log_integral T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R)) * paired_integrals_eq_diagonal T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R)) / Fintype.card G +
        7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h_le_1907 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h_ne_zero_829 : 0 < Δ := by rw [hΔ]; positivity
  have h_loc_7337 : Δ ≤ 1 / 4 := by rw [hΔ, div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have h_le_5024 : 4 * β ≤ Δ := by
    rw [hΔ]
    have : β ≤ 1 / (4 * m) := h_mem_307
    rw [le_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ hm0]
    linarith
  have h_le_7025 : β ≤ 1 / 16 := by linarith
  have adj_101 : 0 < T := by nlinarith
  have h_le_5071 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have lie_103 : 0 < finite_error_bound ε T Δ c1 := by unfold finite_error_bound; positivity
  have hrR : ∀ r : Fin R, ((r : ℕ) : ℝ) * Δ + Δ ≤ T := by
    intro r
    have h1 : ((r : ℕ) : ℝ) + 1 ≤ R := by exact_mod_cast r.2
    nlinarith
  have hfl : ∀ r : ℕ, ∀ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊ := by
    intro r s hs
    unfold admissible_scales at hs
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
    rw [hΔ] at h1 h2 ⊢
    refine floor_constant_on_grid_cell (by omega) h1 ?_
    have : (0 : ℝ) ≤ β := by linarith
    nlinarith
  have hcell := fun (τ : G) (r : Fin R) => bounded_character_interval_estimate (C1 := C1) (δ := δ) (γ := γ) hψ hη h_le_2958 h_le_7025 h_le_5024 h_loc_7337 hε h_loc_5674
    hc1 hδ.le hu0 h_loc_16402 h_loc_7993 h_loc_21117 h_measurable_34 (hrR r) τ (hfl r)
  have hsS : ∀ (r : ℕ), ∀ s ∈ admissible_scales η β ((r : ℝ) * Δ) Δ,
      (r : ℝ) * Δ ≤ (s : ℝ) * η ∧ (s : ℝ) * η + β + η ≤ (r : ℝ) * Δ + Δ := by
    intro r s hs
    unfold admissible_scales at hs
    exact (Finset.mem_filter.1 hs).2
  have h_loc_18844 := shifted_weight_error_estimate sh K0 T η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => finite_approximation_bound_1 ε T Δ i.2) (fun i : G × Fin R => admissible_scales η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => weighted_group_error φ η β ε T Δ γ ψ i.1 i.2 * finite_error_bound ε T Δ c1 * Real.exp ((s : ℝ) * η / 2))
    (fun i => ((i.2 : ℕ) : ℝ) * Δ)
    (fun i s => (finite_approximation_bound_1 ε T Δ i.2 : ℝ) ^ 2 * Real.exp (-((s : ℝ) * η)) *
      (C1 * Real.log (finite_approximation_bound_1 ε T Δ i.2) + δ * T)) (Real.exp (ε * T))
    (fun i s => (hcell i.1 i.2).1 s) (fun i => (hcell i.1 i.2).2.1) (fun τ b n k => (h_loc_7993 τ b n k).1)
    (by
      intro i s hs u hu
      rw [hfl i.2 s hs] at hu
      have h_ne_zero_999 : ∀ k, 0 ≤ group_profile_sequence φ ε T Δ i.1 i.2 k := fun k => (h_loc_7993 _ _ _ _).1
      have h_lt_119 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → group_profile_sequence φ ε T Δ i.1 i.2 k = 0 :=
        fun k hk => h_loc_21117 _ _ _ _ hk
      obtain ⟨hsup, -⟩ := extrapolation_support_bound hη (by positivity) h_ne_zero_999 h_lt_119 hs (T := T) (hrR i.2)
      have h := hsup u hu
      have h2 := hsS i.2 s hs
      constructor <;> linarith)
    (by
      intro J st hst
      let e := J.equivFin.symm
      have hcs := scaled_interval_sum_reindex e η φ (fun i : J => (i : G × Fin R).1)
        (fun i : J => finite_approximation_bound_1 ε T Δ (i : G × Fin R).2) (fun i : J => st i)
      have hmem : ∀ k, st (e k) ∈ admissible_scales η β ((((e k : G × Fin R).2 : ℕ) : ℝ) * Δ) Δ :=
        fun k => hst _ (e k).2
      have h_le_6143 := hQ (Fin J.card) (fun k => (e k : G × Fin R).1)
        (fun k => finite_approximation_bound_1 ε T Δ (e k : G × Fin R).2) (fun k => st (e k))
        (fun k => by
          obtain ⟨-, -, h1, h2, -⟩ := finite_mesh_estimate (φ := φ) (c1 := c1) (r := ((e k : G × Fin R).2 : ℕ)) hη h_le_2958 h_le_7025 hε h_loc_5674 hc1 h_ne_zero_829
            hu0 h_loc_16402 h_loc_7993 h_measurable_34 (by linarith [hrR (e k : G × Fin R).2, h_ne_zero_829]) (e k : G × Fin R).1
          exact ⟨h1, h2⟩)
        (fun k => by
          have := hsS _ _ (hmem k)
          have := hrR (e k : G × Fin R).2
          linarith [hη])
        (by
          intro k k' hkk' outside_exceptional_primes
          have eva_108 : (e k : G × Fin R) ≠ (e k' : G × Fin R) := by
            intro h
            exact hkk' (e.injective (Subtype.ext h))
          have hr : (e k : G × Fin R).2 ≠ (e k' : G × Fin R).2 := by
            intro h
            exact eva_108 (Prod.ext outside_exceptional_primes h)
          have h1 := hsS _ _ (hmem k)
          have h2 := hsS _ _ (hmem k')
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with h | h
          · left
            have h3 : (((e k : G × Fin R).2 : ℕ) : ℝ) + 1 ≤ (((e k' : G × Fin R).2 : ℕ) : ℝ) := by
              exact_mod_cast h
            nlinarith
          · right
            have h3 : (((e k' : G × Fin R).2 : ℕ) : ℝ) + 1 ≤ (((e k : G × Fin R).2 : ℕ) : ℝ) := by
              exact_mod_cast h
            nlinarith)
      rw [hcs] at h_le_6143
      have hsum : ∑ k : Fin J.card, (finite_approximation_bound_1 ε T Δ (e k : G × Fin R).2 : ℝ) ^ 2 *
            Real.exp (-((st (e k) : ℝ) * η)) *
              (C1 * Real.log (finite_approximation_bound_1 ε T Δ (e k : G × Fin R).2) + δ * T) =
          ∑ i ∈ J, (finite_approximation_bound_1 ε T Δ i.2 : ℝ) ^ 2 * Real.exp (-((st i : ℝ) * η)) *
              (C1 * Real.log (finite_approximation_bound_1 ε T Δ i.2) + δ * T) := by
        rw [← Finset.sum_coe_sort J]
        exact Equiv.sum_comp e (fun i : J => (finite_approximation_bound_1 ε T Δ (i : G × Fin R).2 : ℝ) ^ 2 *
          Real.exp (-((st i : ℝ) * η)) * (C1 * Real.log (finite_approximation_bound_1 ε T Δ (i : G × Fin R).2) + δ * T))
      rw [hsum] at h_le_6143
      exact h_le_6143)
  rw [scaled_interval_product_estimate hm hΔ hη h_le_2958 h_mem_307 hRT, shifted_average_const_mul, interval_log_integral_const_mul,
    integral_const_mul_1] at h_loc_18844
  set N := finite_error_bound ε T Δ c1 with h_loc_22791
  clear_value N
  have h_loc_3471 : N ^ 2 * shifted_function_average sh K0 T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R)) ≤
      N * interval_log_integral T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R)) * (N * paired_integrals_eq_diagonal T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R))) / Fintype.card G +
        ∑ i : G × Fin R, N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((((i.2 : ℕ)) : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) +
        Real.exp (ε * T) * (1 + N * interval_log_integral T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R))) := by
    refine h_loc_18844.trans ?_
    gcongr with i
    exact (hcell i.1 i.2).2.2
  have hB := sum_interval_error_le (R := R) (C1 := C1) h_ne_zero_829 h_loc_7337 hε h_loc_5674 hu0 hc1 hδ.le hRT
  have h_mem_1279 : ∑ i : G × Fin R, N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((((i.2 : ℕ)) : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (((i.2 : ℕ)) : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) =
      Fintype.card G * (N ^ 2 * ∑ r ∈ Finset.range R, (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1))) := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    congr 2
    exact Fin.sum_univ_eq_sum_range (fun r : ℕ => (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1))) R
  rw [h_mem_1279] at h_loc_3471
  have h_mem_1342 : interval_log_integral T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R)) ≤ 16 * T * Fintype.card G := by
    unfold interval_log_integral
    calc _ ≤ ∑ τ : G, 16 * T := by
          refine Finset.sum_le_sum fun τ _ => ?_
          refine (le_abs_self _).trans ?_
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 16) ?_).trans ?_
          · intro u hu
            rw [Set.uIoc_of_le adj_101.le] at hu
            unfold integral_transform_1
            rw [Real.norm_eq_abs, abs_of_nonneg (by
              have := (h_le_6508 τ u).1
              positivity)]
            have h1 : Real.exp (u / 2) * Real.exp (-u) ≤ 1 := by
              rw [← Real.exp_add]
              exact Real.exp_le_one_iff.2 (by linarith [hu.1])
            have h2 := h_le_6508 τ u
            have h3 : 0 ≤ Real.exp (u / 2) * Real.exp (-u) := by positivity
            calc Real.exp (u / 2) * weighted_group_profile φ η β ε T Δ γ ψ R τ u * Real.exp (-u)
                = (Real.exp (u / 2) * Real.exp (-u)) * weighted_group_profile φ η β ε T Δ γ ψ R τ u := by ring
              _ ≤ 1 * 16 := mul_le_mul h1 h2.2 h2.1 zero_le_one
              _ = 16 := one_mul _
          · rw [sub_zero, abs_of_pos adj_101]
      _ = 16 * T * Fintype.card G := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  clear h_loc_18844 hcell
  have h_le_7037 : 0 ≤ Real.log (1 + 1 / (2 * ε)) := Real.log_nonneg (by
    have : 0 < 1 / (2 * ε) := by positivity
    linarith)
  have h_mem_1674 : 0 ≤ (2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) := by
    positivity
  have h_loc_8499 : 2 * ε * T ≤ ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
    have h2 : 2 * ε * T ≤ (1 + |C1|) * (2 * ε * T) :=
      le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (abs_nonneg C1))
    linarith
  have map_zeta_ratio : 1 ≤ ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := le_trans hu0 h_loc_8499
  have h_loc_24942 : Real.exp (ε * T) = N * (40 * Δ * ε) / c1 := by
    rw [h_loc_22791]; unfold finite_error_bound; field_simp
  have he1 : 1 ≤ Real.exp (ε * T) := Real.one_le_exp (by positivity)
  have val_151 : Real.exp (ε * T) ≤ N ^ 2 * (2 / c1 ^ 2) := by
    have h0 : 0 ≤ 40 * Δ * ε := by positivity
    have h_loc_16838 : 40 * Δ * ε ≤ 5 / 4 := by
      calc 40 * Δ * ε ≤ 40 * (1 / 4) * (1 / 8) := by gcongr
        _ = 5 / 4 := by norm_num
    have hlo_139 : (40 * Δ * ε) ^ 2 ≤ 2 := by
      calc (40 * Δ * ε) ^ 2 = (40 * Δ * ε) * (40 * Δ * ε) := sq _
        _ ≤ (5 / 4) * (5 / 4) := mul_le_mul h_loc_16838 h_loc_16838 h0 (by norm_num)
        _ ≤ 2 := by norm_num
    have hN2 : N ^ 2 * (2 / c1 ^ 2) = 2 * Real.exp (ε * T) ^ 2 / (40 * Δ * ε) ^ 2 := by
      rw [h_loc_22791]; unfold finite_error_bound; field_simp
    rw [hN2, le_div_iff₀ (by positivity)]
    calc Real.exp (ε * T) * (40 * Δ * ε) ^ 2 ≤ Real.exp (ε * T) * 2 :=
          mul_le_mul_of_nonneg_left hlo_139 (Real.exp_pos _).le
      _ ≤ 2 * Real.exp (ε * T) ^ 2 := by
          have := le_self_pow₀ he1 (show (2 : ℕ) ≠ 0 by norm_num)
          linarith
  have valuation_condition_of_analytic_hypotheses : Real.exp (ε * T) * (N * interval_log_integral T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R))) ≤
      N ^ 2 * (80 * Fintype.card G / c1) * (2 * ε * T) := by
    calc Real.exp (ε * T) * (N * interval_log_integral T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R)))
        ≤ Real.exp (ε * T) * (N * (16 * T * Fintype.card G)) := by gcongr
      _ = N ^ 2 * (640 * Δ * ε * T * Fintype.card G / c1) := by rw [h_loc_24942]; ring
      _ ≤ N ^ 2 * (80 * Fintype.card G / c1 * (2 * ε * T)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg N)
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc1]
          have hX : 0 ≤ ε * T * (Fintype.card G : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_right h_loc_7337 hX
          linarith
      _ = _ := by ring
  have h_loc_5511 : Real.exp (ε * T) ≤ N ^ 2 * (2 / c1 ^ 2) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) :=
    le_trans val_151 (le_mul_of_one_le_right (by positivity) map_zeta_ratio)
  have h_loc_10060 : Real.exp (ε * T) * (N * interval_log_integral T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R))) ≤
      N ^ 2 * (80 * Fintype.card G / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) :=
    valuation_condition_of_analytic_hypotheses.trans (mul_le_mul_of_nonneg_left h_loc_8499 (by positivity))
  have hB' := mul_le_mul_of_nonneg_left hB (show 0 ≤ (Fintype.card G : ℝ) * N ^ 2 by positivity)
  have hc : (Fintype.card G : ℝ) * (6570 / c1 ^ 2) + 2 / c1 ^ 2 + 80 * Fintype.card G / c1 ≤
      7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) := by
    have h1 : 0 < 1 / c1 ^ 2 := by positivity
    have h2 : 0 < 1 / c1 := by positivity
    have e1 : (Fintype.card G : ℝ) * (6570 / c1 ^ 2) = 6570 * Fintype.card G * (1 / c1 ^ 2) := by ring
    have e2 : (2 : ℝ) / c1 ^ 2 = 2 * (1 / c1 ^ 2) := by ring
    have spe_100 : 80 * (Fintype.card G : ℝ) / c1 = 80 * Fintype.card G * (1 / c1) := by ring
    rw [e1, e2, spe_100]
    have h3 : 0 ≤ (Fintype.card G : ℝ) * (1 / c1 ^ 2) := by positivity
    have h4 : 0 ≤ (Fintype.card G : ℝ) * (1 / c1) := by positivity
    have finite_prime_condition_of_max_valuation_diff : 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) =
        7000 * ((Fintype.card G : ℝ) * (1 / c1 ^ 2)) + 7000 * ((Fintype.card G : ℝ) * (1 / c1)) +
          7000 * (1 / c1 ^ 2) + 7000 * (1 / c1) := by ring
    rw [finite_prime_condition_of_max_valuation_diff]
    linarith
  have hA : (Fintype.card G : ℝ) * N ^ 2 * (6570 / c1 ^ 2 * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) +
      N ^ 2 * (2 / c1 ^ 2) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) + N ^ 2 * (80 * Fintype.card G / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) ≤
      N ^ 2 * (7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) := by
    have h_diff : 0 ≤ ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by linarith
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg N) h_diff)
    calc _ = ((Fintype.card G : ℝ) * (6570 / c1 ^ 2) + 2 / c1 ^ 2 + 80 * Fintype.card G / c1) *
          (N ^ 2 * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hsplit : N * interval_log_integral T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R)) * (N * paired_integrals_eq_diagonal T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R))) / Fintype.card G =
      N ^ 2 * (interval_log_integral T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R)) * paired_integrals_eq_diagonal T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R)) / Fintype.card G) := by ring
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (ε * T) * (1 + N * interval_log_integral T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R))) =
      Real.exp (ε * T) + Real.exp (ε * T) * (N * interval_log_integral T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R))) := by ring
  have hmul : (Fintype.card G : ℝ) * (N ^ 2 * ∑ r ∈ Finset.range R, (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1))) =
      (Fintype.card G : ℝ) * N ^ 2 * ∑ r ∈ Finset.range R, (730 * Δ ^ 2 / c1 ^ 2 * ((2 * ε * T / (2 * ε * T + (r : ℝ) * Δ)) ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * (|C1| * ((2 * ε * T + (r : ℝ) * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) := by ring
  rw [hsplit, parabolic_lie_automorphism_exp_of_nilpotent_ad, hmul] at h_loc_3471
  have hlo_102 : N ^ 2 * shifted_function_average sh K0 T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R)) ≤ N ^ 2 * (interval_log_integral T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R)) * paired_integrals_eq_diagonal T (integral_transform_1 (weighted_group_profile φ η β ε T Δ γ ψ R)) /
      Fintype.card G + 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1) * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T))) := by
    rw [mul_add]
    linarith
  exact le_of_mul_le_mul_left hlo_102 (by positivity)

end ExtendedRiemannHypothesis_1.IntegrableSums
