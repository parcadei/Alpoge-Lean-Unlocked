module
public import P.RationalUltrascale_M24752

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

namespace com_125
open Ari_102

namespace RationalUltrascale
variable (sc : RationalUltrascale)

theorem prime_support_nonempty : sc.ω.S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := sc.ω.sum_fiber_eq_sum_sigma
  rw [h, Finset.sum_empty] at h1
  exact zero_ne_one h1

theorem seven_le_scale : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.prime_support_nonempty
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P hP
  exact h7.trans (sc.exists_computable_growth_exponent P hP).2

theorem lower_scale_le_height : sc.lo ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.prime_support_nonempty
  exact (sc.exists_computable_growth_exponent P hP).1.trans (sc.exists_computable_growth_exponent P hP).2

theorem one_le_log_scale_1 : 1 ≤ Real.log sc.Y := by
  rw [Real.le_log_iff_exp_le (by linarith [sc.seven_le_scale])]
  have := Real.exp_one_lt_d9
  linarith [sc.seven_le_scale]

theorem log_scale_le : Real.log sc.Y ≤ sc.T := by
  have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
  have hl := sc.one_le_log_scale_1
  nlinarith [sc.log_bound_eq]

theorem scale_index_le : (sc.n : ℝ) ≤ sc.T := by
  have hn : (0 : ℝ) ≤ sc.n := by positivity
  have hl := sc.one_le_log_scale_1
  nlinarith [sc.log_bound_eq]

theorem lambda_le_scale_sq : sc.ω.Λ ≤ sc.Y ^ 2 := by
  have h_lt_228 := sc.seven_le_scale
  have hΛ := sc.ω.lambda_pos
  have h1 : (1 : ℝ) ≤ (∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ)) / sc.ω.Λ := by
    rw [← sc.ω.sum_fiber_eq_sum_sigma, Finset.sum_div]
    exact Finset.sum_le_sum fun P hP => sc.ω.weighted_value_le_log_bound P hP
  have h2 : sc.ω.Λ ≤ ∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ) := by
    rw [le_div_iff₀ hΛ, one_mul] at h1
    exact h1
  have h3 : ∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ) ≤ sc.ω.S.card * Real.log sc.Y := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun P hP => Real.log_le_log ?_ (sc.exists_computable_growth_exponent P hP).2
    exact_mod_cast (P.2.pos)
  have h4 : (sc.ω.S.card : ℝ) ≤ sc.Y + 1 := by
    have hc : sc.ω.S.card ≤ (Finset.range (⌊sc.Y⌋₊ + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) ?_ ?_
      · intro P hP
        have hle : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Nat.le_floor hle)
      · intro P _ Q _ h
        exact Subtype.val_injective h
    rw [Finset.card_range] at hc
    have : ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ) ≤ sc.Y + 1 := by
      push_cast
      linarith [Nat.floor_le (show (0 : ℝ) ≤ sc.Y by linarith)]
    exact (by exact_mod_cast hc : (sc.ω.S.card : ℝ) ≤ ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ)).trans this
  have h5 : Real.log sc.Y ≤ sc.Y - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have abv_100 : 0 ≤ Real.log sc.Y := by linarith [sc.one_le_log_scale_1]
  have h7 : (sc.ω.S.card : ℝ) * Real.log sc.Y ≤ (sc.Y + 1) * (sc.Y - 1) :=
    mul_le_mul h4 h5 abv_100 (by linarith)
  nlinarith

theorem log_scale_ratio_le : 20 * Real.log (sc.G / sc.e) ≤ 2 * sc.T := by
  have hG : 0 < sc.G := by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
  have h_loc_10555 : 0 < sc.G / sc.e := div_pos hG sc.ramification_index_pos
  have hY : 0 < sc.Y := by linarith [sc.seven_le_scale]
  have h1 : (sc.G / sc.e) ^ 20 ≤ sc.Y ^ 2 := sc.bound_trans_eq.trans sc.lambda_le_scale_sq
  have h2 := Real.log_le_log (pow_pos h_loc_10555 20) h1
  rw [Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  linarith [sc.log_scale_le]

theorem log_scale_ratio_le_1 : Real.log (sc.G / sc.e) ≤ sc.T := by
  have := sc.log_scale_ratio_le
  have hT : 0 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  linarith

end RationalUltrascale

theorem log_beta_le_scale {c : ℕ} (hc : 1 ≤ c) {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h : FiniteMeasureScaleBounds c sc g) :
    Real.log g.β ≤ sc.T := by
  obtain ⟨-, hW⟩ := h
  obtain ⟨-, -, h_loc_22088, hlo, -⟩ := hW
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hme_102 : sc.T ≤ sc.T ^ c := le_self_pow₀ pol_110 (by omega)
  have hβ : (1 : ℝ) ≤ g.β := by linarith
  have h_mem_2083 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right (by linarith) pol_110
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_le_8613 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ h_loc_8098 (by omega)
  have hle : g.β ≤ sc.Y := h_mem_2083.trans (h_le_8613.trans (hlo.trans sc.lower_scale_le_height))
  exact (Real.log_le_log (by linarith) hle).trans sc.log_scale_le

end com_125
