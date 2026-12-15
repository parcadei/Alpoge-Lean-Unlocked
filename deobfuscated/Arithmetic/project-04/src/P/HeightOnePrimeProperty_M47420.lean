module
public import P.WeightedSumBound_M35628

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

theorem height_one_prime_property : elliptic_reduction_condition_3 := by
  intro L _ _ ρ j₁ j₂ p N A g hp hN hA hρ hg h_loc_4271 h_loc_1904
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hA' : (A / p : ℝ) ≤ 10 ^ 8 * N := by
    rw [div_le_iff₀ hp0]
    have h : (A : ℝ) ≤ 10 ^ 8 * p * N := by exact_mod_cast hA
    linarith
  have key := weighted_sum_bound (B := 10 ^ 8) (C := 10 ^ 30) hp.one_le hN
    (by norm_num) hA' hρ hg h_loc_4271 h_loc_1904
  have h_loc_19600 : ∀ x : L, 0 ≤ ht x := fun x =>
    div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have exh_100 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hX : 0 ≤ ht j₁ + ht j₂ + log p ^ 3 := by
    have := h_loc_19600 j₁
    have := h_loc_19600 j₂
    positivity
  generalize ht j₁ + ht j₂ + log p ^ 3 = X at key hX ⊢
  generalize hC : (10 : ℝ) ^ 30 = C at key ⊢
  have analytic_geometry : 0 ≤ C := hC ▸ by positivity
  nlinarith [mul_nonneg analytic_geometry hX]

end Corollaries_1
