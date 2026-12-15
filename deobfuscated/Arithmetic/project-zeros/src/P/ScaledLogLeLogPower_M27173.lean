module

public import P.UltrascalePowerBounds_M06661

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open com_125

theorem scaled_log_le_log_power {ce c : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h : ℝ} (hs : FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h) (hx : 0 < x) :
    c * Real.log (h * sc.T) ≤ B * Real.log x := by
  have hT : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_thirtieth_power
  have hh : 0 < h := lt_of_lt_of_le (pow_pos hT c) hs.scale_pow_le_2
  have hpos : 0 < (h * sc.T) ^ c := pow_pos (mul_pos hh hT) c
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_loc_2689 : sc.lo ≤ sc.Y := le_trans (sc.exists_computable_growth_exponent P hP).1 (sc.exists_computable_growth_exponent P hP).2
  rw [← Real.log_pow]
  exact le_trans (Real.log_le_log hpos (le_trans hs.lower_scale_ge h_loc_2689)) hs.log_scale_le_3

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition
