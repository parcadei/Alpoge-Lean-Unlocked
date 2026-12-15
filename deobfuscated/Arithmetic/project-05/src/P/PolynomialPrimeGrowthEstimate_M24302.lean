module
public import P.PrimeBound_M29757

public section

namespace Corollaries_1

open AbcStatement_1

private lemma constant_pos_of_natural_bound {ε K : ℝ} (h : uniform_prime_polynomial_inequality ε K) : 0 < K := by
  have h1 := h 1 le_rfl
  by_contra hK
  have : 0 ≤ (30 * (Nat.fib 1 : ℝ) * naturalRadical_1 (Nat.fib 1)) ^ (1 + ε) := by positivity
  simp only [Nat.fib_one, Nat.cast_one, one_pow] at h1 this
  nlinarith

theorem polynomial_prime_growth_estimate : prime_condition_of_uniform_inequality := by
  intro hB δ hδ
  obtain ⟨K, hK⟩ := hB (δ / 2) (by positivity)
  set ε := δ / 2 with hε
  have h_loc_13761 := constant_pos_of_natural_bound hK
  set A : ℝ := 4 * K * 30 ^ (1 + ε) with hA
  have h_ne_zero_1198 : 0 < A := by positivity
  have hz : 0 < 1 + ε := by positivity
  refine ⟨A ^ (-(1 + ε)⁻¹), Real.rpow_pos_of_pos h_ne_zero_1198 _, fun n hn => ?_⟩
  set F : ℝ := (Nat.fib n : ℝ) with hF
  set R : ℝ := (naturalRadical_1 (Nat.fib n) : ℝ)
  have h_lt_898 : 0 < F := by simpa [hF] using Nat.fib_pos.2 hn
  have dimension_eq : 1 ≤ F := by simpa [hF] using Nat.one_le_iff_ne_zero.2 (Nat.fib_pos.2 hn).ne'
  have hlo_118 : 0 ≤ R := by positivity
  rw [← Real.rpow_le_rpow_iff (by positivity) hlo_118 hz, Real.mul_rpow (by positivity)
    (by positivity), ← Real.rpow_mul h_ne_zero_1198.le, ← Real.rpow_mul h_lt_898.le,
    neg_mul, inv_mul_cancel₀ hz.ne', Real.rpow_neg_one]
  have hbound : F ^ (2 : ℝ) ≤ A * F ^ (1 + ε) * R ^ (1 + ε) := by
    have := hK n hn
    rw [Real.mul_rpow (by positivity) hlo_118, Real.mul_rpow (by norm_num) h_lt_898.le] at this
    rw [Real.rpow_two, hA]
    linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 - δ) * (1 + ε) ≤ 1 - ε := by rw [hε]; nlinarith
  calc A⁻¹ * F ^ ((1 - δ) * (1 + ε)) ≤ A⁻¹ * F ^ (1 - ε) := by
        gcongr
    _ ≤ R ^ (1 + ε) := by
        rw [inv_mul_le_iff₀ h_ne_zero_1198]
        have hsplit : F ^ (2 : ℝ) = F ^ (1 - ε) * F ^ (1 + ε) := by
          rw [← Real.rpow_add h_lt_898]; ring_nf
        have hpos : 0 < F ^ (1 + ε) := Real.rpow_pos_of_pos h_lt_898 _
        nlinarith

end Corollaries_1
