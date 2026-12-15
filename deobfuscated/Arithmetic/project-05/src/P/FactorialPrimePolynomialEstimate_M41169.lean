module
public import P.PrimeBound_M29757

public section

namespace Corollaries_1

open AbcStatement_1 Filter

private lemma factorial_cube_bound (h_loc_12449 : prime_polynomial_condition_1) {K : ℝ}
    (hK : prime_polynomial_inequality_1 (1 / 4) K) {b : ℤ} (hb : b ≠ 0) {n : ℕ}
    (hn : is_positive_squarefull ((n.factorial : ℤ) + b).natAbs) (admissible_forms_criterion : b.natAbs ≤ n.factorial) :
    (n.factorial : ℝ) ^ 3 ≤ 32 * (K * |(b : ℝ)|) ^ 8 * |(b : ℝ)| ^ 10 * (4 ^ 10 : ℝ) ^ n := by
  set m := ((n.factorial : ℤ) + b).natAbs with hm
  have eva_108 : (n.factorial : ℤ) + b ≠ 0 := fun h =>
    hn.1.ne' (by rw [hm, h]; rfl)
  have h_loc_1568 : naturalRadical_1 m ^ 2 ≤ m := h_loc_12449 2 m hn
  have h_le_4818 : m ≤ n.factorial + b.natAbs := by simpa using Int.natAbs_add_le (n.factorial : ℤ) b
  have hB : (b.natAbs : ℝ) = |(b : ℝ)| := by push_cast [Nat.cast_natAbs]; rfl
  have automorphic_norm_condition_holds : |(b : ℝ)| ≤ n.factorial := by rw [← hB]; exact_mod_cast admissible_forms_criterion
  have hr : (naturalRadical_1 m : ℝ) ^ 2 ≤ 2 * n.factorial := by
    have : (m : ℝ) ≤ n.factorial + |(b : ℝ)| := by rw [← hB]; exact_mod_cast h_le_4818
    have h2 : ((naturalRadical_1 m : ℕ) : ℝ) ^ 2 ≤ m := by exact_mod_cast h_loc_1568
    linarith
  set F : ℝ := (n.factorial : ℝ)
  set B : ℝ := |(b : ℝ)|
  set r : ℝ := (naturalRadical_1 m : ℝ)
  have hF : 0 < F := by positivity
  have hX : 0 ≤ 4 ^ n * B * r := by positivity
  have h_loc_9582 : F ^ 8 ≤ (K * B) ^ 8 * (4 ^ n * B * r) ^ 10 := by
    calc F ^ 8 ≤ (K * B * (4 ^ n * B * r) ^ (1 + 1 / 4 : ℝ)) ^ 8 :=
          pow_le_pow_left₀ hF.le (hK b n hb eva_108) 8
      _ = (K * B) ^ 8 * (4 ^ n * B * r) ^ 10 := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 + 1 / 4 : ℝ)) 8, ← Real.rpow_mul hX]
          norm_num
  have h5 : (r ^ 2) ^ 5 ≤ (2 * F) ^ 5 := pow_le_pow_left₀ (by positivity) hr 5
  have key : F ^ 5 * F ^ 3 ≤ F ^ 5 * (32 * (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n) := by
    calc F ^ 5 * F ^ 3 = F ^ 8 := by ring
      _ ≤ (K * B) ^ 8 * (4 ^ n * B * r) ^ 10 := h_loc_9582
      _ = (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n * (r ^ 2) ^ 5 := by
          rw [← pow_mul, mul_comm 10 n, pow_mul]; ring
      _ ≤ (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n * (2 * F) ^ 5 := by gcongr
      _ = F ^ 5 * (32 * (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n) := by ring
  exact le_of_mul_le_mul_left key (by positivity)

theorem factorial_prime_polynomial_estimate : polynomial_prime_density := by
  rintro h_loc_12449 ⟨K, hK⟩ b hb
  set C : ℝ := 32 * (K * |(b : ℝ)|) ^ 8 * |(b : ℝ)| ^ 10
  have hC : 0 < C + 1 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    (FloorSemiring.tendsto_pow_div_factorial_atTop (4 ^ 10 : ℝ)).eventually_lt_const
      (one_div_pos.2 hC)
  refine (Set.finite_lt_nat (max N b.natAbs)).subset fun n hn => ?_
  by_contra hlt
  have h_le_7275 : N ≤ n := le_of_max_le_left (not_lt.1 hlt)
  have admissible_forms_criterion : b.natAbs ≤ n.factorial := (le_of_max_le_right (not_lt.1 hlt)).trans n.self_le_factorial
  have h_loc_14487 := factorial_cube_bound h_loc_12449 hK hb hn admissible_forms_criterion
  have hlt' := hN n h_le_7275
  have hF : (0 : ℝ) < n.factorial := by positivity
  have dimension_eq : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_lt_div_iff₀ hF hC, one_mul] at hlt'
  have : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 3 := le_self_pow₀ dimension_eq (by norm_num)
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 ^ 10) n]

end Corollaries_1

end
