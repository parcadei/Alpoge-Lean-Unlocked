import P.EtaleSolution_M04379

namespace w_arith.RelativeForm_1.number_field_absolute_value_bound_2
open w_arith.One w_arith.V.CoprimeSumHypotheses

theorem six_le_degree_cutoff (d : ℕ) : 6 ≤ degree_cutoff d := by
  unfold degree_cutoff
  have h : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  exact h.trans (Nat.le_self_pow (by norm_num) _)

theorem sixteen_mul_sq_le_degree_cutoff (d : ℕ) : 16 * d ^ 2 ≤ degree_cutoff d := by
  unfold degree_cutoff
  have h1 : d ≤ (d + 3).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have h2 : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have h3 : 16 ≤ (d + 3).factorial ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  calc 16 * d ^ 2 ≤ (d + 3).factorial ^ 4 * (d + 3).factorial ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 2)
    _ = (d + 3).factorial ^ 6 := by ring

private lemma degree_cutoff_le_pow (d : ℕ) : degree_cutoff d ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := by
  unfold degree_cutoff
  have h : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) :=
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((d + 3) * (d + 3)) := by rw [← pow_mul]
  calc (d + 3).factorial ^ 6 ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul, mul_comm]

private lemma quadratic_add_pow_le_pow (d L : ℕ) : 6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7 ≤
    2 ^ (L + 8 * (d + 3)) := by
  have hu : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hu.le hu.le
  have h_loc_9582 : 2 ^ (2 * (d + 3) + 4) ≤ 2 ^ (8 * (d + 3)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_lt_382 : 6 * ((d + 3) * (d + 3)) + 10 ≤ 2 ^ (8 * (d + 3)) := by
    have h1 : 1 ≤ 2 ^ (2 * (d + 3)) := Nat.one_le_two_pow
    rw [pow_add] at h_loc_9582; omega
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

private lemma exists_exponential_growth_bounds (d L : ℕ) :
    max (2 ^ 2 ^ L) (degree_cutoff d) ≤ 2 ^ (2 ^ L + 6 * ((d + 3) * (d + 3))) ∧
      2 ^ L + 6 * ((d + 3) * (d + 3)) + 7 ≤ 2 ^ (L + 8 * (d + 3)) := by
  refine ⟨max_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)) ?_, ?_⟩
  · exact (degree_cutoff_le_pow d).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  · have := quadratic_add_pow_le_pow d L
    omega

theorem polynomial_complexity_lower_bounds (d n L : ℕ) :
    10 ^ 12 * (L + 8 * (d + 3) + 1) ≤ adjusted_degree_complexity_bound d n L ∧ 4 * (n + 2) * degree_cutoff d ≤
        adjusted_degree_complexity_bound d n L := by
  have hC := six_le_degree_cutoff d
  unfold adjusted_degree_complexity_bound polynomial_degree_bound_3
  have hA : degree_cutoff d ≤ (degree_cutoff d ^ 3 + 1) ^ 3 :=
    calc degree_cutoff d ≤ degree_cutoff d ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ degree_cutoff d ^ 3 + 1 := Nat.le_succ _
      _ ≤ (degree_cutoff d ^ 3 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hA1 : 1 ≤ (degree_cutoff d ^ 3 + 1) ^ 3 := le_trans (by omega) hA
  constructor
  · calc 10 ^ 12 * (L + 8 * (d + 3) + 1) = 10 ^ 12 * 1 * 1 * (L + 8 * (d + 3) + 1) := by ring
      _ ≤ 10 ^ 12 * (degree_cutoff d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) :=    by
        gcongr; omega
  · calc 4 * (n + 2) * degree_cutoff d ≤ 10 ^ 12 * degree_cutoff d * (2 * (n + 2)) * 1 := by
          nlinarith [Nat.zero_le ((n + 2) * degree_cutoff d)]
      _ ≤ 10 ^ 12 * (degree_cutoff d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) := by
        gcongr; omega

theorem double_cutoff_le_power (d L : ℕ) :
    2 * max (2 ^ 2 ^ L) (degree_cutoff d) + 1 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := by
  obtain ⟨hg, hB⟩ := exists_exponential_growth_bounds d L
  generalize max (2 ^ 2 ^ L) (degree_cutoff d) = g at hg
  generalize 2 ^ L + 6 * ((d + 3) * (d + 3)) = B at hg hB
  have h1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have h2 : 2 ^ (B + 2) = 2 ^ B * 4 := by rw [pow_add]; norm_num
  calc 2 * g + 1 ≤ 2 ^ (B + 2) := by omega
    _ ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem degree_cutoff_complexity_bound (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds) (d n L : ℕ) :
    hom_congruence_of_trace_nondegenerate d 3 (max (2 ^ 2 ^ L) (degree_cutoff d)) ≤ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L := by
  have h_loc_9611 : hom_congruence_of_trace_nondegenerate d 3 (max (2 ^ 2 ^ L) (degree_cutoff d)) =
      (power_growth_bound d)^[9 ^ 3] (max (2 ^ 2 ^ L) (degree_cutoff d)) := rfl
  have exists_strip_exp_power := (exists_bihomogeneous_coordinates d).2.1 (9 ^ 3) (max (2 ^ 2 ^ L) (degree_cutoff d))
  rw [← h_loc_9611] at exists_strip_exp_power
  have hS := (polynomial_complexity_lower_bounds d n L).1
  obtain ⟨hg, hB⟩ := exists_exponential_growth_bounds d L
  have h_loc_15222 : d + 2 ≤ 2 ^ L + 6 * ((d + 3) * (d + 3)) := by
    have : d + 2 ≤ 6 * ((d + 3) * (d + 3)) := by nlinarith
    exact le_trans this (Nat.le_add_left _ _)
  generalize hom_congruence_of_trace_nondegenerate d 3 (max (2 ^ 2 ^ L) (degree_cutoff d)) = v at exists_strip_exp_power ⊢
  generalize max (2 ^ 2 ^ L) (degree_cutoff d) = g at hg exists_strip_exp_power
  generalize 2 ^ L + 6 * ((d + 3) * (d + 3)) = B at hg hB h_loc_15222
  generalize adjusted_degree_complexity_bound d n L = T at hS ⊢
  generalize hk : 2 * 9 ^ 3 = k at exists_strip_exp_power
  have hk' : k = 1458 := by rw [← hk]; norm_num
  have h_lt_39 : B < 2 ^ B := Nat.lt_two_pow_self
  have hbase : d + g + 2 ≤ 2 ^ (B + 1) := by
    have : 2 ^ (B + 1) = 2 ^ B * 2 := pow_succ _ _
    omega
  have hE : (d + 11) ^ k ≤ 2 ^ ((d + 11) * k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hB1 : B + 1 ≤ 2 ^ (L + 8 * (d + 3)) := by omega
  have h_mem_1543 : L + 8 * (d + 3) + (d + 11) * k ≤ T := by subst hk'; omega
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (B + 1) * (d + 11) ^ k ≤ 2 ^ T :=
    calc (B + 1) * (d + 11) ^ k ≤ 2 ^ (L + 8 * (d + 3)) * 2 ^ ((d + 11) * k) :=
          Nat.mul_le_mul hB1 hE
      _ = 2 ^ (L + 8 * (d + 3) + (d + 11) * k) := by rw [← pow_add]
      _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) h_mem_1543
  calc v ≤ (d + g + 2) ^ (d + 11) ^ k := exists_strip_exp_power
    _ ≤ (2 ^ (B + 1)) ^ (d + 11) ^ k := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((B + 1) * (d + 11) ^ k) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ T := Nat.pow_le_pow_right (by norm_num) parabolic_lie_automorphism_exp_of_nilpotent_ad

theorem twice_add_two_le_pow (d n L : ℕ) (h : d + n + 2 ≤ L) : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) :=
  calc 2 * (n + 2) ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (n + 3) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma mul_succ_le_pow_succ (m j : ℕ) : (m + 2) * (j + 1) ≤ (m + 2) ^ (j + 1) := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ (m + 2) ^ j := Nat.pow_le_pow_left (by omega) j
  calc (m + 2) * (j + 1) ≤ (m + 2) * (m + 2) ^ j := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = (m + 2) ^ (j + 1) := by rw [pow_succ, mul_comm]

theorem succ_mul_le_power {Q G M : ℕ} (h : G ≤ 2 ^ 2 ^ M) : (Q + 1) * G ≤ (Q + 2) ^ 2 ^ 2 ^ M := by
  have h1 : 1 ≤ 2 ^ 2 ^ M := Nat.one_le_two_pow
  have h2 := mul_succ_le_pow_succ Q (2 ^ 2 ^ M - 1)
  rw [Nat.sub_add_cancel h1] at h2
  exact le_trans (Nat.mul_le_mul (Nat.le_succ _) h) h2

theorem le_iterated_power (Q M : ℕ) : M ≤ (Q + 2) ^ 2 ^ 2 ^ M :=
  calc M ≤ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ 2 ^ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ (Q + 2) ^ 2 ^ 2 ^ M := Nat.pow_le_pow_left (show 2 ≤ Q + 2 by omega) _

end w_arith.RelativeForm_1.number_field_absolute_value_bound_2
