module
public import P.PowTwoPrimeLogCutoffBound_M92472
public import P.PrimePolynomialConditionHolds_M66416

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 w_arith.FiniteIndexFilters

namespace effective_prime_log_estimate

theorem prime_bound_factorization {m : ℕ} (hm : m ≠ 0) :
    compatible_with_subfield 2 (m / prime_bound_1 m) ∧ prime_bound_1 m * (m / prime_bound_1 m) = m := by
  classical
  set Q := ∏ p ∈ m.primeFactors with ¬ m.factorization p = 1, p ^ m.factorization p
  have h_loc_17958 : prime_bound_1 m * Q = m := by
    calc prime_bound_1 m * Q
        = (∏ p ∈ m.primeFactors with m.factorization p = 1, p ^ m.factorization p) * Q := by
          congr 1
          exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2, pow_one]
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
          Finset.prod_filter_mul_prod_filter_not _ _ _
      _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm
  have he : 0 < prime_bound_1 m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h_loc_17958 ▸ hm))
  have height_ratio_le : m / prime_bound_1 m = Q := Nat.div_eq_of_eq_mul_right he h_loc_17958.symm
  rw [height_ratio_le]
  refine ⟨⟨Finset.prod_pos fun p hp ↦
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hp).1) _, fun l hl h_le_4437 ↦ ?_⟩, h_loc_17958⟩
  obtain ⟨p, hp, mul_map_div_of_fixed⟩ := (Nat.prime_iff.1 hl).dvd_finsetProd_iff _ |>.1 h_le_4437
  have hp' := Finset.mem_filter.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hp'.1
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hpp).1 (hl.dvd_of_dvd_pow mul_map_div_of_fixed)
  have hpos := hpp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp'.1)
  exact (pow_dvd_pow l (by omega)).trans (Finset.dvd_prod_of_mem _ hp)

theorem radical_sq_mul_div_le_sq (h_loc_12449 : prime_polynomial_condition_1) {m : ℕ} (hm : m ≠ 0) :
    naturalRadical_1 m ^ 2 * (m / prime_bound_1 m) ≤ m ^ 2 := by
  obtain ⟨hQ, h_loc_17958⟩ := prime_bound_factorization hm
  set Q := m / prime_bound_1 m
  have he : 0 < prime_bound_1 m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h_loc_17958 ▸ hm))
  have h_loc_1568 : naturalRadical_1 m ≤ prime_bound_1 m * naturalRadical_1 Q :=
    calc naturalRadical_1 m = naturalRadical_1 (prime_bound_1 m * Q) := by rw [h_loc_17958]
      _ ≤ naturalRadical_1 (prime_bound_1 m) * naturalRadical_1 Q := prime_polynomial_condition_holds_4.1 _ _
      _ ≤ prime_bound_1 m * naturalRadical_1 Q := Nat.mul_le_mul_right _ (prime_polynomial_condition_holds_4.2.2.1 _ he)
  calc naturalRadical_1 m ^ 2 * Q ≤ (prime_bound_1 m * naturalRadical_1 Q) ^ 2 * Q := by gcongr
    _ = prime_bound_1 m ^ 2 * (naturalRadical_1 Q ^ 2 * Q) := by ring
    _ ≤ prime_bound_1 m ^ 2 * (Q * Q) := by gcongr; exact h_loc_12449 2     Q hQ
    _ = (prime_bound_1 m * Q) ^ 2 := by ring
    _ = m ^ 2 := by rw [h_loc_17958]

theorem rpow_mul_le_linear (k : ℕ) :
    4 * (k : ℝ) * (30 : ℝ) ^ (1 + 1 / 64 : ℝ) ≤ 3600 * k := by
  have h : (30 : ℝ) ^ (1 + 1 / 64 : ℝ) ≤ 30 ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (30 : ℝ) ^ (2 : ℝ) = 900 := by norm_num
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

end effective_prime_log_estimate

open effective_prime_log_estimate in
theorem prime_log_effective_bound : effective_prime_log_estimate := by
  intro h_loc_12449 k hK n hn
  set δ : ℝ := 1 / 64 with hδ
  set A : ℝ := 4 * (k : ℝ) * 30 ^ (1 + δ)
  have h_ne_zero_861 : 0 ≤ A := by positivity
  have hA : A ≤ 3600 * k := rpow_mul_le_linear k
  set m := Nat.fib n
  have hm0 : 0 < m := Nat.fib_pos.2 (by omega)
  obtain ⟨hQ, -⟩ := prime_bound_factorization hm0.ne'
  set P := m / prime_bound_1 m
  have hR : naturalRadical_1 m ^ 2 * P ≤ m ^ 2 := radical_sq_mul_div_le_sq h_loc_12449 hm0.ne'
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast hQ.1
  have hR' : ((naturalRadical_1 m : ℕ) : ℝ) ^ 2 * P ≤ (m : ℝ) ^ 2 := by exact_mod_cast hR
  set r : ℝ := ((naturalRadical_1 m : ℕ) : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hb : (m : ℝ) ^ 2 ≤ A * ((m : ℝ) * r) ^ (1 + δ) := by
    have := hK n hn
    rw [mul_assoc 30, Real.mul_rpow (by norm_num) (by positivity)] at this
    simpa only [A, mul_assoc] using this
  have hsq : (m : ℝ) ^ 4 ≤ A ^ 2 * (((m : ℝ) * r) ^ 2) ^ (1 + δ) := by
    rw [← Real.rpow_pow_comm (by positivity), ← mul_pow,
      show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hb 2
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((m : ℝ) ^ 4) ^ (1 + δ) = (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast (m : ℝ) 4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    rw [hδ]
    ring
  have key : (P : ℝ) ^ (1 + δ) * (m : ℝ) ^ 4 ≤ A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 :=
    calc (P : ℝ) ^ (1 + δ) * (m : ℝ) ^ 4
        ≤ (P : ℝ) ^ (1 + δ) * (A ^ 2 * (((m : ℝ) * r) ^ 2) ^ (1 + δ)) := by gcongr
      _ = A ^ 2 * (((m : ℝ) * r) ^ 2 * P) ^ (1 + δ) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          ring
      _ ≤ A ^ 2 * ((m : ℝ) ^ 4) ^ (1 + δ) := by
          gcongr
          calc ((m : ℝ) * r) ^ 2 * P = (m : ℝ) ^ 2 * (r ^ 2 * P) := by ring
            _ ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ 2 := by gcongr
            _ = (m : ℝ) ^ 4 := by ring
      _ = A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 := by rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]; ring
  have h_loc_11712 := le_of_mul_le_mul_right key (by positivity)
  calc ((m / prime_bound_1 m : ℕ) : ℝ) = (P : ℝ) := rfl
    _ ≤ (P : ℝ) ^ (1 + δ) := Real.self_le_rpow_of_one_le hP (by norm_num)
    _ ≤ A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) := h_loc_11712
    _ ≤ (3600 * (k : ℝ)) ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) := by gcongr
    _ = ((prime_log_cutoff k : ℕ) : ℝ) * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ) := by
          simp only [prime_log_cutoff, m]
          push_cast
          ring

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
