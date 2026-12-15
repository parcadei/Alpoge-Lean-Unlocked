module
public import P.NaturalBound_M34985

@[expose] public section

namespace w_arith.FiniteIndexFilters

open AbcStatement_1

namespace natural_bound_1

theorem radical_le_self_2 {m : ℕ} (hm : m ≠ 0) : naturalRadical_1 m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

theorem radical_mono_of_dvd {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : naturalRadical_1 m ≤ naturalRadical_1 n :=
  Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn)
    (fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)

theorem radical_pow_1 (m : ℕ) {k : ℕ} (hk : k ≠ 0) : naturalRadical_1 (m ^ k) = naturalRadical_1 m := by
  unfold naturalRadical_1
  rw [Nat.primeFactors_pow m hk]

theorem radical_consecutive_square_cube_le {n a b c d : ℕ} (hn : 0 < n) (ha : n = a ^ 2 * b ^ 3)
    (hc : n + 1 = c ^ 2 * d ^ 3) : naturalRadical_1 (n * 1 * (n + 1)) ≤ a * b * c * d := by
  have eva_108 : a * b * c * d ≠ 0 := by
    have h1 : a ^ 2 * b ^ 3 ≠ 0 := by omega
    have h2 : c ^ 2 * d ^ 3 ≠ 0 := by omega
    simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at h1 h2 ⊢
    exact ⟨⟨⟨h1.1, h1.2⟩, h2.1⟩, h2.2⟩
  have hdvd : n * 1 * (n + 1) ∣ (a * b * c * d) ^ 3 := by
    rw [mul_one, hc, ha]
    exact ⟨a * c, by ring⟩
  calc naturalRadical_1 (n * 1 * (n + 1)) ≤ naturalRadical_1 ((a * b * c * d) ^ 3) :=
        radical_mono_of_dvd hdvd (pow_ne_zero 3 eva_108)
    _ = naturalRadical_1 (a * b * c * d) := radical_pow_1 _ (by norm_num)
    _ ≤ a * b * c * d := radical_le_self_2 eva_108

end natural_bound_1

open natural_bound_1 in
theorem natural_upper_bound : natural_bound_1 := by
  intro ε K hε hK n a b c d hn ha hc
  have habc := hK n 1 (n + 1) hn one_pos (Nat.coprime_one_right n) rfl
  have h_loc_1568 := radical_consecutive_square_cube_le hn ha hc
  have h_le_6596 : (a * b * c * d) ^ 2 * (b * d) ≤ (n + 1) ^ 2 := by
    have : (a * b * c * d) ^ 2 * (b * d) = n * (n + 1) := by rw [ha] at hc ⊢; rw [hc]; ring
    rw [this, sq]
    exact Nat.mul_le_mul_right _ (Nat.le_succ n)
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with h_loc_22791
  set B : ℝ := ((b * d : ℕ) : ℝ) with h_arg_4920
  set P : ℝ := ((a * b * c * d : ℕ) : ℝ) with h_loc_20177
  set R : ℝ := ((naturalRadical_1 (n * 1 * (n + 1)) : ℕ) : ℝ) with h_loc_18331
  have hN : 0 < N := by positivity
  have hB : 0 ≤ B := by positivity
  have hP : 0 ≤ P := by positivity
  have hR : 0 ≤ R := by positivity
  have congruent_one_pow : 0 ≤ 1 + ε := by linarith
  have ht : 0 ≤ (1 + ε) / 2 := by linarith
  have h_loc_3967 : N ≤ K * R ^ (1 + ε) := by simpa [h_loc_22791, h_loc_18331] using habc
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push Not at hneg
    have : K * R ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (Real.rpow_nonneg hR _)
    linarith
  have h_inj_100 : R ^ (1 + ε) ≤ P ^ (1 + ε) :=
    Real.rpow_le_rpow hR (by simp only [h_loc_18331, h_loc_20177]; exact_mod_cast h_loc_1568) congruent_one_pow
  have height_bound_prod : P ^ 2 * B ≤ N ^ 2 := by
    simp only [h_loc_20177, h_arg_4920, h_loc_22791]; exact_mod_cast h_le_6596
  have ten_101 : (P ^ 2 * B) ^ ((1 + ε) / 2) ≤ (N ^ 2) ^ ((1 + ε) / 2) :=
    Real.rpow_le_rpow (by positivity) height_bound_prod ht
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ ((1 + ε) / 2) = x ^ (1 + ε) := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    push_cast
    ring
  rw [Real.mul_rpow (by positivity) hB, hsq P hP, hsq N hN.le,
    Real.rpow_add hN, Real.rpow_one] at ten_101
  have key : N * B ^ ((1 + ε) / 2) ≤ N * (K * N ^ ε) := by
    calc N * B ^ ((1 + ε) / 2) ≤ K * R ^ (1 + ε) * B ^ ((1 + ε) / 2) :=
          mul_le_mul_of_nonneg_right h_loc_3967 (Real.rpow_nonneg hB _)
      _ ≤ K * P ^ (1 + ε) * B ^ ((1 + ε) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_inj_100 hK0)
            (Real.rpow_nonneg hB _)
      _ = K * (P ^ (1 + ε) * B ^ ((1 + ε) / 2)) := by ring
      _ ≤ K * (N * N ^ ε) := mul_le_mul_of_nonneg_left ten_101 hK0
      _ = N * (K * N ^ ε) := by ring
  exact le_of_mul_le_mul_left key hN

end w_arith.FiniteIndexFilters
