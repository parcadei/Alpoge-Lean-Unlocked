module

public import P.NumberFieldExtensionProperty_M49231

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

private theorem odd_prime_not_dvd_four {p : ℕ} (five_le_prime_1 : 5 ≤ p) : ¬ (p : ℤ) ∣ 4 := fun h => by
  have h4 : p ∣ 4 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) h4
  omega

private theorem large_prime_not_dvd_twenty_seven {p : ℕ} (hp : p.Prime) (five_le_prime_1 : 5 ≤ p) : ¬ (p : ℤ) ∣ 27 :=
  fun h => by
    have h_loc_8971 : p ∣ 3 ^ 3 := by norm_num; exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h_loc_8971)
    omega

private theorem not_dvd_mul_pow_succ {p : ℕ} (hp : p.Prime) {c A : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    {a e : ℕ} (ha : (p : ℤ) ^ a ∣ A) (ha' : ¬ (p : ℤ) ^ (a + 1) ∣ A) :
    ¬ (p : ℤ) ^ (e * a + 1) ∣ c * A ^ e := by
  obtain ⟨A', rfl⟩ := ha
  have hA' : ¬ (p : ℤ) ∣ A' := fun h => ha' (by rw [pow_succ]; exact mul_dvd_mul_left _ h)
  have h_loc_22801 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [show c * ((p : ℤ) ^ a * A') ^ e = (p : ℤ) ^ (e * a) * (c * A' ^ e) by
      rw [mul_pow, pow_mul']; ring,
    pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))]
  intro h
  rcases h_loc_22801.dvd_mul.mp h with h | h
  · exact hc h
  · exact hA' (h_loc_22801.dvd_of_dvd_pow h)

private theorem exists_truncated_order (q X : ℤ) {lo c : ℕ} (hlo : lo ≤ c) (h : q ^ lo ∣ X) :
    ∃ a, lo ≤ a ∧ a ≤ c ∧ ∀ i ≤ c, (q ^ i ∣ X ↔ i ≤ a) :=
  ⟨Nat.findGreatest (fun i => q ^ i ∣ X) c, Nat.le_findGreatest hlo h, Nat.findGreatest_le c,
    fun _ hi => ⟨fun hi' => Nat.le_findGreatest hi hi',
      fun hia => (pow_dvd_pow q hia).trans (Nat.findGreatest_spec (P := fun i => q ^ i ∣ X) hlo h)⟩⟩

private theorem prime_tail_eq_zero_of_nine_le {p k : ℕ} {A B : ℤ} (hk : 9 ≤ k) :
    local_indicator_difference p A B k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private theorem prime_power_residue_eq_indicator {p e : ℕ} {A B : ℤ} (he : 2 ≤ e) :
    (prime_power_residue p e A B : ℝ) = prop_indicator (weierstrass_invariant A B ≠ 0 ∧ prime_pair_condition_2 p A B ∧
      prime_pair_condition p A B ∧ local_prime_bound_1 p A B + 2 = e) := by
  simp only [prime_power_residue, prop_indicator, show e ≠ 0 by omega, show e ≠ 1 by omega, ite_false]
  split_ifs <;> simp

open Classical in
private theorem prop_indicator_eq_int_cast (P : Prop) :
    prop_indicator P = ((if P then 1 else 0 : ℤ) : ℝ) := by
  rw [prop_indicator]
  split_ifs <;> simp

private theorem prime_power_divisibility_cases {p : ℕ} {A B : ℤ} {a b : ℕ}
    (hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a) (hA2 : (p : ℤ) ^ 2 ∣ A ↔ 2 ≤ a) (complex_derivative_eq : (p : ℤ) ^ 3 ∣ A ↔ 3 ≤ a)
    (matrix_differential_eq : (p : ℤ) ^ 4 ∣ A ↔ 4 ≤ a) (submodule_independence : (p : ℤ) ^ 2 ∣ B ↔ 2 ≤ b)
    (finite_module_eq : (p : ℤ) ^ 3 ∣ B ↔ 3 ≤ b) (finsupp_identity : (p : ℤ) ^ 4 ∣ B ↔ 4 ≤ b)
    (matrix_submodule_bound : (p : ℤ) ^ 5 ∣ B ↔ 5 ≤ b) (h_loc_13110 : (p : ℤ) ^ 6 ∣ B ↔ 6 ≤ b)
    (hD : ∀ m, (p : ℤ) ^ m ∣ weierstrass_invariant A B ↔ weierstrass_invariant A B = 0 ∨ m ≤ modular_pair_count p A B)
    (hei_109 : weierstrass_invariant A B = 0 ∨ min (3 * a) (2 * b) ≤ modular_pair_count p A B)
    (h_mem_1661 : a < 4 → 3 * a < 2 * b → weierstrass_invariant A B ≠ 0 ∧ modular_pair_count p A B ≤ 3 * a)
    (h_le_1570 : b < 6 → 2 * b < 3 * a → weierstrass_invariant A B ≠ 0 ∧ modular_pair_count p A B ≤ 2 * b)
    (ha4 : a ≤ 4) (h_loc_13604 : b ≤ 6) {k : ℕ} (hk : 1 ≤ k) (h_loc_4624 : k ≤ 8) :
    prop_indicator (weierstrass_invariant A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ modular_pair_count p A B ∧ modular_pair_count p A B + 1 = k + 2) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ modular_pair_count p A B = k + 2))) =
      prop_indicator (prime_pair_condition_1 p (k + 1) A B) - prop_indicator (prime_pair_condition_1 p (k + 2) A B) +
      (if 5 ≤ k then
        prop_indicator (prime_curve_condition p (k - 4) A B) - prop_indicator (prime_curve_condition p (k - 3) A B)
      else 0) + local_indicator_difference p A B k := by
  interval_cases k <;> interval_cases a <;> interval_cases b <;>
    simp only [local_indicator_difference, prime_pair_condition_1, prime_curve_condition, prime_pow_dvd_pair, prop_indicator_eq_int_cast,
      pow_one, hA1, hA2, complex_derivative_eq, matrix_differential_eq, submodule_independence, finite_module_eq, finsupp_identity, matrix_submodule_bound, h_loc_13110, hD, Nat.reduceLeDiff, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true, false_and,
      and_false, not_true_eq_false, not_false_eq_true, false_or, or_false, add_zero, sub_zero,
      ← Int.cast_sub, ← Int.cast_add, Int.cast_inj] <;>
    clear hA1 hA2 complex_derivative_eq matrix_differential_eq submodule_independence finite_module_eq finsupp_identity matrix_submodule_bound h_loc_13110 hD <;>
    generalize modular_pair_count p A B = v at * <;>
    generalize weierstrass_invariant A B = D at * <;>
    (try split_ifs) <;> omega

private theorem pow_dvd_invariant_iff {p : ℕ} {A B : ℤ} {a b : ℕ}
    (hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a) (hA2 : (p : ℤ) ^ 2 ∣ A ↔ 2 ≤ a) (complex_derivative_eq : (p : ℤ) ^ 3 ∣ A ↔ 3 ≤ a)
    (finite_module_eq : (p : ℤ) ^ 3 ∣ B ↔ 3 ≤ b)
    (hD : ∀ m, (p : ℤ) ^ m ∣ weierstrass_invariant A B ↔ weierstrass_invariant A B = 0 ∨ m ≤ modular_pair_count p A B)
    (h_mem_1661 : a < 4 → 3 * a < 2 * b → weierstrass_invariant A B ≠ 0 ∧ modular_pair_count p A B ≤ 3 * a)
    (h_le_1570 : b < 6 → 2 * b < 3 * a → weierstrass_invariant A B ≠ 0 ∧ modular_pair_count p A B ≤ 2 * b)
    {k : ℕ} (h_lt_92 : 9 ≤ k) :
    prop_indicator (weierstrass_invariant A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ modular_pair_count p A B ∧ modular_pair_count p A B + 1 = k + 2) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ modular_pair_count p A B = k + 2))) =
      prop_indicator (prime_pair_condition_1 p (k + 1) A B) - prop_indicator (prime_pair_condition_1 p (k + 2) A B) +
      (if 5 ≤ k then
        prop_indicator (prime_curve_condition p (k - 4) A B) - prop_indicator (prime_curve_condition p (k - 3) A B)
      else 0) + local_indicator_difference p A B k := by
  simp only [prime_tail_eq_zero_of_nine_le h_lt_92, show 5 ≤ k by omega, ite_true, prime_pair_condition_1,
    prime_curve_condition, prop_indicator_eq_int_cast, hA1, hA2, complex_derivative_eq, finite_module_eq, hD]
  simp only [add_zero, ← Int.cast_sub, ← Int.cast_add, Int.cast_inj]
  generalize modular_pair_count p A B = v at *
  generalize weierstrass_invariant A B = D at *
  split_ifs <;> omega

theorem prime_divisibility_split : prime_finset_bound_3 := by
  intro p hp five_le_prime_1 A B
  have := Fact.mk hp
  obtain ⟨a, -, ha4, hA⟩ := exists_truncated_order (p : ℤ) A (lo := 0) (c := 4) (by norm_num)
    (by simp)
  obtain ⟨b, -, h_loc_13604, hB⟩ := exists_truncated_order (p : ℤ) B (lo := 0) (c := 6) (by norm_num)
    (by simp)
  have hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a := by simpa using hA 1 (by norm_num)
  have hD : ∀ m, (p : ℤ) ^ m ∣ weierstrass_invariant A B ↔ weierstrass_invariant A B = 0 ∨ m ≤ modular_pair_count p A B :=
    fun m => padicValInt_dvd_iff m _
  have hD1 : (p : ℤ) ∣ weierstrass_invariant A B ↔ weierstrass_invariant A B = 0 ∨ 1 ≤ modular_pair_count p A B := by
    simpa using hD 1
  have h_loc_14487 : (p : ℤ) ^ (3 * a) ∣ 4 * A ^ 3 :=
    dvd_mul_of_dvd_right (by rw [pow_mul']; exact pow_dvd_pow_of_dvd ((hA a ha4).mpr le_rfl) 3) 4
  have h_le_6630 : (p : ℤ) ^ (2 * b) ∣ 27 * B ^ 2 :=
    dvd_mul_of_dvd_right (by rw [pow_mul']; exact pow_dvd_pow_of_dvd ((hB b h_loc_13604).mpr le_rfl) 2) 27
  have hei_109 : weierstrass_invariant A B = 0 ∨ min (3 * a) (2 * b) ≤ modular_pair_count p A B :=
    (hD _).mp (dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans h_loc_14487)
      ((pow_dvd_pow _ (min_le_right _ _)).trans h_le_6630))
  have h_mem_1661 : a < 4 → 3 * a < 2 * b → weierstrass_invariant A B ≠ 0 ∧ modular_pair_count p A B ≤ 3 * a := by
    intro ha hab
    have h := not_dvd_mul_pow_succ (e := 3) hp (odd_prime_not_dvd_four five_le_prime_1) ((hA a ha4).mpr le_rfl)
      (by rw [hA (a + 1) (by omega)]; omega)
    rw [← dvd_add_left ((pow_dvd_pow _ (by omega : 3 * a + 1 ≤ 2 * b)).trans h_le_6630)] at h
    change ¬ _ ∣ weierstrass_invariant A B at h
    rw [hD] at h
    push Not at h
    exact ⟨h.1, by omega⟩
  have h_le_1570 : b < 6 → 2 * b < 3 * a → weierstrass_invariant A B ≠ 0 ∧ modular_pair_count p A B ≤ 2 * b := by
    intro hb hab
    have h := not_dvd_mul_pow_succ (e := 2) hp (large_prime_not_dvd_twenty_seven hp five_le_prime_1)
      ((hB b h_loc_13604).mpr le_rfl) (by rw [hB (b + 1) (by omega)]; omega)
    rw [← dvd_add_right ((pow_dvd_pow _ (by omega : 2 * b + 1 ≤ 3 * a)).trans h_loc_14487)] at h
    change ¬ _ ∣ weierstrass_invariant A B at h
    rw [hD] at h
    push Not at h
    exact ⟨h.1, by omega⟩
  have h_lt_426 : ¬ p < 5 := by omega
  have hA2 := hA 2 (by norm_num)
  have complex_derivative_eq := hA 3 (by norm_num)
  have matrix_differential_eq := hA 4 le_rfl
  have submodule_independence := hB 2 (by norm_num)
  have finite_module_eq := hB 3 (by norm_num)
  have finsupp_identity := hB 4 (by norm_num)
  have matrix_submodule_bound := hB 5 (by norm_num)
  have h_loc_13110 := hB 6 le_rfl
  have h_iff_41 : prime_pair_condition_2 p A B ↔
      (weierstrass_invariant A B = 0 ∨ 2 ≤ modular_pair_count p A B) ∧ (1 ≤ a → 2 ≤ b) := by
    simp only [prime_pair_condition_2, h_lt_426, false_or, hA1, submodule_independence, hD]
  have h_loc_10644 : prime_pair_condition p A B ↔ ¬ (4 ≤ a ∧ 6 ≤ b) := by
    simp only [prime_pair_condition, matrix_differential_eq, h_loc_13110]
  have h_loc_3113 : local_prime_count p A B =
      if weierstrass_invariant A B = 0 ∨ 1 ≤ modular_pair_count p A B then if 1 ≤ a then 2 else 1 else 0 := by
    simp only [local_prime_count, h_lt_426, hD1, hA1, ite_false]
  have h_exists_120 : ∀ e, (weierstrass_invariant A B ≠ 0 ∧ prime_pair_condition_2 p A B ∧ prime_pair_condition p A B ∧
      local_prime_bound_1 p A B + 2 = e) ↔ weierstrass_invariant A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ modular_pair_count p A B ∧ modular_pair_count p A B + 1 = e) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ modular_pair_count p A B = e)) := by
    intro e
    rw [h_iff_41, h_loc_10644, local_prime_bound_1, h_loc_3113]
    generalize modular_pair_count p A B = v at *
    generalize weierstrass_invariant A B = D at *
    split_ifs <;> omega
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · simp only [prop_indicator_eq_int_cast, ← Int.cast_add, ← Int.cast_neg, Int.cast_inj]
    simp only [prime_power_residue, prime_pair_condition_2, prime_pair_condition_1, prime_pow_dvd_pair, h_lt_426, false_or, one_ne_zero, ite_false,
      ite_true, pow_one, hA1, submodule_independence, hD]
    generalize modular_pair_count p A B = v at *
    generalize weierstrass_invariant A B = D at *
    split_ifs <;> omega
  · apply Int.cast_injective (α := ℝ)
    rw [prime_power_residue_eq_indicator le_rfl, h_exists_120, prop_indicator, Int.cast_zero]
    split_ifs with hc
    · revert hc hei_109
      generalize modular_pair_count p A B = v
      omega
    · rfl
  · rw [prime_power_residue_eq_indicator (by omega), h_exists_120]
    rcases (show k ≤ 8 ∨ 9 ≤ k by omega) with h_loc_4624 | h_lt_92
    · exact prime_power_divisibility_cases hA1 hA2 complex_derivative_eq matrix_differential_eq submodule_independence finite_module_eq finsupp_identity matrix_submodule_bound h_loc_13110 hD hei_109 h_mem_1661 h_le_1570
        ha4 h_loc_13604 hk h_loc_4624
    · exact pow_dvd_invariant_iff hA1 hA2 complex_derivative_eq finite_module_eq hD h_mem_1661 h_le_1570 h_lt_92

end Corollaries_1.ConductorCount_1
