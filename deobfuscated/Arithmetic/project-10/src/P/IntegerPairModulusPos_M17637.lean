module

public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

private theorem integer_pair_modulus_pos (A B : ℤ) : 0 < integer_pair_modulus A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

private theorem prime_pair_product_pos (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) :
    0 < integer_pair_bound_1 f A B := by
  have := integer_pair_modulus_pos A B
  unfold integer_pair_bound_1
  positivity

private theorem le_div_mul_iff_of_pos {d N X : ℝ} (hd : 0 < d) (hN : 0 < N) :
    d ≤ d / N * X ↔ N ≤ X := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hN, mul_le_mul_iff_right₀ hd]

private theorem abs_prime_pair_weight_le_one (hB : factorization_product_bounds) (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ)
    (A B : ℤ) : |normalized_count f X n A B| ≤ 1 := by
  have hs : |(integer_pair_expression n A B : ℝ)| ≤ 1 := by exact_mod_cast (hB f n A B).1
  have hi : |prop_indicator (((|weierstrass_invariant A B| : ℤ) : ℝ) ≤ counting_estimate f n A B * X)| ≤ 1 := by
    unfold prop_indicator; split_ifs <;> simp
  rw [normalized_count, abs_mul]
  simpa using mul_le_mul hs hi (abs_nonneg _) zero_le_one

theorem prime_pair_weight_bound : prime_pair_weight_condition := by
  intro hId h_loc_21789 h_le_2249 f X Y hY A B hD
  set M := 36 * (weierstrass_invariant A B).natAbs ^ 3
  set T := M.divisors.filter fun n => ¬ n ≤ ⌊Y⌋₊
  have hM : M ≠ 0 := by simp [M, hD]
  have hd : (0 : ℝ) < ((|weierstrass_invariant A B| : ℤ) : ℝ) := by exact_mod_cast abs_pos.2 hD
  have hN : (0 : ℝ) < integer_pair_bound_1 f A B := by exact_mod_cast prime_pair_product_pos f A B
  have h_loc_12449 : ∑ n ∈ M.divisors, normalized_count f X n A B =
      prop_indicator (szpiro_pair_condition A B ∧ (integer_pair_bound_1 f A B : ℝ) ≤ X) := by
    refine (hId f A B hD fun v => prop_indicator (((|weierstrass_invariant A B| : ℤ) : ℝ) ≤ v * X)).trans ?_
    rw [le_div_mul_iff_of_pos hd hN]
    by_cases hR : szpiro_pair_condition A B <;> by_cases hX : (integer_pair_bound_1 f A B : ℝ) ≤ X <;>
      simp [prop_indicator, hR, hX]
  have h_loc_22376 : ∑ n ∈ M.divisors.filter (· ≤ ⌊Y⌋₊), normalized_count f X n A B =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, normalized_count f X n A B := by
    refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
    · obtain ⟨hn, h_loc_24771⟩ := Finset.mem_filter.1 hn
      exact Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hn, h_loc_24771⟩
    · obtain ⟨hn1, h_loc_24771⟩ := Finset.mem_Icc.1 hn
      have hs : integer_pair_expression n A B = 0 := by
        by_contra hs
        exact hn' (Finset.mem_filter.2
          ⟨Nat.mem_divisors.2 ⟨(h_loc_21789 A B hD).1 n hn1 hs, hM⟩, h_loc_24771⟩)
      simp [normalized_count, hs]
  rw [← h_loc_12449, ← h_loc_22376, ← Finset.sum_filter_add_sum_filter_not M.divisors (· ≤ ⌊Y⌋₊),
    add_sub_cancel_left]
  by_cases htail : prime_counting_bound_1 f X Y A B
  ·
    have h1 : prop_indicator (prime_counting_bound_1 f X Y A B) = 1 := by simp [prop_indicator, htail]
    rw [h1, one_mul,
      ← Finset.sum_filter_of_ne (p := fun n => integer_pair_expression n A B ≠ 0) fun n _ h hs => h (by
        simp [normalized_count, hs])]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun n _ => abs_prime_pair_weight_le_one h_le_2249 f X n A B).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (T.filter fun n => integer_pair_expression n A B ≠ 0).card ≤
        (M.divisors.filter fun n => integer_pair_expression n A B ≠ 0).card :=
      Finset.card_le_card fun n hn => by
        simp only [T, Finset.mem_filter] at hn ⊢
        exact ⟨hn.1.1, hn.2⟩
    exact_mod_cast hcard.trans (h_loc_21789 A B hD).2
  ·
    rw [Finset.sum_eq_zero fun n hn => ?_]
    · simp [prop_indicator, htail]
    obtain ⟨-, h_loc_24771⟩ := Finset.mem_filter.1 hn
    have h_loc_13118 : Y < n := (Nat.floor_lt (by linarith)).1 (not_le.1 h_loc_24771)
    by_cases hs : integer_pair_expression n A B = 0
    · simp [normalized_count, hs]
    · have hle : ¬ ((|weierstrass_invariant A B| : ℤ) : ℝ) ≤ counting_estimate f n A B * X := fun h =>
        htail ⟨hD, n, h_loc_13118, hs, h⟩
      simp only [normalized_count, prop_indicator, hle, ↓reduceIte, mul_zero]

end Corollaries_1.ConductorCount_1
