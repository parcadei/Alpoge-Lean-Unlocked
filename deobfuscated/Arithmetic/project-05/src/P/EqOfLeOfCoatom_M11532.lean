module
public import P.PowTwoPrimeLogCutoffBound_M92472

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 w_arith.FiniteIndexFilters

namespace fibonacci_bound_of_prime_nondivisibility

private lemma eq_of_le_of_coatom {p n n' : ℕ} (hn : 1 ≤ n) (h : prime_residue_condition_16 p n)
    (h' : prime_residue_condition_16 p n') (hle : n ≤ n') : n = n' := by
  by_contra eva_108
  exact h'.2.2.2 n hn (lt_of_le_of_ne hle eva_108) h.2.1

private lemma fib_prime_index_unique {p n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (h : prime_residue_condition_16 p n) (h' : prime_residue_condition_16 p n') : n = n' := by
  rcases le_total n n' with hle | hle
  · exact eq_of_le_of_coatom hn h h' hle
  · exact (eq_of_le_of_coatom hn' h' h hle).symm

private lemma golden_ratio_bounds : 1 < (1 + Real.sqrt 5) / 2 ∧ (1 + Real.sqrt 5) / 2 ≤ 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma log_golden_ratio_bounds :
    0 < Real.log ((1 + Real.sqrt 5) / 2) ∧ Real.log ((1 + Real.sqrt 5) / 2) ≤ 1 := by
  obtain ⟨h1, h2⟩ := golden_ratio_bounds
  refine ⟨Real.log_pos h1, ?_⟩
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + Real.sqrt 5) / 2)
  linarith

private lemma card_fib_prime_indices_le {X N : ℕ}
    (hW : ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → prime_residue_condition_16 p n →
      ¬ p ^ 2 ∣ Nat.fib (prime_cutoff p))
    (hG : prime_residue_condition) (hN : ((1 + Real.sqrt 5) / 2) ^ N ≤ (X : ℝ)) :
    {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ prime_residue_condition_16 p n}.ncard ≤
      {p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (prime_cutoff p)}.ncard := by
  classical
  let f : ℕ → ℕ := fun n =>
    if h : ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ prime_residue_condition_16 p n then h.choose else 0
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ ((Set.finite_Iic X).subset fun p hp => hp.1)
  · rintro n ⟨hn1, hnN, hex⟩
    have hf : f n = hex.choose := dite_eq_left hex
    obtain ⟨hp2, five_le_prime_1, hpe⟩ := hex.choose_spec
    rw [hf]
    refine ⟨?_, hpe.1, five_le_prime_1, hW _ _ hp2 five_le_prime_1 hpe⟩
    have hle : hex.choose ≤ Nat.fib n := Nat.le_of_dvd (Nat.fib_pos.mpr hn1) hpe.2.1
    have hlo_133 : (Nat.fib n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n := (hG n hn1).2
    have ten_101 : ((1 + Real.sqrt 5) / 2) ^ n ≤ ((1 + Real.sqrt 5) / 2) ^ N :=
      pow_le_pow_right₀ golden_ratio_bounds.1.le hnN
    have hcast : (hex.choose : ℝ) ≤ Nat.fib n := by exact_mod_cast hle
    exact_mod_cast (show (hex.choose : ℝ) ≤ X by linarith)
  · rintro n ⟨hn1, -, hex⟩ n' ⟨h_loc_6540, -, hex'⟩ heq
    have hf : f n = hex.choose := dite_eq_left hex
    have hf' : f n' = hex'.choose := dite_eq_left hex'
    have hpe := hex.choose_spec.2.2
    have h_loc_8524 := hex'.choose_spec.2.2
    rw [hf, hf'] at heq
    rw [heq] at hpe
    exact fib_prime_index_unique hn1 h_loc_6540 hpe h_loc_8524

end fibonacci_bound_of_prime_nondivisibility

open fibonacci_bound_of_prime_nondivisibility in
theorem fib_bound_of_nondivisibility : fibonacci_bound_of_prime_nondivisibility := by
  intro N₀ h_loc_18314 hW hG X hX
  obtain ⟨hφ1, hφ2⟩ := golden_ratio_bounds
  obtain ⟨exh_100, h_loc_12726⟩ := log_golden_ratio_bounds
  have h_loc_24704 : (2 : ℝ) ^ (N₀ + 2) ≤ X := by exact_mod_cast hX
  have h_lt_565 : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) h_loc_24704
  have hX1 : (1 : ℝ) ≤ X := le_trans (one_le_pow₀ (by norm_num)) h_loc_24704
  have h_le_3053 : 0 ≤ Real.log X := Real.log_nonneg hX1
  set L := Real.log X / Real.log ((1 + Real.sqrt 5) / 2) with hL
  have h_loc_6471 : ((N₀ + 2 : ℕ) : ℝ) ≤ L := by
    rw [hL, le_div_iff₀ exh_100, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    calc ((1 + Real.sqrt 5) / 2) ^ (N₀ + 2) ≤ 2 ^ (N₀ + 2) :=
          pow_le_pow_left₀ (by linarith) hφ2 _
      _ ≤ X := h_loc_24704
  push_cast at h_loc_6471
  have h_loc_8655 : Real.log X ≤ L := by
    rw [hL, le_div_iff₀ exh_100]
    nlinarith
  have h_loc_4797 : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
  have h_loc_21568 : L < ⌊L⌋₊ + 1 := Nat.lt_floor_add_one L
  have hN₀ : N₀ ≤ ⌊L⌋₊ := by
    have : (N₀ : ℝ) < ⌊L⌋₊ := by linarith
    exact_mod_cast this.le
  have h_loc_4097 : ((1 + Real.sqrt 5) / 2) ^ ⌊L⌋₊ ≤ (X : ℝ) := by
    have h1 : (⌊L⌋₊ : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) ≤ Real.log X :=
      (le_div_iff₀ exh_100).mp h_loc_4797
    rw [← Real.log_pow] at h1
    exact (Real.log_le_log_iff (by positivity) h_lt_565).mp h1
  have hle : ({n : ℕ | 1 ≤ n ∧ n ≤ ⌊L⌋₊ ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ prime_residue_condition_16 p n}.ncard : ℝ)
      ≤ ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (prime_cutoff p)}.ncard : ℝ) := by
    exact_mod_cast card_fib_prime_indices_le hW hG h_loc_4097
  have hc := h_loc_18314 _ hN₀
  push_cast
  linarith

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
