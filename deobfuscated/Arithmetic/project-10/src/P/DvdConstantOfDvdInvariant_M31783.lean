module
public import P.ShortWeierstrassCurve_M17592

public section

namespace Corollaries_1

open WithZero

variable {p : ℕ} [Fact p.Prime]

private lemma padic_valuation_eq_exp_neg {x : ℚ} (hx : x ≠ 0) :
    Rat.padicValuation p x = exp (-padicValRat p x) := by
  simp [Rat.padicValuation, hx]

private lemma padic_valuation_le_one_iff (x : ℚ) :
    Rat.padicValuation p x ≤ 1 ↔ rational_prime_condition_2 p x := by
  unfold rational_prime_condition_2
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [padic_valuation_eq_exp_neg hx, ← exp_zero, exp_le_exp]
    omega

private lemma padic_valuation_lt_one_iff (x : ℚ) :
    Rat.padicValuation p x < 1 ↔ rational_prime_condition p x := by
  unfold rational_prime_condition
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [padic_valuation_eq_exp_neg hx, ← exp_zero, exp_lt_exp]
    simp only [hx, false_or]
    omega

private lemma padic_valuation_int_cast {m : ℤ} (hm : m ≠ 0) :
    Rat.padicValuation p (m : ℚ) = exp (-(padicValInt p m : ℤ)) := by
  rw [padic_valuation_eq_exp_neg (by exact_mod_cast hm), padicValRat.of_int]

private lemma padic_valuation_le_iff_pow_dvd (m : ℤ) (k : ℕ) :
    Rat.padicValuation p (m : ℚ) ≤ exp (-(k : ℤ)) ↔ (p : ℤ) ^ k ∣ m := by
  rw [padicValInt_dvd_iff]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [padic_valuation_int_cast hm, exp_le_exp]
    simp only [hm, false_or]
    omega

private lemma padic_valuation_int_le_one (m : ℤ) : Rat.padicValuation p (m : ℚ) ≤ 1 := by
  rw [Rat.padicValuation_cast]
  exact Int.padicValuation_le_one p m

private lemma padic_valuation_lt_one_iff_dvd (m : ℤ) :
    Rat.padicValuation p (m : ℚ) < 1 ↔ (p : ℤ) ∣ m := by
  rw [Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]

private lemma padic_valuation_int_of_not_dvd {m : ℤ} (h : ¬ (p : ℤ) ∣ m) :
    Rat.padicValuation p (m : ℚ) = 1 := by
  rw [Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
  exact h

private lemma padic_valuation_two (five_le_prime_1 : 5 ≤ p) : Rat.padicValuation p 2 = 1 := by
  have h2 : (2 : ℚ) = ((2 : ℤ) : ℚ) := by norm_num
  rw [h2]
  refine padic_valuation_int_of_not_dvd fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma padic_valuation_three (five_le_prime_1 : 5 ≤ p) : Rat.padicValuation p 3 = 1 := by
  have h3 : (3 : ℚ) = ((3 : ℤ) : ℚ) := by norm_num
  rw [h3]
  refine padic_valuation_int_of_not_dvd fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma prime_condition_iff_singular_reduction {A B : ℤ} (P : weierstrass_model A B) :
    affine_point_prime_condition p P ↔
      reduces_to_singular_point (Rat.padicValuation p) (A := (A : ℚ)) (B := (B : ℚ)) P := by
  cases P with
  | zero => exact Iff.rfl
  | some x y h =>
    show rational_prime_condition_2 p x ∧ rational_prime_condition p y ∧ rational_prime_condition p (3 * x ^ 2 + A) ↔
      Rat.padicValuation p x ≤ 1 ∧ Rat.padicValuation p y < 1 ∧
        Rat.padicValuation p (3 * x ^ 2 + A) < 1
    rw [padic_valuation_le_one_iff, padic_valuation_lt_one_iff,
      padic_valuation_lt_one_iff]

private lemma dvd_constant_of_dvd_invariant {A B : ℤ} (five_le_prime_1 : 5 ≤ p) (h_loc_2611 : (p : ℤ) ∣ weierstrass_invariant A B)
    (h_mem_2162 : (p : ℤ) ∣ A) : (p : ℤ) ∣ B := by
  have h_loc_22801 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have h := dvd_sub h_loc_2611 (dvd_mul_of_dvd_right (dvd_pow h_mem_2162 three_ne_zero) 4)
  rw [show weierstrass_invariant A B - 4 * A ^ 3 = 3 ^ 3 * B ^ 2 by unfold weierstrass_invariant; ring] at h
  rcases h_loc_22801.dvd_or_dvd h with h | h
  · have := Int.le_of_dvd (by norm_num) (h_loc_22801.dvd_of_dvd_pow h)
    omega
  · exact h_loc_22801.dvd_of_dvd_pow h

theorem weierstrass_prime_valuation_criterion : weierstrass_local_valuation_condition := by
  intro h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ p hp five_le_prime_1 P Q hP hQ
    have : Fact p.Prime := ⟨hp⟩
    rw [prime_condition_iff_singular_reduction] at hP hQ ⊢
    exact h0 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (padic_valuation_two five_le_prime_1)
      (padic_valuation_three five_le_prime_1) (padic_valuation_int_le_one A)
      (padic_valuation_int_le_one B) P Q hP hQ
  · intro A B hD p hp five_le_prime_1 _ h_mem_2162 P
    have : Fact p.Prime := ⟨hp⟩
    rw [prime_condition_iff_singular_reduction]
    refine h1 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (padic_valuation_two five_le_prime_1)
      (padic_valuation_three five_le_prime_1) (padic_valuation_int_of_not_dvd h_mem_2162)
      (padic_valuation_int_le_one B) (padicValInt p (weierstrass_invariant A B)) ?_ P
    have hcast : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = ((weierstrass_invariant A B : ℤ) : ℚ) := by
      simp [weierstrass_invariant]
    rw [hcast, padic_valuation_int_cast hD]
  · intro A B _ p hp five_le_prime_1 h_loc_2611 h_mem_2162 h_loc_10644 P
    have : Fact p.Prime := ⟨hp⟩
    rw [prime_condition_iff_singular_reduction]
    refine h2 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (padic_valuation_two five_le_prime_1)
      (padic_valuation_three five_le_prime_1) ((padic_valuation_lt_one_iff_dvd A).2 h_mem_2162)
      ((padic_valuation_lt_one_iff_dvd B).2 (dvd_constant_of_dvd_invariant five_le_prime_1 h_loc_2611 h_mem_2162)) ?_ P
    rintro ⟨matrix_differential_eq, h_loc_13110⟩
    exact h_loc_10644 ⟨(padic_valuation_le_iff_pow_dvd A 4).1 matrix_differential_eq,
      (padic_valuation_le_iff_pow_dvd B 6).1 h_loc_13110⟩

end Corollaries_1
