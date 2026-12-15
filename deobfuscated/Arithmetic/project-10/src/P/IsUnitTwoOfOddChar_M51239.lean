module
public import P.PrimeCurveCondition_M60503

@[expose] public section

namespace Corollaries_1

open ConductorCount_1 WeierstrassCurve

section h_arg_6943

variable {R : Type*} [CommRing R] {q x y c : R} {i j k l m : ℕ}

private lemma pow_dvd_mul_of_le_add_1 (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (pow_add q m l ▸ mul_dvd_mul hx hy)

private lemma exact_pow_dvd_add (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    q ^ m ∣ x + y ∧ ¬ q ^ (m + 1) ∣ x + y :=
  ⟨dvd_add hx.1 ((pow_dvd_pow q m.le_succ).trans hy),
    fun h ↦ hx.2 (by simpa using dvd_sub h hy)⟩

private lemma not_dvd_add_of_dvd_right (hk : m < k) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ (m + 1) ∣ y) : ¬ q ^ k ∣ x + y :=
  fun h ↦ (exact_pow_dvd_add hx hy).2 ((pow_dvd_pow q hk).trans h)

private lemma exact_divisibility_unit_mul (hc : IsUnit c) :
    (q ^ m ∣ c * x ∧ ¬ q ^ (m + 1) ∣ c * x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [hc.dvd_mul_left, hc.dvd_mul_left]

private lemma exact_power_dvd_neg_iff :
    (q ^ m ∣ -x ∧ ¬ q ^ (m + 1) ∣ -x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [dvd_neg, dvd_neg]

variable (W : WeierstrassCurve R)

private lemma prime_pow_dvd_b_two (h₁ : q ^ i ∣ W.a₁) (h₂ : q ^ j ∣ W.a₂) (hi : k ≤ i + i) (hj : k ≤ j) :
    q ^ k ∣ W.b₂ := by
  rw [b₂, sq]
  exact dvd_add (pow_dvd_mul_of_le_add_1 hi h₁ h₁) (dvd_mul_of_dvd_right ((pow_dvd_pow q hj).trans h₂) 4)

private lemma pow_dvd_b_four (h₁ : q ^ i ∣ W.a₁) (h₃ : q ^ j ∣ W.a₃) (h₄ : q ^ l ∣ W.a₄)
    (hij : k ≤ i + j) (hl : k ≤ l) : q ^ k ∣ W.b₄ :=
  dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow q hl).trans h₄) 2) (pow_dvd_mul_of_le_add_1 hij h₁ h₃)

private lemma pow_dvd_b_six (h₃ : q ^ i ∣ W.a₃) (h₆ : q ^ j ∣ W.a₆) (hi : k ≤ i + i) (hj : k ≤ j) :
    q ^ k ∣ W.b₆ := by
  rw [b₆, sq]
  exact dvd_add (pow_dvd_mul_of_le_add_1 hi h₃ h₃) (dvd_mul_of_dvd_right ((pow_dvd_pow q hj).trans h₆) 4)

private lemma pow_dvd_b_eight (hu : IsUnit (4 : R)) (h₂ : q ^ i ∣ W.b₂) (h₆ : q ^ j ∣ W.b₆)
    (h₄ : q ^ l ∣ W.b₄) (hij : k ≤ i + j) (hl : k ≤ l + l) : q ^ k ∣ W.b₈ := by
  rw [← hu.dvd_mul_left, b_relation, sq]
  exact dvd_sub (pow_dvd_mul_of_le_add_1 hij h₂ h₆) (pow_dvd_mul_of_le_add_1 hl h₄ h₄)

private lemma exact_order_b_eight (hu : IsUnit (4 : R))
    (h : q ^ k ∣ W.b₂ * W.b₆ - W.b₄ ^ 2 ∧ ¬ q ^ (k + 1) ∣ W.b₂ * W.b₆ - W.b₄ ^ 2) :
    q ^ k ∣ W.b₈ ∧ ¬ q ^ (k + 1) ∣ W.b₈ := by
  rwa [← b_relation, exact_divisibility_unit_mul hu] at h

variable [IsDomain R]

private lemma pow_succ_dvd_mul_iff (hq : Prime q) : q ^ (m + 1) ∣ q ^ m * x ↔ q ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq.ne_zero)]

private lemma exact_prime_power_mul (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ k ∣ y ∧ ¬ q ^ (k + 1) ∣ y) :
    q ^ (m + k) ∣ x * y ∧ ¬ q ^ (m + k + 1) ∣ x * y := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  obtain ⟨⟨v, rfl⟩, wed_100⟩ := hy
  rw [pow_succ_dvd_mul_iff hq] at hu wed_100
  rw [show q ^ m * u * (q ^ k * v) = q ^ (m + k) * (u * v) by ring,
    pow_succ_dvd_mul_iff hq]
  exact ⟨dvd_mul_right _ _, fun h ↦ (hq.dvd_or_dvd h).elim hu wed_100⟩

private lemma exact_prime_power_cube (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) :
    q ^ (m + (m + m)) ∣ x * (x * x) ∧ ¬ q ^ (m + (m + m) + 1) ∣ x * (x * x) :=
  exact_prime_power_mul hq hx (exact_prime_power_mul hq hx hx)

end h_arg_6943

private lemma three_prime_in_three_adics : Prime ((3 : ℕ) : ℤ_[3]) := PadicInt.prime_p

private lemma is_unit_two_of_odd_char : IsUnit (2 : ℤ_[3]) := by
  have h : ¬ ((3 : ℕ) : ℤ) ∣ 2 := by norm_num
  have hu := PadicInt.isUnit_iff.2 <| le_antisymm (PadicInt.norm_le_one ((2 : ℤ) : ℤ_[3]))
    (not_lt.1 fun h' ↦ h ((PadicInt.norm_int_lt_one_iff_dvd 2).1 h'))
  simpa using hu

private lemma four_is_three_adic_unit : IsUnit (4 : ℤ_[3]) := by
  simpa [show (4 : ℤ_[3]) = 2 ^ 2 by norm_num] using is_unit_two_of_odd_char.pow 2

private lemma eight_three_adic_unit : IsUnit (8 : ℤ_[3]) := by
  simpa [show (8 : ℤ_[3]) = 2 ^ 3 by norm_num] using is_unit_two_of_odd_char.pow 3

private lemma three_sq_dvd_nine : ((3 : ℕ) : ℤ_[3]) ^ 2 ∣ 9 := ⟨1, by norm_num⟩

private lemma exact_order_twenty_seven :
    ((3 : ℕ) : ℤ_[3]) ^ 3 ∣ 27 ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ 27 := by
  rw [show (27 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 3 * 1 by norm_num,
    pow_succ_dvd_mul_iff three_prime_in_three_adics]
  exact ⟨dvd_mul_right _ _, three_prime_in_three_adics.not_dvd_one⟩

private lemma exact_order_neg_twenty_seven_sq {x : ℤ_[3]} {m : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x) :
    ((3 : ℕ) : ℤ_[3]) ^ (3 + (m + m)) ∣ -(27 * (x * x)) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + (m + m) + 1) ∣ -(27 * (x * x)) :=
  exact_power_dvd_neg_iff.2 <|
    exact_prime_power_mul three_prime_in_three_adics exact_order_twenty_seven (exact_prime_power_mul three_prime_in_three_adics hx hx)

private lemma exact_three_order_neg_eight_cube {x : ℤ_[3]} {m : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x) :
    ((3 : ℕ) : ℤ_[3]) ^ (m + (m + m)) ∣ -(8 * (x * (x * x))) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + (m + m) + 1) ∣ -(8 * (x * (x * x))) :=
  exact_power_dvd_neg_iff.2 <|
    (exact_divisibility_unit_mul eight_three_adic_unit).2 (exact_prime_power_cube three_prime_in_three_adics hx)

private lemma exact_order_neg_sq_mul {x y : ℤ_[3]} {m n : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ n ∣ y ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (n + 1) ∣ y) :
    ((3 : ℕ) : ℤ_[3]) ^ (m + m + n) ∣ -(x * x * y) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + m + n + 1) ∣ -(x * x * y) :=
  exact_power_dvd_neg_iff.2 <|
    exact_prime_power_mul three_prime_in_three_adics (exact_prime_power_mul three_prime_in_three_adics hx hx) hy

private lemma three_power_dvd_nine_mul {x y z : ℤ_[3]} {i j l k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ j ∣ y) (hz : ((3 : ℕ) : ℤ_[3]) ^ l ∣ z) (hk : k ≤ 2 + (i + j + l)) :
    ((3 : ℕ) : ℤ_[3]) ^ k ∣ 9 * (x * y * z) :=
  pow_dvd_mul_of_le_add_1 hk three_sq_dvd_nine
    (pow_dvd_mul_of_le_add_1 le_rfl (pow_dvd_mul_of_le_add_1 le_rfl hx hy) hz)

private lemma three_pow_dvd_neg_sq_mul {x y : ℤ_[3]} {i j k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ j ∣ y) (hk : k ≤ i + i + j) :
    ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(x * x * y) :=
  dvd_neg.2 (pow_dvd_mul_of_le_add_1 hk (pow_dvd_mul_of_le_add_1 le_rfl hx hx) hy)

private lemma three_pow_dvd_neg_eight_mul_cube {x : ℤ_[3]} {i k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hk : k ≤ i + (i + i)) : ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(8 * (x * (x * x))) :=
  dvd_neg.2 (dvd_mul_of_dvd_right (pow_dvd_mul_of_le_add_1 hk hx (pow_dvd_mul_of_le_add_1 le_rfl hx hx)) 8)

private lemma three_pow_dvd_neg_twenty_seven_mul_sq {x : ℤ_[3]} {i k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hk : k ≤ 3 + (i + i)) : ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(27 * (x * x)) :=
  dvd_neg.2 (pow_dvd_mul_of_le_add_1 hk exact_order_twenty_seven.1 (pow_dvd_mul_of_le_add_1 le_rfl hx hx))

section Discriminant

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

private lemma discriminant_expand_b_eight : W.Δ = -(W.b₂ * W.b₂ * W.b₈) +
    (-(8 * (W.b₄ * (W.b₄ * W.b₄))) + -(27 * (W.b₆ * W.b₆)) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

private lemma discriminant_expansion : W.Δ = -(8 * (W.b₄ * (W.b₄ * W.b₄))) +
    (-(W.b₂ * W.b₂ * W.b₈) + -(27 * (W.b₆ * W.b₆)) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

private lemma discriminant_expand_b_six : W.Δ = -(27 * (W.b₆ * W.b₆)) +
    (-(W.b₂ * W.b₂ * W.b₈) + -(8 * (W.b₄ * (W.b₄ * W.b₄))) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

end Discriminant

private lemma three_adic_curve_condition_twelve : prime_curve_condition_1 3 .h_arg_2413 12 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h_le_1383⟩
  have hb₂ := prime_pow_dvd_b_two W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have h_ne_zero_235 := pow_dvd_b_four W (k := 3) h₁ h₃ h₄ (by norm_num) le_rfl
  have h_loc_19943 : ((3 : ℕ) : ℤ_[3]) ^ 4 ∣ W.b₆ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (4 + 1) ∣ W.b₆ :=
    ⟨pow_dvd_b_six W h₃ h₆ (by norm_num) le_rfl, h_le_1383⟩
  by_cases h_le_5040 : ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ W.b₄
  · by_cases h₂' : ((3 : ℕ) : ℤ_[3]) ^ (2 + 1) ∣ W.b₂
    · have h_loc_24234 := pow_dvd_b_eight W (k := 7) four_is_three_adic_unit h₂' h_loc_19943.1 h_le_5040 (by norm_num) (by norm_num)
      rw [discriminant_expand_b_six]
      refine not_dvd_add_of_dvd_right (by norm_num) (exact_order_neg_twenty_seven_sq h_loc_19943)
        (dvd_add (dvd_add (three_pow_dvd_neg_sq_mul h₂' h_loc_24234 ?_) (three_pow_dvd_neg_eight_mul_cube h_le_5040 ?_))
          (three_power_dvd_nine_mul h₂' h_le_5040 h_loc_19943.1 ?_)) <;> norm_num
    · have h_loc_24234 : ((3 : ℕ) : ℤ_[3]) ^ (2 + 4) ∣ W.b₈ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (2 + 4 + 1) ∣ W.b₈ := by
        refine exact_order_b_eight W four_is_three_adic_unit ?_
        rw [sub_eq_add_neg, sq]
        exact exact_pow_dvd_add (exact_prime_power_mul three_prime_in_three_adics ⟨hb₂, h₂'⟩ h_loc_19943)
          (dvd_neg.2 (pow_dvd_mul_of_le_add_1 (by norm_num) h_le_5040 h_le_5040))
      rw [discriminant_expand_b_eight]
      refine not_dvd_add_of_dvd_right (by norm_num) (exact_order_neg_sq_mul ⟨hb₂, h₂'⟩ h_loc_24234)
        (dvd_add (dvd_add (three_pow_dvd_neg_eight_mul_cube h_le_5040 ?_) (three_pow_dvd_neg_twenty_seven_mul_sq h_loc_19943.1 ?_))
          (three_power_dvd_nine_mul hb₂ h_le_5040 h_loc_19943.1 ?_)) <;> norm_num
  · have h_loc_24234 := pow_dvd_b_eight W (k := 6) four_is_three_adic_unit hb₂ h_loc_19943.1 h_ne_zero_235 (by norm_num) (by norm_num)
    rw [discriminant_expansion]
    refine not_dvd_add_of_dvd_right (by norm_num) (exact_three_order_neg_eight_cube ⟨h_ne_zero_235, h_le_5040⟩)
      (dvd_add (dvd_add (three_pow_dvd_neg_sq_mul hb₂ h_loc_24234 ?_) (three_pow_dvd_neg_twenty_seven_mul_sq h_loc_19943.1 ?_))
        (three_power_dvd_nine_mul hb₂ h_ne_zero_235 h_loc_19943.1 ?_)) <;> norm_num

private lemma three_adic_curve_condition_thirteen : prime_curve_condition_1 3 .h_arg_3775 13 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h_le_5040⟩
  have hb₂ := prime_pow_dvd_b_two W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have h_ne_zero_235 : ((3 : ℕ) : ℤ_[3]) ^ 3 ∣ W.b₄ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ W.b₄ := by
    rw [b₄]
    exact exact_pow_dvd_add ((exact_divisibility_unit_mul is_unit_two_of_odd_char).2 ⟨h₄, h_le_5040⟩)
      (pow_dvd_mul_of_le_add_1 (by norm_num) h₁ h₃)
  have h_loc_19943 := pow_dvd_b_six W (k := 5) h₃ h₆ (by norm_num) le_rfl
  have h_loc_24234 := pow_dvd_b_eight W (k := 6) four_is_three_adic_unit hb₂ h_loc_19943 h_ne_zero_235.1 (by norm_num) (by norm_num)
  rw [discriminant_expansion]
  refine not_dvd_add_of_dvd_right (by norm_num) (exact_three_order_neg_eight_cube h_ne_zero_235)
    (dvd_add (dvd_add (three_pow_dvd_neg_sq_mul hb₂ h_loc_24234 ?_) (three_pow_dvd_neg_twenty_seven_mul_sq h_loc_19943 ?_))
      (three_power_dvd_nine_mul hb₂ h_ne_zero_235.1 h_loc_19943 ?_)) <;> norm_num

private lemma three_adic_curve_condition_fourteen : prime_curve_condition_1 3 .h_arg_14552 14 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h_le_1383⟩
  have hb₂ := prime_pow_dvd_b_two W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have h_ne_zero_235 := pow_dvd_b_four W (k := 4) h₁ h₃ h₄ (by norm_num) le_rfl
  have h_loc_19943 : ((3 : ℕ) : ℤ_[3]) ^ 5 ∣ W.b₆ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (5 + 1) ∣ W.b₆ := by
    rw [b₆, add_comm, sq]
    exact exact_pow_dvd_add ((exact_divisibility_unit_mul four_is_three_adic_unit).2 ⟨h₆, h_le_1383⟩)
      (pow_dvd_mul_of_le_add_1 (by norm_num) h₃ h₃)
  by_cases h₂' : ((3 : ℕ) : ℤ_[3]) ^ (2 + 1) ∣ W.b₂
  · have h_loc_24234 := pow_dvd_b_eight W (k := 8) four_is_three_adic_unit h₂' h_loc_19943.1 h_ne_zero_235 (by norm_num) (by norm_num)
    by_cases h_le_5040 : ((3 : ℕ) : ℤ_[3]) ^ (4 + 1) ∣ W.b₄
    · rw [discriminant_expand_b_six]
      refine not_dvd_add_of_dvd_right (by norm_num) (exact_order_neg_twenty_seven_sq h_loc_19943)
        (dvd_add (dvd_add (three_pow_dvd_neg_sq_mul h₂' h_loc_24234 ?_) (three_pow_dvd_neg_eight_mul_cube h_le_5040 ?_))
          (three_power_dvd_nine_mul h₂' h_le_5040 h_loc_19943.1 ?_)) <;> norm_num
    · rw [discriminant_expansion]
      refine not_dvd_add_of_dvd_right (by norm_num) (exact_three_order_neg_eight_cube ⟨h_ne_zero_235, h_le_5040⟩)
        (dvd_add (dvd_add (three_pow_dvd_neg_sq_mul h₂' h_loc_24234 ?_) (three_pow_dvd_neg_twenty_seven_mul_sq h_loc_19943.1 ?_))
          (three_power_dvd_nine_mul h₂' h_ne_zero_235 h_loc_19943.1 ?_)) <;> norm_num
  · have h_loc_24234 : ((3 : ℕ) : ℤ_[3]) ^ (2 + 5) ∣ W.b₈ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (2 + 5 + 1) ∣ W.b₈ := by
      refine exact_order_b_eight W four_is_three_adic_unit ?_
      rw [sub_eq_add_neg, sq]
      exact exact_pow_dvd_add (exact_prime_power_mul three_prime_in_three_adics ⟨hb₂, h₂'⟩ h_loc_19943)
        (dvd_neg.2 (pow_dvd_mul_of_le_add_1 (by norm_num) h_ne_zero_235 h_ne_zero_235))
    rw [discriminant_expand_b_eight]
    refine not_dvd_add_of_dvd_right (by norm_num) (exact_order_neg_sq_mul ⟨hb₂, h₂'⟩ h_loc_24234)
      (dvd_add (dvd_add (three_pow_dvd_neg_eight_mul_cube h_ne_zero_235 ?_) (three_pow_dvd_neg_twenty_seven_mul_sq h_loc_19943.1 ?_))
        (three_power_dvd_nine_mul hb₂ h_ne_zero_235 h_loc_19943.1 ?_)) <;> norm_num

theorem three_adic_curve_bound : prime_curve_reduction_condition :=
  ⟨three_adic_curve_condition_twelve, three_adic_curve_condition_thirteen, three_adic_curve_condition_fourteen⟩

end Corollaries_1
