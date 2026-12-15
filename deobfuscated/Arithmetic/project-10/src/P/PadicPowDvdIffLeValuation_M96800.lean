module
public import P.PadicCurveRelation_M58766

public section

namespace Corollaries_1.ConductorCount_1

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma padic_pow_dvd_iff_le_valuation {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma valuation_eq_of_exact_prime_power {x : ℤ_[p]} {k : ℕ} (h : (p : ℤ_[p]) ^ k ∣ x)
    (h' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x) : x.valuation = k := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h' (dvd_zero _)
  rw [padic_pow_dvd_iff_le_valuation hx] at h h'
  omega

private lemma is_unit_cast_prime_power {c : ℤ_[p]} (h : ¬ (p : ℤ_[p]) ∣ c) : IsUnit c := by
  by_contra hc
  exact h ((PadicInt.norm_lt_one_iff_dvd c).mp (PadicInt.not_isUnit_iff.mp hc))

private lemma is_unit_two_pow_mul_three_pow (hp : 5 ≤ p) (a b : ℕ) :
    IsUnit ((2 : ℤ_[p]) ^ a * 3 ^ b) := by
  refine is_unit_cast_prime_power fun h => ?_
  have h' : (p : ℤ_[p]) ^ 1 ∣ ((2 ^ a * 3 ^ b : ℤ) : ℤ_[p]) := by simpa using h
  rw [PadicInt.pow_p_dvd_int_iff, pow_one] at h'
  have hpr : p.Prime := Fact.out
  have hdvd : p ∣ 2 ^ a * 3 ^ b := by exact_mod_cast h'
  rcases hpr.dvd_mul.mp hdvd with h₂ | h₃
  · have := Nat.le_of_dvd two_pos (hpr.dvd_of_dvd_pow h₂)
    omega
  · have := Nat.le_of_dvd three_pos (hpr.dvd_of_dvd_pow h₃)
    omega

private lemma two_three_product_is_unit (hp : 5 ≤ p) {c : ℤ_[p]} (a b : ℕ) (h : c = 2 ^ a * 3 ^ b) :
    IsUnit c :=
  h ▸ is_unit_two_pow_mul_three_pow hp a b

private lemma prime_pow_add_dvd_mul {x y : ℤ_[p]} {a b : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x)
    (hy : (p : ℤ_[p]) ^ b ∣ y) : (p : ℤ_[p]) ^ (a + b) ∣ x * y :=
  pow_add (p : ℤ_[p]) a b ▸ mul_dvd_mul hx hy

private lemma pow_mul_dvd_pow {x : ℤ_[p]} {a : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (m : ℕ) :
    (p : ℤ_[p]) ^ (m * a) ∣ x ^ m := by
  rw [mul_comm, pow_mul]
  exact pow_dvd_pow_of_dvd hx m

private lemma padic_pow_dvd_of_le {x : ℤ_[p]} {a n : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (hn : n ≤ a) :
    (p : ℤ_[p]) ^ n ∣ x :=
  (pow_dvd_pow _ hn).trans hx

private lemma not_dvd_add_of_dvd_right {x y : ℤ_[p]} {n : ℕ} (hx : ¬ (p : ℤ_[p]) ^ n ∣ x)
    (hy : (p : ℤ_[p]) ^ n ∣ y) : ¬ (p : ℤ_[p]) ^ n ∣ x + y :=
  fun h => hx ((dvd_add_left hy).mp h)

private lemma valuation_add_of_pow_dvd {x y : ℤ_[p]} {k : ℕ} (hx : (p : ℤ_[p]) ^ k ∣ x)
    (hx' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x) (hy : (p : ℤ_[p]) ^ (k + 1) ∣ y) :
    (x + y).valuation = k :=
  valuation_eq_of_exact_prime_power (dvd_add hx (padic_pow_dvd_of_le hy k.le_succ)) (not_dvd_add_of_dvd_right hx' hy)

private lemma exact_dvd_unit_mul_pow {b c : ℤ_[p]} {j : ℕ} (hc : IsUnit c)
    (hb : (p : ℤ_[p]) ^ j ∣ b) (hb' : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ b) (m : ℕ) :
    (p : ℤ_[p]) ^ (m * j) ∣ c * b ^ m ∧ ¬ (p : ℤ_[p]) ^ (m * j + 1) ∣ c * b ^ m := by
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
    rintro rfl
    exact hb' (dvd_zero _)
  refine ⟨dvd_mul_of_dvd_right (pow_mul_dvd_pow hb m) c, ?_⟩
  rw [hc.dvd_mul_left, padic_pow_dvd_iff_le_valuation (pow_ne_zero m analytic_polynomial_condition_of_special_linear), PadicInt.valuation_pow,
    valuation_eq_of_exact_prime_power hb hb']
  omega

section analytic_regularity_hypothesis_2

variable {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ n : ℕ}

private lemma prime_pow_dvd_b_two (h : HasCoefficientOrders_1 W i₁ i₂ i₃ i₄ i₆) (h₁ : n ≤ 2 * i₁)
    (h₂ : n ≤ i₂) : (p : ℤ_[p]) ^ n ∣ W.b₂ := by
  obtain ⟨ha₁, ha₂, -, -, -⟩ := h
  rw [b₂]
  exact dvd_add (padic_pow_dvd_of_le (pow_mul_dvd_pow ha₁ 2) h₁)
    (dvd_mul_of_dvd_right (padic_pow_dvd_of_le ha₂ h₂) 4)

private lemma pow_dvd_b_four (h : HasCoefficientOrders_1 W i₁ i₂ i₃ i₄ i₆) (h₄ : n ≤ i₄)
    (h₁₃ : n ≤ i₁ + i₃) : (p : ℤ_[p]) ^ n ∣ W.b₄ := by
  obtain ⟨ha₁, -, ha₃, h_loc_8915, -⟩ := h
  rw [b₄]
  exact dvd_add (dvd_mul_of_dvd_right (padic_pow_dvd_of_le h_loc_8915 h₄) 2)
    (padic_pow_dvd_of_le (prime_pow_add_dvd_mul ha₁ ha₃) h₁₃)

private lemma pow_dvd_b_six (h : HasCoefficientOrders_1 W i₁ i₂ i₃ i₄ i₆) (h₃ : n ≤ 2 * i₃)
    (h₆ : n ≤ i₆) : (p : ℤ_[p]) ^ n ∣ W.b₆ := by
  obtain ⟨-, -, ha₃, -, h_ne_zero_923⟩ := h
  rw [b₆]
  exact dvd_add (padic_pow_dvd_of_le (pow_mul_dvd_pow ha₃ 2) h₃)
    (dvd_mul_of_dvd_right (padic_pow_dvd_of_le h_ne_zero_923 h₆) 4)

private lemma pow_dvd_b_eight (h : HasCoefficientOrders_1 W i₁ i₂ i₃ i₄ i₆) (h_arg_13387 : n ≤ 2 * i₁ + i₆)
    (h_arg_4832 : n ≤ i₂ + i₆) (h_arg_4122 : n ≤ i₁ + i₃ + i₄) (h₂₃ : n ≤ i₂ + 2 * i₃) (h₄ : n ≤ 2 * i₄) :
    (p : ℤ_[p]) ^ n ∣ W.b₈ := by
  obtain ⟨ha₁, ha₂, ha₃, h_loc_8915, h_ne_zero_923⟩ := h
  rw [b₈, mul_assoc 4]
  refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
  · exact padic_pow_dvd_of_le (prime_pow_add_dvd_mul (pow_mul_dvd_pow ha₁ 2) h_ne_zero_923) h_arg_13387
  · exact dvd_mul_of_dvd_right (padic_pow_dvd_of_le (prime_pow_add_dvd_mul ha₂ h_ne_zero_923) h_arg_4832) 4
  · exact padic_pow_dvd_of_le (prime_pow_add_dvd_mul (prime_pow_add_dvd_mul ha₁ ha₃) h_loc_8915) h_arg_4122
  · exact padic_pow_dvd_of_le (prime_pow_add_dvd_mul ha₂ (pow_mul_dvd_pow ha₃ 2)) h₂₃
  · exact padic_pow_dvd_of_le (pow_mul_dvd_pow h_loc_8915 2) h₄

private lemma prime_dvd_c_four {e f : ℕ} (h₂ : (p : ℤ_[p]) ^ (e + 1) ∣ W.b₂)
    (h₄ : (p : ℤ_[p]) ^ (f + 1) ∣ W.b₄) : (p : ℤ_[p]) ∣ W.c₄ := by
  rw [c₄]
  exact dvd_sub (dvd_pow ((dvd_pow_self _ e.succ_ne_zero).trans h₂) two_ne_zero)
    (dvd_mul_of_dvd_right ((dvd_pow_self _ f.succ_ne_zero).trans h₄) 24)

private lemma HasCuspAtOrigin_1.coefficient_orders_of_cusp (h : HasCuspAtOrigin_1 W) :
    HasCoefficientOrders_1 W 0 0 1 1 1 := by
  obtain ⟨h₃, h₄, h₆, -⟩ := h
  simp only [HasCoefficientOrders_1, pow_zero, one_dvd, pow_one, true_and]
  exact ⟨h₃, h₄, h₆⟩

end analytic_regularity_hypothesis_2

section Discriminant

variable {W : WeierstrassCurve ℤ_[p]}

private lemma discriminant_divisibility_of_b_six_order (hp : 5 ≤ p) {j e₂ e₄ e₈ : ℕ} (h₂ : (p : ℤ_[p]) ^ e₂ ∣ W.b₂)
    (h₄ : (p : ℤ_[p]) ^ e₄ ∣ W.b₄) (h₈ : (p : ℤ_[p]) ^ e₈ ∣ W.b₈)
    (h₆ : (p : ℤ_[p]) ^ j ∣ W.b₆) (h_le_1383 : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ W.b₆)
    (h_loc_22366 : 2 * j + 1 ≤ 2 * e₂ + e₈) (h_loc_17121 : 2 * j + 1 ≤ 3 * e₄) (h₂₄ : 2 * j + 1 ≤ e₂ + e₄ + j) :
    W.Δ.valuation = 2 * j := by
  have hu : IsUnit (-27 : ℤ_[p]) := (two_three_product_is_unit hp 0 3 (by norm_num)).neg
  obtain ⟨hx, hx'⟩ := exact_dvd_unit_mul_pow hu h₆ h_le_1383 2
  have hΔ : W.Δ = -27 * W.b₆ ^ 2 +
      (9 * (W.b₂ * W.b₄ * W.b₆) - W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3) := by
    rw [Δ]
    ring
  rw [hΔ]
  refine valuation_add_of_pow_dvd hx hx' (dvd_sub (dvd_sub ?_ ?_) ?_)
  · exact dvd_mul_of_dvd_right (padic_pow_dvd_of_le (prime_pow_add_dvd_mul (prime_pow_add_dvd_mul h₂ h₄) h₆) h₂₄) 9
  · exact padic_pow_dvd_of_le (prime_pow_add_dvd_mul (pow_mul_dvd_pow h₂ 2) h₈) h_loc_22366
  · exact dvd_mul_of_dvd_right (padic_pow_dvd_of_le (pow_mul_dvd_pow h₄ 3) h_loc_17121) 8

private lemma discriminant_valuation_of_b_four (hp : 5 ≤ p) {j e₂ e₆ e₈ : ℕ} (h₂ : (p : ℤ_[p]) ^ e₂ ∣ W.b₂)
    (h₆ : (p : ℤ_[p]) ^ e₆ ∣ W.b₆) (h₈ : (p : ℤ_[p]) ^ e₈ ∣ W.b₈)
    (h₄ : (p : ℤ_[p]) ^ j ∣ W.b₄) (h_le_5040 : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ W.b₄)
    (h_loc_22366 : 3 * j + 1 ≤ 2 * e₂ + e₈) (h_loc_4427 : 3 * j + 1 ≤ 2 * e₆) (h_arg_4832 : 3 * j + 1 ≤ e₂ + j + e₆) :
    W.Δ.valuation = 3 * j := by
  have hu : IsUnit (-8 : ℤ_[p]) := (two_three_product_is_unit hp 3 0 (by norm_num)).neg
  obtain ⟨hx, hx'⟩ := exact_dvd_unit_mul_pow hu h₄ h_le_5040 3
  have hΔ : W.Δ = -8 * W.b₄ ^ 3 +
      (9 * (W.b₂ * W.b₄ * W.b₆) - W.b₂ ^ 2 * W.b₈ - 27 * W.b₆ ^ 2) := by
    rw [Δ]
    ring
  rw [hΔ]
  refine valuation_add_of_pow_dvd hx hx' (dvd_sub (dvd_sub ?_ ?_) ?_)
  · exact dvd_mul_of_dvd_right (padic_pow_dvd_of_le (prime_pow_add_dvd_mul (prime_pow_add_dvd_mul h₂ h₄) h₆) h_arg_4832) 9
  · exact padic_pow_dvd_of_le (prime_pow_add_dvd_mul (pow_mul_dvd_pow h₂ 2) h₈) h_loc_22366
  · exact dvd_mul_of_dvd_right (padic_pow_dvd_of_le (pow_mul_dvd_pow h₆ 2) h_loc_4427) 27

end Discriminant

private lemma padic_sq_dvd_of_cube_dvd_sq {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ 3 ∣ x ^ 2) :
    (p : ℤ_[p]) ^ 2 ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  rw [padic_pow_dvd_iff_le_valuation (pow_ne_zero 2 hx), PadicInt.valuation_pow] at h
  rw [padic_pow_dvd_iff_le_valuation hx]
  omega

section Symbols

variable {W : WeierstrassCurve ℤ_[p]}

private lemma invariants_of_type_ii (hp : 5 ≤ p) (hW : has_reduction_type W .h_arg_11857) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 2 := by
  obtain ⟨hc, h_ne_zero_923⟩ := hW
  have h := hc.coefficient_orders_of_cusp
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have h_ne_zero_235 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := pow_dvd_b_four h (by norm_num) (by norm_num)
  have h_loc_19943 : (p : ℤ_[p]) ^ 1 ∣ W.b₆ := pow_dvd_b_six h (by norm_num) (by norm_num)
  have h_loc_24234 : (p : ℤ_[p]) ^ 1 ∣ W.b₈ :=
    pow_dvd_b_eight h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_loc_15108 : ¬ (p : ℤ_[p]) ^ 2 ∣ W.b₆ := by
    rw [b₆, add_comm]
    refine not_dvd_add_of_dvd_right ?_ (pow_mul_dvd_pow h.2.2.1 2)
    rwa [(two_three_product_is_unit hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left]
  exact ⟨prime_dvd_c_four hb₂ h_ne_zero_235, discriminant_divisibility_of_b_six_order hp (j := 1) hb₂ h_ne_zero_235 h_loc_24234 h_loc_19943 h_loc_15108
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma invariants_of_type_iii (hp : 5 ≤ p) (hW : has_reduction_type W .h_arg_12436) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 3 := by
  obtain ⟨hc, h_ne_zero_923, h_arg_10917⟩ := hW
  obtain ⟨ha₁, ha₂, ha₃, h_loc_8915, -⟩ := hc.coefficient_orders_of_cusp
  have h : HasCoefficientOrders_1 W 0 0 1 1 2 := ⟨ha₁, ha₂, ha₃, h_loc_8915, h_ne_zero_923⟩
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have h_ne_zero_235 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := pow_dvd_b_four h (by norm_num) (by norm_num)
  have h_loc_19943 : (p : ℤ_[p]) ^ 2 ∣ W.b₆ := pow_dvd_b_six h (by norm_num) (by norm_num)
  have h_loc_24234 : (p : ℤ_[p]) ^ 2 ∣ W.b₈ :=
    pow_dvd_b_eight h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_loc_23333 : ¬ (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
    intro h₄
    apply h_arg_10917
    rw [← (two_three_product_is_unit hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left, b_relation]
    exact dvd_sub (prime_pow_add_dvd_mul hb₂ h_loc_19943) (padic_pow_dvd_of_le (pow_mul_dvd_pow h₄ 2) (by norm_num))
  exact ⟨prime_dvd_c_four hb₂ h_ne_zero_235, discriminant_valuation_of_b_four hp (j := 1) hb₂ h_loc_19943 h_loc_24234 h_ne_zero_235 h_loc_23333
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma invariants_of_type_iv (hp : 5 ≤ p) (hW : has_reduction_type W .h_arg_4618) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 4 := by
  obtain ⟨hc, h_ne_zero_923, h_loc_24234, h_loc_15108⟩ := hW
  obtain ⟨ha₁, ha₂, ha₃, h_loc_8915, -⟩ := hc.coefficient_orders_of_cusp
  have h : HasCoefficientOrders_1 W 0 0 1 1 2 := ⟨ha₁, ha₂, ha₃, h_loc_8915, h_ne_zero_923⟩
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have h_loc_19943 : (p : ℤ_[p]) ^ 2 ∣ W.b₆ := pow_dvd_b_six h (by norm_num) (by norm_num)
  have h_ne_zero_235 : (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
    refine padic_sq_dvd_of_cube_dvd_sq ?_
    rw [show W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ by linear_combination W.b_relation]
    exact dvd_sub (prime_pow_add_dvd_mul hb₂ h_loc_19943) (dvd_mul_of_dvd_right h_loc_24234 4)
  exact ⟨prime_dvd_c_four hb₂ h_ne_zero_235, discriminant_divisibility_of_b_six_order hp (j := 2) hb₂ h_ne_zero_235 h_loc_24234 h_loc_19943 h_loc_15108
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma invariants_of_type_i_zero_star (hp : 5 ≤ p) (hW : has_reduction_type W (.h_arg_5960 0)) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 6 := by
  obtain ⟨h, hd⟩ := hW
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩, ⟨c₄, h₄⟩, ⟨c₆, h₆⟩⟩ := id h
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := prime_pow_dvd_b_two h (by norm_num) (by norm_num)
  have h_ne_zero_235 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := pow_dvd_b_four h (by norm_num) (by norm_num)
  have hcd : (p : ℤ_[p]) ^ 6 ∣ cubicDisc_1 W :=
    ⟨c₂ ^ 2 * c₄ ^ 2 - 4 * c₄ ^ 3 - 4 * c₂ ^ 3 * c₆ + 18 * c₂ * c₄ * c₆ - 27 * c₆ ^ 2, by
      rw [cubicDisc_1, h₂, h₄, h₆]
      ring⟩
  have h_mem_588 : (p : ℤ_[p]) ^ 7 ∣ W.Δ - 16 * cubicDisc_1 W :=
    ⟨-c₁ ^ 6 * c₆ * p ^ 2 + c₁ ^ 5 * c₃ * c₄ * p ^ 2 - c₁ ^ 4 * c₂ * c₃ ^ 2 * p ^ 2
      - 12 * c₁ ^ 4 * c₂ * c₆ * p + c₁ ^ 4 * c₄ ^ 2 * p + 8 * c₁ ^ 3 * c₂ * c₃ * c₄ * p
      + c₁ ^ 3 * c₃ ^ 3 * p ^ 2 + 36 * c₁ ^ 3 * c₃ * c₆ * p - 8 * c₁ ^ 2 * c₂ ^ 2 * c₃ ^ 2 * p
      - 48 * c₁ ^ 2 * c₂ ^ 2 * c₆ + 8 * c₁ ^ 2 * c₂ * c₄ ^ 2 - 30 * c₁ ^ 2 * c₃ ^ 2 * c₄ * p
      + 72 * c₁ ^ 2 * c₄ * c₆ + 16 * c₁ * c₂ ^ 2 * c₃ * c₄ + 36 * c₁ * c₂ * c₃ ^ 3 * p
      + 144 * c₁ * c₂ * c₃ * c₆ - 96 * c₁ * c₃ * c₄ ^ 2 - 16 * c₂ ^ 3 * c₃ ^ 2
      + 72 * c₂ * c₃ ^ 2 * c₄ - 27 * c₃ ^ 4 * p - 216 * c₃ ^ 2 * c₆, by
      rw [Δ, b₂, b₄, b₆, b₈, cubicDisc_1, h₁, h₂, h₃, h₄, h₆]
      ring⟩
  obtain ⟨hx, hx'⟩ := exact_dvd_unit_mul_pow (two_three_product_is_unit hp 4 0 (by norm_num) : IsUnit (16 : ℤ_[p]))
    hcd hd 1
  rw [one_mul, pow_one] at hx hx'
  rw [← add_sub_cancel (16 * cubicDisc_1 W) W.Δ]
  exact ⟨prime_dvd_c_four hb₂ h_ne_zero_235, valuation_add_of_pow_dvd hx hx' h_mem_588⟩

private lemma invariants_of_type_iv_star (hp : 5 ≤ p) (hW : has_reduction_type W .h_arg_2413) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 8 := by
  obtain ⟨h, h_loc_15108⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := prime_pow_dvd_b_two h (by norm_num) (by norm_num)
  have h_ne_zero_235 : (p : ℤ_[p]) ^ 3 ∣ W.b₄ := pow_dvd_b_four h (by norm_num) (by norm_num)
  have h_loc_19943 : (p : ℤ_[p]) ^ 4 ∣ W.b₆ := pow_dvd_b_six h (by norm_num) (by norm_num)
  have h_loc_24234 : (p : ℤ_[p]) ^ 6 ∣ W.b₈ :=
    pow_dvd_b_eight h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨prime_dvd_c_four hb₂ h_ne_zero_235, discriminant_divisibility_of_b_six_order hp (j := 4) hb₂ h_ne_zero_235 h_loc_24234 h_loc_19943 h_loc_15108
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma invariants_of_type_iii_star (hp : 5 ≤ p) (hW : has_reduction_type W .h_arg_3775) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 9 := by
  obtain ⟨h, h_arg_1437⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := prime_pow_dvd_b_two h (by norm_num) (by norm_num)
  have h_ne_zero_235 : (p : ℤ_[p]) ^ 3 ∣ W.b₄ := pow_dvd_b_four h (by norm_num) (by norm_num)
  have h_loc_19943 : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := pow_dvd_b_six h (by norm_num) (by norm_num)
  have h_loc_24234 : (p : ℤ_[p]) ^ 6 ∣ W.b₈ :=
    pow_dvd_b_eight h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_loc_23333 : ¬ (p : ℤ_[p]) ^ 4 ∣ W.b₄ := by
    rw [b₄]
    refine not_dvd_add_of_dvd_right ?_ (prime_pow_add_dvd_mul h.1 h.2.2.1)
    rwa [(two_three_product_is_unit hp 1 0 (by norm_num) : IsUnit (2 : ℤ_[p])).dvd_mul_left]
  exact ⟨prime_dvd_c_four hb₂ h_ne_zero_235, discriminant_valuation_of_b_four hp (j := 3) hb₂ h_loc_19943 h_loc_24234 h_ne_zero_235 h_loc_23333
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma invariants_of_type_ii_star (hp : 5 ≤ p) (hW : has_reduction_type W .h_arg_14552) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 10 := by
  obtain ⟨h, h_arg_154⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := prime_pow_dvd_b_two h (by norm_num) (by norm_num)
  have h_ne_zero_235 : (p : ℤ_[p]) ^ 4 ∣ W.b₄ := pow_dvd_b_four h (by norm_num) (by norm_num)
  have h_loc_19943 : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := pow_dvd_b_six h (by norm_num) (by norm_num)
  have h_loc_24234 : (p : ℤ_[p]) ^ 7 ∣ W.b₈ :=
    pow_dvd_b_eight h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_loc_15108 : ¬ (p : ℤ_[p]) ^ 6 ∣ W.b₆ := by
    rw [b₆, add_comm]
    refine not_dvd_add_of_dvd_right ?_ (pow_mul_dvd_pow h.2.2.1 2)
    rwa [(two_three_product_is_unit hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left]
  exact ⟨prime_dvd_c_four hb₂ h_ne_zero_235, discriminant_divisibility_of_b_six_order hp (j := 5) hb₂ h_ne_zero_235 h_loc_24234 h_loc_19943 h_loc_15108
    (by norm_num) (by norm_num) (by norm_num)⟩

end Symbols

theorem prime_ideal_model_estimate : prime_curve_minimality_condition := by
  intro p _ hp W κ hI h_arg_8805 _ hW
  cases κ with
  | h_arg_4673 n => exact absurd rfl (hI n)
  | h_arg_11857 => exact invariants_of_type_ii hp hW
  | h_arg_12436 => exact invariants_of_type_iii hp hW
  | h_arg_4618 => exact invariants_of_type_iv hp hW
  | h_arg_5960 n =>
    cases n with
    | zero => exact invariants_of_type_i_zero_star hp hW
    | succ n => exact absurd rfl (h_arg_8805 n)
  | h_arg_2413 => exact invariants_of_type_iv_star hp hW
  | h_arg_3775 => exact invariants_of_type_iii_star hp hW
  | h_arg_14552 => exact invariants_of_type_ii_star hp hW

end Corollaries_1.ConductorCount_1
