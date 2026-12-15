module
public import P.PrimeCurveCondition_M60503

@[expose] public section

namespace Corollaries_1

open Corollaries_1.ConductorCount_1 WeierstrassCurve

section Divisibility

variable {R : Type*} [CommRing R] (q : R)

private lemma pow_dvd_mul_of_le_add_1 {x y : R} {a b m : ℕ} (hx : q ^ a ∣ x) (hy : q ^ b ∣ y)
    (h : m ≤ a + b) : q ^ m ∣ x * y :=
  (pow_dvd_pow q h).trans <| by rw [pow_add]; exact mul_dvd_mul hx hy

private lemma pow_dvd_pow_of_mul_le {x : R} {a k m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a * k) :
    q ^ m ∣ x ^ k :=
  (pow_dvd_pow q h).trans <| by rw [pow_mul]; exact pow_dvd_pow_of_dvd hx k

private lemma padic_pow_dvd_of_le {x : R} {a m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a) : q ^ m ∣ x :=
  (pow_dvd_pow q h).trans hx

private lemma dvd_c_four_of_dvd_b_invariants {W : WeierstrassCurve R} (h₂ : q ∣ W.b₂) (h₄ : q ∣ W.b₄) :
    q ∣ W.c₄ :=
  dvd_sub (dvd_pow h₂ two_ne_zero) (h₄.mul_left 24)

private lemma discriminant_divisibility_of_invariant_orders {W : WeierstrassCurve R} (k₂ k₄ h_loc_502 h_arg_6719 : ℕ) {m : ℕ}
    (h₂ : q ^ k₂ ∣ W.b₂) (h₄ : q ^ k₄ ∣ W.b₄) (h₆ : q ^ h_loc_502 ∣ W.b₆) (h₈ : q ^ h_arg_6719 ∣ W.b₈)
    (hm : m ≤ k₂ * 2 + h_arg_6719 ∧ m ≤ k₄ * 3 ∧ m ≤ h_loc_502 * 2 ∧ m ≤ k₂ + k₄ + h_loc_502) : q ^ m ∣ W.Δ := by
  obtain ⟨h_arg_4874, h_arg_3319, h_arg_11750, h_arg_2335⟩ := hm
  have h_loc_22366 : q ^ m ∣ W.b₂ ^ 2 * W.b₈ := pow_dvd_mul_of_le_add_1 q (pow_dvd_pow_of_mul_le q h₂ le_rfl) h₈ h_arg_4874
  have h_loc_10712 : q ^ m ∣ W.b₂ * W.b₄ * W.b₆ :=
    pow_dvd_mul_of_le_add_1 q (pow_dvd_mul_of_le_add_1 q h₂ h₄ le_rfl) h₆ h_arg_2335
  rw [Δ, neg_mul, mul_assoc 9, mul_assoc 9]
  exact dvd_add (dvd_sub (dvd_sub (dvd_neg.2 h_loc_22366) ((pow_dvd_pow_of_mul_le q h₄ h_arg_3319).mul_left 8))
    ((pow_dvd_pow_of_mul_le q h₆ h_arg_11750).mul_left 27)) (h_loc_10712.mul_left 9)

end Divisibility

namespace ConductorCount_1

variable {p : ℕ} [Fact p.Prime]

private lemma sq_dvd_of_cube_dvd_sq {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ 3 ∣ x ^ 2) :
    (p : ℤ_[p]) ^ 2 ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  have wed_100 := (PadicInt.mem_span_pow_iff_le_valuation _ (pow_ne_zero 2 hx) 3).1
    (Ideal.mem_span_singleton.2 h)
  rw [PadicInt.valuation_pow] at wed_100
  exact Ideal.mem_span_singleton.1 ((PadicInt.mem_span_pow_iff_le_valuation x hx 2).2 (by omega))

private lemma HasCuspAtOrigin_1.cusp_dvd_invariants {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin_1 W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ :=
  ⟨dvd_add (h.2.1.mul_left 2) (h.1.mul_left _),
    dvd_add (dvd_pow h.1 two_ne_zero) (h.2.2.1.mul_left 4)⟩

private lemma HasCuspAtOrigin_1.dvd_b_eight_of_cusp {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin_1 W) :
    (p : ℤ_[p]) ∣ W.b₈ := by
  obtain ⟨h₃, h₄, h₆, -⟩ := h
  exact dvd_sub (dvd_add (dvd_sub (dvd_add (h₆.mul_left _) (h₆.mul_left _)) (h₄.mul_left _))
    ((dvd_pow h₃ two_ne_zero).mul_left _)) (dvd_pow h₄ two_ne_zero)

private lemma prime_sq_dvd_b_six {W : WeierstrassCurve ℤ_[p]} (h₃ : (p : ℤ_[p]) ∣ W.a₃)
    (h₆ : (p : ℤ_[p]) ^ 2 ∣ W.a₆) : (p : ℤ_[p]) ^ 2 ∣ W.b₆ :=
  dvd_add (pow_dvd_pow_of_dvd h₃ 2) (h₆.mul_left 4)

private lemma HasCoefficientOrders_1.prime_dvd_c_four {W : WeierstrassCurve ℤ_[p]} {i₂ i₃ i₄ i₆ : ℕ}
    (h : HasCoefficientOrders_1 W 1 i₂ i₃ i₄ i₆) (hi₂ : i₂ ≠ 0) (hi₄ : i₄ ≠ 0) :
    (p : ℤ_[p]) ∣ W.c₄ := by
  obtain ⟨h₁, h₂, -, h₄, -⟩ := h
  rw [pow_one] at h₁
  exact dvd_c_four_of_dvd_b_invariants _
    (dvd_add (dvd_pow h₁ two_ne_zero) (((dvd_pow_self _ hi₂).trans h₂).mul_left 4))
    (dvd_add (((dvd_pow_self _ hi₄).trans h₄).mul_left 2) (h₁.mul_right _))

private lemma HasCoefficientOrders_1.weierstrass_exponent_inequalities {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ m : ℕ}
    (h : HasCoefficientOrders_1 W i₁ i₂ i₃ i₄ i₆) (k₂ k₄ h_loc_502 h_arg_6719 : ℕ)
    (hk : (k₂ ≤ i₁ * 2 ∧ k₂ ≤ i₂) ∧ (k₄ ≤ i₄ ∧ k₄ ≤ i₁ + i₃) ∧ (h_loc_502 ≤ i₃ * 2 ∧ h_loc_502 ≤ i₆) ∧
      h_arg_6719 ≤ i₁ * 2 + i₆ ∧ h_arg_6719 ≤ i₂ + i₆ ∧ h_arg_6719 ≤ i₁ + i₃ + i₄ ∧ h_arg_6719 ≤ i₂ + i₃ * 2 ∧ h_arg_6719 ≤ i₄ * 2)
    (hm : m ≤ k₂ * 2 + h_arg_6719 ∧ m ≤ k₄ * 3 ∧ m ≤ h_loc_502 * 2 ∧ m ≤ k₂ + k₄ + h_loc_502) :
    (p : ℤ_[p]) ^ m ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  obtain ⟨⟨e₁, e₂⟩, ⟨e₃, e₄⟩, ⟨e₅, e₆⟩, e₇, e₈, h_loc_11120, h_loc_12023, h_arg_10320⟩ := hk
  refine discriminant_divisibility_of_invariant_orders _ k₂ k₄ h_loc_502 h_arg_6719 ?_ ?_ ?_ ?_ hm
  · exact dvd_add (pow_dvd_pow_of_mul_le _ h₁ e₁) ((padic_pow_dvd_of_le _ h₂ e₂).mul_left 4)
  · exact dvd_add ((padic_pow_dvd_of_le _ h₄ e₃).mul_left 2) (pow_dvd_mul_of_le_add_1 _ h₁ h₃ e₄)
  · exact dvd_add (pow_dvd_pow_of_mul_le _ h₃ e₅) ((padic_pow_dvd_of_le _ h₆ e₆).mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact pow_dvd_mul_of_le_add_1 _ (pow_dvd_pow_of_mul_le _ h₁ le_rfl) h₆ e₇
    · exact (pow_dvd_mul_of_le_add_1 _ h₂ h₆ e₈).mul_left 4
    · exact pow_dvd_mul_of_le_add_1 _ (pow_dvd_mul_of_le_add_1 _ h₁ h₃ le_rfl) h₄ h_loc_11120
    · exact pow_dvd_mul_of_le_add_1 _ h₂ (pow_dvd_pow_of_mul_le _ h₃ le_rfl) h_loc_12023
    · exact pow_dvd_pow_of_mul_le _ h₄ h_arg_10320

end ConductorCount_1

variable {p : ℕ} [Fact p.Prime]

theorem weierstrass_ideal_reduction_bound : prime_reduction_hypothesis := by
  intro h_loc_6437 p _ W κ hκ log_height_add_le_of_finrank_le
  cases κ with
  | h_arg_4673 n => exact absurd rfl (log_height_add_le_of_finrank_le n)
  | h_arg_11857 =>
    obtain ⟨hc, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.cusp_dvd_invariants
    refine ⟨dvd_c_four_of_dvd_b_invariants _ hc.2.2.2 h₄, discriminant_divisibility_of_invariant_orders _ 1 1 1 0
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆)
      (by rw [pow_zero]; exact one_dvd _) (by decide)⟩
  | h_arg_12436 =>
    obtain ⟨hc, h₆, -⟩ := hκ
    refine ⟨dvd_c_four_of_dvd_b_invariants _ hc.2.2.2 hc.cusp_dvd_invariants.1, discriminant_divisibility_of_invariant_orders _ 1 1 2 1
      (by simpa using hc.2.2.2) (by simpa using hc.cusp_dvd_invariants.1) (prime_sq_dvd_b_six hc.1 h₆)
      (by simpa using hc.dvd_b_eight_of_cusp) (by decide)⟩
  | h_arg_4618 =>
    obtain ⟨hc, h₆, h₈, -⟩ := hκ
    have h_loc_19943 := prime_sq_dvd_b_six hc.1 h₆
    have h_ne_zero_235 : (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
      refine sq_dvd_of_cube_dvd_sq ?_
      rw [show W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ by linear_combination W.b_relation]
      exact dvd_sub (pow_dvd_mul_of_le_add_1 _ (by simpa using hc.2.2.2) h_loc_19943 le_rfl) (h₈.mul_left 4)
    refine ⟨dvd_c_four_of_dvd_b_invariants _ hc.2.2.2 hc.cusp_dvd_invariants.1,
      discriminant_divisibility_of_invariant_orders _ 1 2 2 3 (by simpa using hc.2.2.2) h_ne_zero_235 h_loc_19943 h₈ (by decide)⟩
  | h_arg_5960 n =>
    cases n with
    | zero => exact ⟨hκ.1.prime_dvd_c_four one_ne_zero two_ne_zero, hκ.1.weierstrass_exponent_inequalities 1 2 3 4 (by decide)
        (by decide)⟩
    | succ n => exact ⟨hκ.1.1.prime_dvd_c_four one_ne_zero (by omega),
        (h_loc_6437 p W (n + 1) (Nat.le_add_left 1 n) hκ.1).1⟩
  | h_arg_2413 => exact ⟨hκ.1.prime_dvd_c_four two_ne_zero three_ne_zero, hκ.1.weierstrass_exponent_inequalities 2 3 4 6
      (by decide) (by decide)⟩
  | h_arg_3775 => exact ⟨hκ.1.prime_dvd_c_four two_ne_zero three_ne_zero, hκ.1.weierstrass_exponent_inequalities 2 3 5 6
      (by decide) (by decide)⟩
  | h_arg_14552 => exact ⟨hκ.1.prime_dvd_c_four two_ne_zero four_ne_zero, hκ.1.weierstrass_exponent_inequalities 2 4 5 7
      (by decide) (by decide)⟩

end Corollaries_1
