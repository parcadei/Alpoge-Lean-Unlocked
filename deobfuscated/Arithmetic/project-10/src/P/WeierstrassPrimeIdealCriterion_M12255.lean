module
public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open WeierstrassCurve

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

private lemma discriminant_divisibility_of_invariant_orders {W : WeierstrassCurve R} {k₂ k₄ h_loc_502 h_arg_6719 m : ℕ}
    (h₂ : q ^ k₂ ∣ W.b₂) (h₄ : q ^ k₄ ∣ W.b₄) (h₆ : q ^ h_loc_502 ∣ W.b₆) (h₈ : q ^ h_arg_6719 ∣ W.b₈)
    (h_arg_4874 : m ≤ k₂ * 2 + h_arg_6719) (h_arg_3319 : m ≤ k₄ * 3) (h_arg_11750 : m ≤ h_loc_502 * 2) (h_arg_2335 : m ≤ k₂ + k₄ + h_loc_502) :
    q ^ m ∣ W.Δ := by
  have h_loc_22366 : q ^ m ∣ W.b₂ ^ 2 * W.b₈ := pow_dvd_mul_of_le_add_1 q (pow_dvd_pow_of_mul_le q h₂ le_rfl) h₈ h_arg_4874
  have h_loc_21792 : q ^ m ∣ W.b₄ ^ 3 := pow_dvd_pow_of_mul_le q h₄ h_arg_3319
  have h_loc_4427 : q ^ m ∣ W.b₆ ^ 2 := pow_dvd_pow_of_mul_le q h₆ h_arg_11750
  have h_loc_10712 : q ^ m ∣ W.b₂ * W.b₄ * W.b₆ :=
    pow_dvd_mul_of_le_add_1 q (pow_dvd_mul_of_le_add_1 q h₂ h₄ le_rfl) h₆ h_arg_2335
  rw [Δ, neg_mul, mul_assoc 9, mul_assoc 9]
  exact dvd_add (dvd_sub (dvd_sub (dvd_neg.2 h_loc_22366) (h_loc_21792.mul_left 8)) (h_loc_4427.mul_left 27))
    (h_loc_10712.mul_left 9)

private lemma sixth_pow_dvd_discriminant {W : WeierstrassCurve R} (h₁ : q ^ 1 ∣ W.a₁)
    (h₂ : q ^ 1 ∣ W.a₂) (h₃ : q ^ 2 ∣ W.a₃) (h₄ : q ^ 2 ∣ W.a₄) (h₆ : q ^ 3 ∣ W.a₆) :
    q ^ 6 ∣ W.Δ := by
  refine discriminant_divisibility_of_invariant_orders q (k₂ := 1) (k₄ := 2) (h_loc_502 := 3) (h_arg_6719 := 4) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dvd_add (pow_dvd_pow_of_mul_le q h₁ (by norm_num)) (h₂.mul_left 4)
  · exact dvd_add (h₄.mul_left 2) (pow_dvd_mul_of_le_add_1 q h₁ h₃ (by norm_num))
  · exact dvd_add (pow_dvd_pow_of_mul_le q h₃ (by norm_num)) (h₆.mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact pow_dvd_mul_of_le_add_1 q (pow_dvd_pow_of_mul_le q h₁ le_rfl) h₆ (by norm_num)
    · exact (pow_dvd_mul_of_le_add_1 q h₂ h₆ (by norm_num)).mul_left 4
    · exact pow_dvd_mul_of_le_add_1 q (pow_dvd_mul_of_le_add_1 q h₁ h₃ le_rfl) h₄ (by norm_num)
    · exact pow_dvd_mul_of_le_add_1 q h₂ (pow_dvd_pow_of_mul_le q h₃ le_rfl) (by norm_num)
    · exact pow_dvd_pow_of_mul_le q h₄ (by norm_num)

private lemma ninth_pow_dvd_discriminant {W : WeierstrassCurve R} (h₁ : q ^ 1 ∣ W.a₁)
    (h₂ : q ^ 2 ∣ W.a₂) (h₃ : q ^ 3 ∣ W.a₃) (h₄ : q ^ 3 ∣ W.a₄) (h₆ : q ^ 5 ∣ W.a₆) :
    q ^ 9 ∣ W.Δ := by
  refine discriminant_divisibility_of_invariant_orders q (k₂ := 2) (k₄ := 3) (h_loc_502 := 5) (h_arg_6719 := 6) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dvd_add (pow_dvd_pow_of_mul_le q h₁ (by norm_num)) (h₂.mul_left 4)
  · exact dvd_add (h₄.mul_left 2) (pow_dvd_mul_of_le_add_1 q h₁ h₃ (by norm_num))
  · exact dvd_add (pow_dvd_pow_of_mul_le q h₃ (by norm_num)) (h₆.mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact pow_dvd_mul_of_le_add_1 q (pow_dvd_pow_of_mul_le q h₁ le_rfl) h₆ (by norm_num)
    · exact (pow_dvd_mul_of_le_add_1 q h₂ h₆ (by norm_num)).mul_left 4
    · exact pow_dvd_mul_of_le_add_1 q (pow_dvd_mul_of_le_add_1 q h₁ h₃ le_rfl) h₄ (by norm_num)
    · exact pow_dvd_mul_of_le_add_1 q h₂ (pow_dvd_pow_of_mul_le q h₃ le_rfl) (by norm_num)
    · exact pow_dvd_pow_of_mul_le q h₄ (by norm_num)

end Divisibility

variable {p : ℕ} [Fact p.Prime]

private lemma HasCuspAtOrigin_1.cusp_dvd_invariants {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin_1 W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ :=
  ⟨dvd_add (h.2.1.mul_left 2) (h.1.mul_left _),
    dvd_add (dvd_pow h.1 two_ne_zero) (h.2.2.1.mul_left 4)⟩

private lemma HasCoefficientOrders_1.mono {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ h_loc_2467 : ℕ}
    (h : HasCoefficientOrders_1 W i₁ i₂ i₃ i₄ i₆) (h₁ : j₁ ≤ i₁) (h₂ : j₂ ≤ i₂) (h₃ : j₃ ≤ i₃)
    (h₄ : j₄ ≤ i₄) (h₆ : h_loc_2467 ≤ i₆) : HasCoefficientOrders_1 W j₁ j₂ j₃ j₄ h_loc_2467 :=
  ⟨padic_pow_dvd_of_le _ h.1 h₁, padic_pow_dvd_of_le _ h.2.1 h₂, padic_pow_dvd_of_le _ h.2.2.1 h₃,
    padic_pow_dvd_of_le _ h.2.2.2.1 h₄, padic_pow_dvd_of_le _ h.2.2.2.2 h₆⟩

private lemma HasCoefficientOrders_1.prime_sixth_dvd_discriminant {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders_1 W 1 1 2 2 3) : (p : ℤ_[p]) ^ 6 ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact sixth_pow_dvd_discriminant _ h₁ h₂ h₃ h₄ h₆

private lemma HasCoefficientOrders_1.prime_ninth_dvd_discriminant {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders_1 W 1 2 3 3 5) : (p : ℤ_[p]) ^ 9 ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact ninth_pow_dvd_discriminant _ h₁ h₂ h₃ h₄ h₆

private lemma le_valuation_of_pow_dvd {x : ℤ_[p]} {n : ℕ} (hx : x ≠ 0)
    (h : (p : ℤ_[p]) ^ n ∣ x) : n ≤ x.valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)

theorem weierstrass_prime_ideal_criterion : weierstrass_prime_ideal_condition := by
  intro h_loc_6437 p _ W κ hΔ hκ
  have wed_100 {n : ℕ} (h : (p : ℤ_[p]) ^ n ∣ W.Δ) : n ≤ W.Δ.valuation := le_valuation_of_pow_dvd hΔ h
  cases κ with
  | h_arg_4673 n => exact max_le ((wed_100 hκ.1).trans (Nat.le_succ _)) (Nat.le_add_left 1 _)
  | h_arg_11857 => exact Nat.le_add_left 1 _
  | h_arg_12436 =>
    obtain ⟨hc, -, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.cusp_dvd_invariants
    refine Nat.succ_le_succ (wed_100 (discriminant_divisibility_of_invariant_orders _ (k₂ := 1) (k₄ := 1) (h_loc_502 := 1) (h_arg_6719 := 0)
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆) (by simp)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  | h_arg_4618 =>
    obtain ⟨hc, -, h₈, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.cusp_dvd_invariants
    refine Nat.succ_le_succ (wed_100 (discriminant_divisibility_of_invariant_orders _ (k₂ := 1) (k₄ := 1) (h_loc_502 := 1) (h_arg_6719 := 3)
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆) h₈
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  | h_arg_5960 n =>
    cases n with
    | zero =>
      have := wed_100 hκ.1.prime_sixth_dvd_discriminant
      change 5 ≤ W.Δ.valuation + 1
      omega
    | succ n =>
      have := wed_100 (h_loc_6437 p W (n + 1) (Nat.le_add_left 1 n) hκ.1).1
      change n + 1 + 5 ≤ W.Δ.valuation + 1
      omega
  | h_arg_2413 =>
    have h : HasCoefficientOrders_1 W 1 1 2 2 3 :=
      hκ.1.mono le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
    have := wed_100 h.prime_sixth_dvd_discriminant
    change 7 ≤ W.Δ.valuation + 1
    omega
  | h_arg_3775 =>
    have := wed_100 hκ.1.prime_ninth_dvd_discriminant
    change 8 ≤ W.Δ.valuation + 1
    omega
  | h_arg_14552 =>
    have h : HasCoefficientOrders_1 W 1 2 3 3 5 := hκ.1.mono le_rfl le_rfl le_rfl (by norm_num) le_rfl
    have := wed_100 h.prime_ninth_dvd_discriminant
    change 9 ≤ W.Δ.valuation + 1
    omega

end Corollaries_1.ConductorCount_1
