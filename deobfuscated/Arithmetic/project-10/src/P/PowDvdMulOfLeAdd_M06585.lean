module
public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open WeierstrassCurve

private theorem pow_dvd_mul_of_le_add {R : Type*} [CommMonoid R] {π x y : R} {i j k : ℕ}
    (hk : k ≤ i + j) (hx : π ^ i ∣ x) (hy : π ^ j ∣ y) : π ^ k ∣ x * y :=
  (pow_dvd_pow π hk).trans (pow_add π i j ▸ mul_dvd_mul hx hy)

private theorem pow_dvd_pow_of_le_mul {R : Type*} [CommMonoid R] {π x : R} {i k : ℕ} (m : ℕ)
    (hk : k ≤ i * m) (hx : π ^ i ∣ x) : π ^ k ∣ x ^ m :=
  (pow_dvd_pow π hk).trans (pow_mul π i m ▸ pow_dvd_pow_of_dvd hx m)

private theorem not_dvd_prime_pow_mul_sq_sub {R : Type*} [CommRing R] [IsDomain R]
    {π x y : R} (hπ : Prime π) {j : ℕ} (hx : ¬ π ∣ x) (hy : π ^ (j + 1) ∣ y) :
    ¬ π ^ (j + 1) ∣ π ^ j * x ^ 2 - y := by
  intro h
  have h' : π ^ j * π ∣ π ^ j * x ^ 2 := by simpa [← pow_succ] using dvd_add h hy
  exact hx (hπ.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero j hπ.ne_zero)).1 h'))

private theorem odd_prime_not_dvd_four {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) : ¬ (p : ℤ_[p]) ∣ 4 := by
  intro h
  have h4 : ‖((4 : ℕ) : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.2 <|
    (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h' =>
      h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (hp.out.dvd_of_dvd_pow (n := 2) h'))
  have h1 := (PadicInt.norm_lt_one_iff_dvd _).2 h
  push_cast at h4
  linarith

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]} {n : ℕ}

private theorem prime_pow_dvd_b_four_of_star_orders (h : HasStarOrders_1 W n) :
    (p : ℤ_[p]) ^ ((n + 5) / 2) ∣ W.b₄ := by
  obtain ⟨⟨h₁, -, h₃, h₄, -⟩, -⟩ := h
  rw [b₄]
  exact dvd_add (dvd_mul_of_dvd_right h₄ _) (pow_dvd_mul_of_le_add (by omega) h₁ h₃)

private theorem prime_pow_dvd_discriminant_of_star (h : HasStarOrders_1 W n) (hn : 1 ≤ n) :
    (p : ℤ_[p]) ^ (n + 6) ∣ W.Δ := by
  have h_ne_zero_235 := prime_pow_dvd_b_four_of_star_orders h
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, -⟩ := h
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [b₂]
    exact dvd_add (pow_dvd_pow_of_le_mul 2 (by omega) h₁) (dvd_mul_of_dvd_right h₂ _)
  have h_loc_19943 : (p : ℤ_[p]) ^ (n + 3) ∣ W.b₆ := by
    rw [b₆]
    exact dvd_add (pow_dvd_pow_of_le_mul 2 (by omega) h₃) (dvd_mul_of_dvd_right h₆ _)
  have h_loc_24234 : (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ := by
    rw [b₈]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) (pow_dvd_pow_of_le_mul 2 (by omega) h₄)
    · exact pow_dvd_mul_of_le_add (by omega) (pow_dvd_pow_of_le_mul 2 le_rfl h₁) h₆
    · exact pow_dvd_mul_of_le_add (by omega) (dvd_mul_of_dvd_right h₂ _) h₆
    · exact pow_dvd_mul_of_le_add (by omega) (pow_dvd_mul_of_le_add le_rfl h₁ h₃) h₄
    · exact pow_dvd_mul_of_le_add (by omega) h₂ (pow_dvd_pow_of_le_mul 2 le_rfl h₃)
  rw [Δ]
  refine dvd_add (dvd_sub (dvd_sub ?_ ?_) ?_) ?_
  · exact pow_dvd_mul_of_le_add (by omega) (dvd_neg.2 (pow_dvd_pow_of_le_mul 2 le_rfl hb₂)) h_loc_24234
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_le_mul 3 (by omega) h_ne_zero_235) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_le_mul 2 (by omega) h_loc_19943) _
  · exact pow_dvd_mul_of_le_add (by omega)
      (pow_dvd_mul_of_le_add le_rfl (dvd_mul_of_dvd_right hb₂ _) h_ne_zero_235) h_loc_19943

private theorem two_pow_seven_not_dvd_c_four {W : WeierstrassCurve ℤ_[2]}
    (h : HasStarOrders_1 W n) (hn : 1 ≤ n) : ¬ ((2 : ℕ) : ℤ_[2]) ^ 7 ∣ W.c₄ := by
  have hπ : ((2 : ℕ) : ℤ_[2]) = 2 := Nat.cast_ofNat
  have hprime : Prime ((2 : ℕ) : ℤ_[2]) := PadicInt.prime_p
  have h_ne_zero_235 : ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ W.b₄ :=
    (pow_dvd_pow _ (by omega)).trans (prime_pow_dvd_b_four_of_star_orders h)
  obtain ⟨⟨h₁, h₂, h₃, h₄, -⟩, h₂'⟩ := h
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hb' : ¬ ((2 : ℕ) : ℤ_[2]) ∣ b := by
    rintro ⟨d, rfl⟩
    exact h₂' ⟨d, by rw [hb]; ring⟩
  by_cases ha₂ : ((2 : ℕ) : ℤ_[2]) ∣ a
  · obtain ⟨a', rfl⟩ := ha₂
    obtain ⟨u, hu⟩ := (pow_dvd_pow _ (by omega : 3 ≤ (n + 5) / 2)).trans h₄
    obtain ⟨v, wed_100⟩ := (pow_dvd_pow _ (by omega : 2 ≤ (n + 4) / 2)).trans h₃
    have hc₄ : W.c₄ = ((2 : ℕ) : ℤ_[2]) ^ 6 * (((2 : ℕ) : ℤ_[2]) * a' ^ 2 + b) ^ 2 -
        24 * W.b₄ := by
      rw [c₄, b₂, ha, hb, hπ]
      ring
    have h_loc_19667 : ((2 : ℕ) : ℤ_[2]) ^ (6 + 1) ∣ 24 * W.b₄ :=
      ⟨3 * (u + a' * v), by rw [b₄, hu, wed_100, ha, hπ]; ring⟩
    rw [hc₄]
    refine not_dvd_prime_pow_mul_sq_sub hprime (fun hc => hb' ?_) h_loc_19667
    exact (dvd_add_right (dvd_mul_right _ (a' ^ 2))).1 hc
  · have hc₄ : W.c₄ = ((2 : ℕ) : ℤ_[2]) ^ 4 * (a ^ 2 + ((2 : ℕ) : ℤ_[2]) * b) ^ 2 -
        24 * W.b₄ := by
      rw [c₄, b₂, ha, hb, hπ]
      ring
    obtain ⟨t, ht⟩ := h_ne_zero_235
    have h_loc_19667 : ((2 : ℕ) : ℤ_[2]) ^ (4 + 1) ∣ 24 * W.b₄ := ⟨6 * t, by rw [ht, hπ]; ring⟩
    refine mt ((pow_dvd_pow _ (by norm_num : 4 + 1 ≤ 7)).trans ·) ?_
    rw [hc₄]
    refine not_dvd_prime_pow_mul_sq_sub hprime (fun hc => ha₂ ?_) h_loc_19667
    exact hprime.dvd_of_dvd_pow (n := 2) ((dvd_add_left (dvd_mul_right _ b)).1 hc)

private theorem prime_cube_not_dvd_c_four (h : HasStarOrders_1 W n) (hn : 1 ≤ n)
    (hp : p ≠ 2) : ¬ (p : ℤ_[p]) ^ 3 ∣ W.c₄ := by
  have hprime : Prime (p : ℤ_[p]) := PadicInt.prime_p
  obtain ⟨t, ht⟩ := (pow_dvd_pow _ (by omega : 3 ≤ (n + 5) / 2)).trans
    (prime_pow_dvd_b_four_of_star_orders h)
  obtain ⟨⟨h₁, h₂, -, -, -⟩, h₂'⟩ := h
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hb' : ¬ (p : ℤ_[p]) ∣ b := by
    rintro ⟨d, rfl⟩
    exact h₂' ⟨d, by rw [hb]; ring⟩
  have hc₄ : W.c₄ = (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) * a ^ 2 + 4 * b) ^ 2 - 24 * W.b₄ := by
    rw [c₄, b₂, ha, hb]
    ring
  rw [hc₄]
  refine not_dvd_prime_pow_mul_sq_sub hprime (fun hc => ?_) ⟨24 * t, by rw [ht]; ring⟩
  have h_loc_1004 : (p : ℤ_[p]) ∣ 4 * b := (dvd_add_right (dvd_mul_right _ (a ^ 2))).1 hc
  exact (hprime.dvd_or_dvd h_loc_1004).elim (odd_prime_not_dvd_four hp) hb'

theorem weierstrass_prime_property_holds : weierstrass_prime_property_1 := by
  intro p _ W n hn h
  refine ⟨prime_pow_dvd_discriminant_of_star h hn, ?_, prime_cube_not_dvd_c_four h hn⟩
  rcases eq_or_ne p 2 with rfl | hp
  · exact two_pow_seven_not_dvd_c_four h hn
  · exact mt ((pow_dvd_pow _ (by norm_num : 3 ≤ 7)).trans ·)
      (prime_cube_not_dvd_c_four h hn hp)

end Corollaries_1.ConductorCount_1
