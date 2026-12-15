module
public import P.SomeMemNonsingularPointsIff_M46548

@[expose] public section

namespace Corollaries_1

open Corollaries_1.ConductorCount_1 WeierstrassCurve

section Divisibility

variable {R : Type*} [CommRing R] {q x y : R} {k l m : ℕ}

private lemma padic_pow_dvd_of_le (h : l ≤ m) (hx : q ^ m ∣ x) : q ^ l ∣ x :=
  (pow_dvd_pow q h).trans hx

private lemma pow_dvd_mul_of_le_add_1 (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  padic_pow_dvd_of_le h (pow_add q m l ▸ mul_dvd_mul hx hy)

private lemma pow_dvd_pow_of_dvd_1 (hx : q ^ k ∣ x) (l : ℕ) : q ^ (k * l) ∣ x ^ l :=
  pow_mul q k l ▸ pow_dvd_pow_of_dvd hx l

end Divisibility

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]} {n k : ℕ} {x y : ℤ_[p]}

private lemma affine_equation_factored (h : W.toAffine.Equation x y) :
    y * (y + (W.a₁ * x + W.a₃)) = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  rw [Affine.equation_iff] at h
  linear_combination h

private lemma star_order_dvd_coordinates (hD : padic_dvd_of_dvd_shifted_product) (hW : HasStarOrders_1 W n)
    (h : W.toAffine.Equation x y) (hk : 1 ≤ k) (hk₃ : k + 1 ≤ (n + 4) / 2)
    (h_arg_2688 : 2 * k + 1 ≤ n + 3) (hx : (p : ℤ_[p]) ^ k ∣ x) :
    (p : ℤ_[p]) ^ (k + 1) ∣ W.a₁ * x + W.a₃ ∧ (p : ℤ_[p]) ^ (k + 1) ∣ y := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, -⟩ := hW
  have hc : (p : ℤ_[p]) ^ (k + 1) ∣ W.a₁ * x + W.a₃ :=
    (pow_dvd_mul_of_le_add_1 (by omega) h₁ hx).add (padic_pow_dvd_of_le hk₃ h₃)
  refine ⟨hc, hD p y _ k hc ?_⟩
  rw [affine_equation_factored h]
  exact (((padic_pow_dvd_of_le (by omega) (pow_dvd_pow_of_dvd_1 hx 3)).add
    (pow_dvd_mul_of_le_add_1 (by omega) h₂ (pow_dvd_pow_of_dvd_1 hx 2))).add
    (pow_dvd_mul_of_le_add_1 (by omega) h₄ hx)).add (padic_pow_dvd_of_le h_arg_2688 h₆)

private lemma prime_pow_succ_dvd_x (hD : padic_dvd_of_dvd_shifted_product) (hW : HasStarOrders_1 W n)
    (h : W.toAffine.Equation x y) (hk : 2 ≤ k) (global_bound_of_local_estimates_1 : k + 1 ≤ (n + 3) / 2)
    (hx : (p : ℤ_[p]) ^ k ∣ x) : (p : ℤ_[p]) ^ (k + 1) ∣ x := by
  obtain ⟨hc, hy⟩ := star_order_dvd_coordinates hD hW h (by omega) (by omega) (by omega) hx
  obtain ⟨⟨-, ⟨a, ha⟩, -, h₄, h₆⟩, h₂⟩ := hW
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hna : ¬ (p : ℤ_[p]) ∣ a := by
    rintro ⟨b, rfl⟩
    exact h₂ ⟨b, by rw [ha]; ring⟩
  have hax : (p : ℤ_[p]) ^ (2 * k + 2) ∣ W.a₂ * x ^ 2 := by
    have e : W.a₂ * x ^ 2 = y * (y + (W.a₁ * x + W.a₃)) - x ^ 3 - W.a₄ * x - W.a₆ := by
      rw [affine_equation_factored h]
      ring
    rw [e]
    exact (((pow_dvd_mul_of_le_add_1 (by omega) hy (hy.add hc)).sub
      (padic_pow_dvd_of_le (by omega) (pow_dvd_pow_of_dvd_1 hx 3))).sub
      (pow_dvd_mul_of_le_add_1 (by omega) h₄ hx)).sub (padic_pow_dvd_of_le (by omega) h₆)
  rw [ha, pow_one, mul_assoc, pow_succ', mul_dvd_mul_iff_left hp] at hax
  refine hD p x 0 k (dvd_zero _) ?_
  rw [add_zero, ← sq]
  exact PadicInt.prime_p.pow_dvd_of_dvd_mul_left _ hna hax

theorem star_point_divisibility : star_point_condition := by
  rintro hD p _ W n hn hW x y ⟨h, hx, -⟩
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨hc, hy⟩ :=
    star_order_dvd_coordinates hD hW h le_rfl (by omega) (by omega) (k := 1) (by rwa [pow_one])
  refine ⟨hy, ?_⟩
  obtain ⟨⟨-, -, -, h₄, h₆⟩, -⟩ := id hW
  have h_loc_5082 : (p : ℤ_[p]) ^ 4 ∣ x ^ 2 * (x + W.a₂) := by
    have e : x ^ 2 * (x + W.a₂) = y * (y + (W.a₁ * x + W.a₃)) - W.a₄ * x - W.a₆ := by
      rw [affine_equation_factored h]
      ring
    rw [e]
    exact ((pow_dvd_mul_of_le_add_1 le_rfl hy (hy.add hc)).sub
      (pow_dvd_mul_of_le_add_1 (k := 4) (l := 1) (by omega) h₄ (by rwa [pow_one]))).sub
      (padic_pow_dvd_of_le (by omega) h₆)
  obtain ⟨x', rfl⟩ := hx
  rw [show (p : ℤ_[p]) ^ 4 = p ^ 2 * p ^ 2 by ring,
    show (p * x') ^ 2 * (p * x' + W.a₂) = p ^ 2 * (x' ^ 2 * (p * x' + W.a₂)) by ring,
    mul_dvd_mul_iff_left (pow_ne_zero 2 hp)] at h_loc_5082
  by_cases hx' : (p : ℤ_[p]) ∣ x'
  · right
    have key : ∀ j, 2 + j ≤ (n + 3) / 2 → (p : ℤ_[p]) ^ (2 + j) ∣ p * x' := by
      intro j
      induction j with
      | zero => exact fun _ ↦ sq (p : ℤ_[p]) ▸ mul_dvd_mul_left _ hx'
      | succ j ih =>
        intro hj
        rw [← add_assoc]
        exact prime_pow_succ_dvd_x hD hW h (by omega) (by omega) (ih (by omega))
    have := key ((n + 3) / 2 - 2) (by omega)
    rwa [show 2 + ((n + 3) / 2 - 2) = (n + 3) / 2 by omega] at this
  · exact .inl (PadicInt.prime_p.pow_dvd_of_dvd_mul_left _
      (fun h' ↦ hx' (PadicInt.prime_p.dvd_of_dvd_pow h')) h_loc_5082)

end Corollaries_1
