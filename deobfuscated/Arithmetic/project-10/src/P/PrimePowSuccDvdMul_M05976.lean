module

public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem prime_dvd_of_pow_succ_dvd {e : ℕ} {a : ℤ_[p]}
    (h : (p : ℤ_[p]) ^ (e + 1) ∣ (p : ℤ_[p]) ^ e * a) : (p : ℤ_[p]) ∣ a := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rwa [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp)] at h

private theorem prime_pow_succ_dvd_mul_1 {e : ℕ} {a : ℤ_[p]} (h : (p : ℤ_[p]) ∣ a) :
    (p : ℤ_[p]) ^ (e + 1) ∣ (p : ℤ_[p]) ^ e * a := by
  rw [pow_succ]
  exact mul_dvd_mul_left _ h

private theorem exists_even_star_orders (hq : curve_prime_condition) {W : WeierstrassCurve ℤ_[p]}
    {k : ℕ} (hW : HasStarOrders_1 W (2 * k + 1)) (hb : (p : ℤ_[p]) ^ (2 * k + 5) ∣ W.b₆) :
    ∃ W' : WeierstrassCurve ℤ_[p], padic_curve_relation W W' ∧ HasStarOrders_1 W' (2 * k + 2) := by
  obtain ⟨⟨h₁, h₂, ⟨α, hα⟩, h₄, ⟨γ, hγ⟩⟩, h₂'⟩ := hW
  rw [pow_one] at h₁
  rw [show (2 * k + 1 + 4) / 2 = k + 2 by omega] at hα
  rw [show (2 * k + 1 + 5) / 2 = k + 3 by omega] at h₄
  have hb' : W.b₆ = (p : ℤ_[p]) ^ (2 * k + 4) * (α ^ 2 - 4 * 1 * -γ) := by
    rw [b₆, hα, hγ]
    ring
  rw [hb'] at hb
  obtain ⟨x, hx₁, hx₂⟩ :=
    hq p 1 α (-γ) PadicInt.prime_p.not_dvd_one (prime_dvd_of_pow_succ_dvd hb)
  refine ⟨_, ⟨0, 0, (p : ℤ_[p]) ^ (k + 2) * x, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, Units.val_one, inv_one, one_pow, one_mul, mul_zero, zero_mul, add_zero,
      sub_zero, zero_pow two_ne_zero]
  · rwa [pow_one]
  · exact h₂
  · rw [show (2 * k + 2 + 4) / 2 = k + 2 + 1 by omega]
    convert prime_pow_succ_dvd_mul_1 hx₁ using 1
    rw [hα]
    ring
  · rw [show (2 * k + 2 + 5) / 2 = k + 3 by omega]
    refine dvd_sub h₄ ?_
    rw [show k + 3 = k + 2 + 1 by omega, pow_succ]
    exact mul_dvd_mul (dvd_mul_right _ _) h₁
  · rw [show 2 * k + 2 + 3 = 2 * k + 4 + 1 by omega]
    convert (prime_pow_succ_dvd_mul_1 hx₂).neg_right using 1
    rw [hα, hγ]
    ring
  · exact h₂'

private theorem exists_odd_star_orders (hq : curve_prime_condition) {W : WeierstrassCurve ℤ_[p]}
    {m : ℕ} (hW : HasStarOrders_1 W (2 * m + 2))
    (hd : (p : ℤ_[p]) ^ (2 * m + 7) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) :
    ∃ W' : WeierstrassCurve ℤ_[p], padic_curve_relation W W' ∧ HasStarOrders_1 W' (2 * m + 3) := by
  obtain ⟨⟨h₁, ⟨β, hβ⟩, h₃, ⟨δ, hδ⟩, ⟨γ, hγ⟩⟩, h₂'⟩ := hW
  rw [show (2 * m + 2 + 4) / 2 = m + 3 by omega] at h₃
  rw [show (2 * m + 2 + 5) / 2 = m + 3 by omega] at hδ
  rw [pow_one] at h₁ hβ
  have h_loc_18879 : ¬ (p : ℤ_[p]) ∣ β := fun h ↦ h₂' (hβ ▸ pow_two (p : ℤ_[p]) ▸ mul_dvd_mul_left _ h)
  have hd' : W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ = (p : ℤ_[p]) ^ (2 * m + 6) * (δ ^ 2 - 4 * β * γ) := by
    rw [hβ, hδ, hγ]
    ring
  rw [hd'] at hd
  obtain ⟨x, hx₁, hx₂⟩ := hq p β δ γ h_loc_18879 (prime_dvd_of_pow_succ_dvd hd)
  have hp : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ (m + 1) := dvd_pow_self _ (Nat.succ_ne_zero m)
  refine ⟨_, ⟨(p : ℤ_[p]) ^ (m + 2) * x, 0, 0, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, Units.val_one, inv_one, one_pow, one_mul, mul_zero, zero_mul, add_zero,
      sub_zero, zero_pow two_ne_zero]
  · rwa [pow_one]
  · rw [pow_one, hβ, show (p : ℤ_[p]) * β + 3 * ((p : ℤ_[p]) ^ (m + 2) * x) =
      p * (β + 3 * (p : ℤ_[p]) ^ (m + 1) * x) by ring]
    exact dvd_mul_right _ _
  · rw [show (2 * m + 3 + 4) / 2 = m + 3 by omega]
    refine dvd_add h₃ ?_
    rw [show m + 3 = m + 2 + 1 by omega, pow_succ]
    exact mul_dvd_mul (dvd_mul_right _ _) h₁
  · rw [show (2 * m + 3 + 5) / 2 = m + 3 + 1 by omega]
    convert prime_pow_succ_dvd_mul_1 (dvd_add hx₁ (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hp 3) (x ^ 2))) using 1
    rw [hβ, hδ]
    ring
  · rw [show 2 * m + 3 + 3 = 2 * m + 5 + 1 by omega]
    convert prime_pow_succ_dvd_mul_1 (dvd_add hx₂ (dvd_mul_of_dvd_left hp (x ^ 3))) using 1
    rw [hβ, hδ, hγ]
    ring
  · intro h
    refine h₂' ((dvd_add_left (dvd_mul_of_dvd_right ?_ 3)).mp h)
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) x

theorem star_orders_lifting : star_orders_condition := by
  intro hq p _ W n hn hW h_loc_3318
  unfold SatisfiesStarCondition_1 at h_loc_3318
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.not_odd_iff_even.mpr (even_two_mul _), ite_false, not_not] at h_loc_3318
    rw [show 2 * (m + 1) = 2 * m + 2 by ring] at hW h_loc_3318 ⊢
    exact exists_odd_star_orders hq hW h_loc_3318
  · simp only [odd_two_mul_add_one k, ite_true, not_not] at h_loc_3318
    exact exists_even_star_orders hq hW h_loc_3318

end Corollaries_1.ConductorCount_1
