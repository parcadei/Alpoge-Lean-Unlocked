module
public import P.SomeMemNonsingularPointsIff_M46548

@[expose] public section

namespace Corollaries_1

open Corollaries_1.ConductorCount_1 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]} {k : ℕ}

private lemma pow_dvd_y_of_pow_dvd_x (hD : padic_dvd_of_dvd_shifted_product)
    (hW : HasCoefficientOrders_1 W 1 1 (k + 3) (k + 3) (2 * k + 5)) {x y : ℤ_[p]}
    (hP : padic_point_condition W x y) (hx : (p : ℤ_[p]) ^ (k + 2) ∣ x) : (p : ℤ_[p]) ^ (k + 3) ∣ y := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩⟩ := hW
  obtain ⟨u, rfl⟩ := hx
  have hE := (W.toAffine.equation_iff _ y).1 hP.1
  refine hD p y (W.a₁ * ((p : ℤ_[p]) ^ (k + 2) * u) + W.a₃) (k + 2)
    ⟨a * u + c, by linear_combination ((p : ℤ_[p]) ^ (k + 2) * u) * ha + hc⟩
    ⟨(p : ℤ_[p]) ^ (k + 1) * u ^ 3 + b * u ^ 2 + d * u + e, ?_⟩
  linear_combination hE + ((p : ℤ_[p]) ^ (k + 2) * u) ^ 2 * hb +
    ((p : ℤ_[p]) ^ (k + 2) * u) * hd + he

private lemma pow_dvd_quadratic_part (hD : padic_dvd_of_dvd_shifted_product)
    (hW : HasCoefficientOrders_1 W 1 1 (k + 3) (k + 3) (2 * k + 5)) {x y : ℤ_[p]}
    (hP : padic_point_condition W x y) (hx : (p : ℤ_[p]) ^ (k + 2) ∣ x) :
    (p : ℤ_[p]) ^ (2 * k + 6) ∣ W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  obtain ⟨v, rfl⟩ := pow_dvd_y_of_pow_dvd_x hD hW hP hx
  have hE := (W.toAffine.equation_iff x _).1 hP.1
  obtain ⟨⟨a, ha⟩, -, ⟨c, hc⟩, -, -⟩ := hW
  obtain ⟨u, rfl⟩ := hx
  refine ⟨v * (v + a * u + c) - (p : ℤ_[p]) ^ k * u ^ 3, ?_⟩
  linear_combination -hE + ((p : ℤ_[p]) ^ (k + 2) * u) * ((p : ℤ_[p]) ^ (k + 3) * v) * ha +
    ((p : ℤ_[p]) ^ (k + 3) * v) * hc

private lemma not_dvd_quadratic_derivative (h₂ : (p : ℤ_[p]) ^ 1 ∣ W.a₂)
    (h_loc_3318 : ¬ (p : ℤ_[p]) ^ (2 * k + 7) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) {x : ℤ_[p]}
    (hx : (p : ℤ_[p]) ^ (2 * k + 6) ∣ W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) :
    ¬ (p : ℤ_[p]) ^ (k + 4) ∣ 2 * W.a₂ * x + W.a₄ := by
  rintro ⟨w, hw⟩
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨g, hg⟩ := hx
  refine h_loc_3318 ⟨(p : ℤ_[p]) * w ^ 2 - 4 * b * g, ?_⟩
  linear_combination (2 * W.a₂ * x + W.a₄ + (p : ℤ_[p]) ^ (k + 4) * w) * hw - 4 * W.a₂ * hg -
    4 * (p : ℤ_[p]) ^ (2 * k + 6) * g * hb

private lemma padic_root_separation_bound (hD : padic_dvd_of_dvd_shifted_product)
    (hW : HasCoefficientOrders_1 W 1 1 (k + 3) (k + 3) (2 * k + 5))
    (h_loc_3318 : ¬ (p : ℤ_[p]) ^ (2 * k + 7) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) {A : Set ℤ_[p]}
    (hA : ∀ x ∈ A, (p : ℤ_[p]) ^ (k + 2) ∣ x)
    (hdiff : ∀ x₁ ∈ A, ∀ x₂ ∈ A, (p : ℤ_[p]) ^ (k + 4) ∣ W.a₂ * (x₁ - x₂)) :
    padic_curve_set_condition W A := by
  intro x₁ y₁ x₂ y₂ hP₁ hP₂ hx₁ hx₂
  have hy₁ := pow_dvd_y_of_pow_dvd_x hD hW hP₁ (hA x₁ hx₁)
  have hy₂ := pow_dvd_y_of_pow_dvd_x hD hW hP₂ (hA x₂ hx₂)
  have hN := not_dvd_quadratic_derivative hW.2.1 h_loc_3318
    (pow_dvd_quadratic_part hD hW hP₁ (hA x₁ hx₁))
  obtain ⟨⟨a, ha⟩, -, ⟨c, hc⟩, -, -⟩ := hW
  obtain ⟨u₁, rfl⟩ := hA x₁ hx₁
  obtain ⟨finite_index_system_data, rfl⟩ := hA x₂ hx₂
  obtain ⟨v₁, rfl⟩ := hy₁
  obtain ⟨v₂, rfl⟩ := hy₂
  refine ⟨k + 3, ⟨v₁ + v₂ + a * u₁ + c, ?_⟩, fun ⟨w, hw⟩ ↦ hN ?_⟩
  · linear_combination ((p : ℤ_[p]) ^ (k + 2) * u₁) * ha + hc
  · obtain ⟨z, hz⟩ := hdiff _ hx₁ _ hx₂
    refine ⟨w - (p : ℤ_[p]) ^ k * (u₁ ^ 2 + u₁ * finite_index_system_data + finite_index_system_data ^ 2) + z + a * v₂, ?_⟩
    linear_combination hw + hz + ((p : ℤ_[p]) ^ (k + 3) * v₂) * ha

private lemma padic_point_congruence (hD : padic_dvd_of_dvd_shifted_product)
    (hW : HasCoefficientOrders_1 W 1 1 (k + 3) (k + 3) (2 * k + 5)) {x y x₀ y₀ : ℤ_[p]}
    (hP : padic_point_condition W x y) (hx : (p : ℤ_[p]) ^ (k + 2) ∣ x) (hP₀ : padic_point_condition W x₀ y₀)
    (hx₀ : (p : ℤ_[p]) ^ (k + 2) ∣ x₀) :
    (p : ℤ_[p]) ^ (k + 3) ∣ x - x₀ ∨ (p : ℤ_[p]) ^ (k + 4) ∣ W.a₂ * (x + x₀) + W.a₄ := by
  obtain ⟨g, hg⟩ := pow_dvd_quadratic_part hD hW hP hx
  obtain ⟨g₀, hg₀⟩ := pow_dvd_quadratic_part hD hW hP₀ hx₀
  obtain ⟨t, ht⟩ := dvd_sub hx hx₀
  have hq : (p : ℤ_[p]) ^ (k + 2) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have polynomial_criterion_of_level_bounds : (p : ℤ_[p]) ^ (k + 4) ∣ t * (W.a₂ * (x + x₀) + W.a₄) := by
    refine ⟨g - g₀, mul_left_cancel₀ hq ?_⟩
    linear_combination -(W.a₂ * (x + x₀) + W.a₄) * ht + hg - hg₀
  by_cases exists_ad_nilpotent_eigenvector_of_row_pairings : (p : ℤ_[p]) ∣ t
  · left
    rw [ht, pow_succ]
    exact mul_dvd_mul_left _ exists_ad_nilpotent_eigenvector_of_row_pairings
  · exact Or.inr (PadicInt.prime_p.pow_dvd_of_dvd_mul_left _ exists_ad_nilpotent_eigenvector_of_row_pairings polynomial_criterion_of_level_bounds)

theorem local_weierstrass_prime_estimate : weierstrass_prime_criterion_4 := by
  intro hD hS h_loc_23479 p _ W n hn hn₁ hT
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨n / 2 - 1, by obtain ⟨j, rfl⟩ := hn; omega⟩
  obtain ⟨hst, h_loc_3318⟩ : HasStarOrders_1 W (2 * k + 2) ∧ SatisfiesStarCondition_1 W (2 * k + 2) := hT
  have exi_115 : ¬ Odd (2 * k + 2) := Nat.not_odd_iff_even.2 ⟨k + 1, by ring⟩
  simp only [SatisfiesStarCondition_1, exi_115, ↓reduceIte] at h_loc_3318
  replace h_loc_3318 : ¬ (p : ℤ_[p]) ^ (2 * k + 7) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ := h_loc_3318
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hst.1
  have hW : HasCoefficientOrders_1 W 1 1 (k + 3) (k + 3) (2 * k + 5) :=
    ⟨h₁, h₂, by convert h₃ using 2; omega, by convert h₄ using 2; omega, h₆⟩
  have h_loc_13610 (x y : ℤ_[p]) (hP : padic_point_condition W x y) :
      (p : ℤ_[p]) ^ 2 ∣ x + W.a₂ ∨ (p : ℤ_[p]) ^ (k + 2) ∣ x := by
    have := (hS p W (2 * k + 2) (by omega) hst x y hP).2
    convert this using 3
    omega
  have h_le_8100 := h_loc_23479 p W (2 * k + 2) (by omega) hst
  by_cases hex : ∃ x₀ y₀, padic_point_condition W x₀ y₀ ∧ (p : ℤ_[p]) ^ (k + 2) ∣ x₀
  · obtain ⟨x₀, y₀, hP₀, hx₀⟩ := hex
    refine ⟨[{x | (p : ℤ_[p]) ^ 2 ∣ x + W.a₂},
      {x | (p : ℤ_[p]) ^ (k + 2) ∣ x ∧ (p : ℤ_[p]) ^ (k + 3) ∣ x - x₀},
      {x | (p : ℤ_[p]) ^ (k + 2) ∣ x ∧ (p : ℤ_[p]) ^ (k + 4) ∣ W.a₂ * (x + x₀) + W.a₄}], [],
      ?_, by simp, ?_, by simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro A (rfl | rfl | rfl)
      · exact h_le_8100
      · refine padic_root_separation_bound hD hW h_loc_3318 (fun x hx ↦ hx.1) fun x₁ hx₁ x₂ hx₂ ↦ ?_
        rw [pow_succ, mul_comm W.a₂, ← sub_sub_sub_cancel_right x₁ x₂ x₀]
        exact mul_dvd_mul (dvd_sub hx₁.2 hx₂.2) (pow_one (p : ℤ_[p]) ▸ h₂)
      · refine padic_root_separation_bound hD hW h_loc_3318 (fun x hx ↦ hx.1) fun x₁ hx₁ x₂ hx₂ ↦ ?_
        convert dvd_sub hx₁.2 hx₂.2 using 1
        ring
    · intro x y hP
      refine Or.inl ?_
      rcases h_loc_13610 x y hP with h | h
      · exact ⟨_, List.mem_cons_self .., h⟩
      · rcases padic_point_congruence hD hW hP h hP₀ hx₀ with h' | h'
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h, h'⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h, h'⟩
  · refine ⟨[{x | (p : ℤ_[p]) ^ 2 ∣ x + W.a₂}], [], by simpa using h_le_8100, by simp, ?_, by simp⟩
    intro x y hP
    refine Or.inl ⟨_, List.mem_cons_self .., ?_⟩
    exact (h_loc_13610 x y hP).resolve_right fun h ↦ hex ⟨x, y, hP, h⟩

end Corollaries_1
