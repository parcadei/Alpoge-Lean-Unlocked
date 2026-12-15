module

public import P.SomeMemNonsingularPointsIff_M46548

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

section Translate

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) {r : R}

private theorem c_four_sq_mul_translated_b_four (hr : W.c₄ * r = 18 * W.b₆ - W.b₂ * W.b₄) :
    W.c₄ ^ 2 * (W.b₄ + r * W.b₂ + 6 * r ^ 2) = W.Δ * -72 := by
  simp only [c₄, Δ] at hr ⊢
  linear_combination ((W.b₂ ^ 2 - 24 * W.b₄) * W.b₂
      + 6 * ((W.b₂ ^ 2 - 24 * W.b₄) * r + 18 * W.b₆ - W.b₂ * W.b₄)) * hr
    - 18 * W.b₂ ^ 2 * W.b_relation

private theorem c_four_cube_mul_translated_b_six (hr : W.c₄ * r = 18 * W.b₆ - W.b₂ * W.b₄) :
    W.c₄ ^ 3 * (W.b₆ + 2 * r * W.b₄ + r ^ 2 * W.b₂ + 4 * r ^ 3) = W.Δ * (4 * W.c₆) := by
  simp only [c₄, c₆, Δ] at hr ⊢
  linear_combination (2 * (W.b₂ ^ 2 - 24 * W.b₄) ^ 2 * W.b₄
      + (W.b₂ ^ 2 - 24 * W.b₄) * W.b₂ * ((W.b₂ ^ 2 - 24 * W.b₄) * r + (18 * W.b₆ - W.b₂ * W.b₄))
      + 4 * (((W.b₂ ^ 2 - 24 * W.b₄) * r) ^ 2
        + (W.b₂ ^ 2 - 24 * W.b₄) * r * (18 * W.b₆ - W.b₂ * W.b₄)
        + (18 * W.b₆ - W.b₂ * W.b₄) ^ 2)) * hr
    + (-W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ - 216 * W.b₆) * W.b₂ ^ 2 * W.b_relation

end Translate

variable {p : ℕ} [Fact p.Prime]

private theorem is_unit_cast_prime_power {a : ℤ_[p]} (ha : ¬ (p : ℤ_[p]) ∣ a) : IsUnit a := by
  rw [← PadicInt.norm_lt_one_iff_dvd, not_lt] at ha
  exact PadicInt.isUnit_iff.2 (le_antisymm (PadicInt.norm_le_one a) ha)

private theorem is_unit_add_prime_mul {a e : ℤ_[p]} (ha : IsUnit a) (he : (p : ℤ_[p]) ∣ e) :
    IsUnit (a + e) := by
  rw [PadicInt.isUnit_iff] at ha ⊢
  rw [← PadicInt.norm_lt_one_iff_dvd] at he
  rw [PadicInt.norm_add_eq_max_of_ne (by rw [ha]; exact he.ne'), ha, max_eq_left he.le]

theorem translated_invariant_congruence : prime_valuation_condition_5 := by
  intro p _ W hΔ h_loc_1467 hc₄
  have hu : IsUnit W.c₄ := is_unit_cast_prime_power hc₄
  obtain ⟨r, hr⟩ := hu.dvd (a := 18 * W.b₆ - W.b₂ * W.b₄)
  let C : VariableChange ℤ_[p] := ⟨1, r, 0, 0⟩
  refine ⟨C, ?_⟩
  have hb₂ : (C • W).b₂ = W.b₂ + 12 * r := by simp [C, variableChange_b₂]
  have h_ne_zero_235 : (C • W).b₄ = W.b₄ + r * W.b₂ + 6 * r ^ 2 := by simp [C, variableChange_b₄]
  have h_loc_19943 : (C • W).b₆ = W.b₆ + 2 * r * W.b₄ + r ^ 2 * W.b₂ + 4 * r ^ 3 := by
    simp [C, variableChange_b₆]
  have hc : (C • W).c₄ = W.c₄ := by simp [C, variableChange_c₄]
  have h_loc_21985 : (C • W).Δ = W.Δ := by simp [C, variableChange_Δ]
  obtain ⟨β, hβ⟩ : W.Δ ∣ (C • W).b₄ := (hu.pow 2).dvd_mul_left.1
    ⟨-72, by rw [h_ne_zero_235, c_four_sq_mul_translated_b_four W hr.symm]⟩
  obtain ⟨γ, hγ⟩ : W.Δ ∣ (C • W).b₆ := (hu.pow 3).dvd_mul_left.1
    ⟨4 * W.c₆, by rw [h_loc_19943, c_four_cube_mul_translated_b_six W hr.symm]⟩
  have h_loc_15974 : IsUnit ((C • W).b₂ ^ 2) := by
    rw [show (C • W).b₂ ^ 2 = W.c₄ + 24 * (C • W).b₄ by rw [← hc, c₄]; ring]
    exact is_unit_add_prime_mul hu (dvd_mul_of_dvd_right (h_loc_1467.trans ⟨β, hβ⟩) 24)
  set z := 8 * W.Δ * β ^ 3 + 27 * γ ^ 2 - 9 * (C • W).b₂ * β * γ
  have hunit : IsUnit (-(1 + W.Δ * z)) :=
    (is_unit_add_prime_mul isUnit_one (dvd_mul_of_dvd_left h_loc_1467 z)).neg
  have hd : (C • W).Δ = -(C • W).b₂ ^ 2 * (C • W).b₈ - 8 * (C • W).b₄ ^ 3 - 27 * (C • W).b₆ ^ 2
      + 9 * (C • W).b₂ * (C • W).b₄ * (C • W).b₆ := rfl
  rw [hβ, hγ] at hd
  have key : (C • W).b₈ * (C • W).b₂ ^ 2 = W.Δ * -(1 + W.Δ * z) := by
    linear_combination hd - h_loc_21985
  have hA : Associated (C • W).b₈ W.Δ :=
    (associated_mul_unit_left _ _ h_loc_15974).symm.trans
      (by rw [key]; exact associated_mul_unit_left _ _ hunit)
  exact ⟨⟨(isUnit_pow_iff two_ne_zero).1 h_loc_15974, hA.dvd.trans ⟨β, hβ⟩, hA.dvd.trans ⟨γ, hγ⟩,
    h_loc_1467.trans hA.symm.dvd, hA.ne_zero_iff.2 hΔ⟩, hA⟩

end Corollaries_1
