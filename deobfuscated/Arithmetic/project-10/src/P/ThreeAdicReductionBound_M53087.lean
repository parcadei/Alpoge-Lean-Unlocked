module
public import P.PrimeCurveCondition_M60503

public section

namespace Corollaries_1

open ConductorCount_1 WeierstrassCurve

private lemma three_prime_in_three_adics : Prime (3 : ℤ_[3]) := by
  simpa using PadicInt.prime_p (p := 3)

private lemma three_dvd_of_dvd_mul {c : ℤ} (hc : ¬ (3 : ℤ) ∣ c) {x : ℤ_[3]}
    (h : (3 : ℤ_[3]) ∣ c * x) : (3 : ℤ_[3]) ∣ x := by
  refine (three_prime_in_three_adics.dvd_or_dvd h).resolve_left fun hc' => hc ?_
  have := (PadicInt.pow_p_dvd_int_iff (p := 3) 1 c).mp (by simpa using hc')
  simpa using this

private lemma four_mul_discriminant_expansion (W : WeierstrassCurve ℤ_[3]) :
    4 * W.Δ = -W.b₂ ^ 2 * (W.b₂ * W.b₆ - W.b₄ ^ 2) - 32 * W.b₄ ^ 3 - 108 * W.b₆ ^ 2 +
      36 * W.b₂ * W.b₄ * W.b₆ := by
  rw [Δ]
  linear_combination (-W.b₂ ^ 2) * W.b_relation

private lemma three_pow_dvd_discriminant_quotient {W : WeierstrassCurve ℤ_[3]} {x : ℤ_[3]} {k e : ℕ}
    (h : 4 * W.Δ = 3 ^ k * x) (hΔ : (3 : ℤ_[3]) ^ (k + e) ∣ W.Δ) : (3 : ℤ_[3]) ^ e ∣ x := by
  rw [← mul_dvd_mul_iff_left (pow_ne_zero k three_prime_in_three_adics.ne_zero), ← pow_add, ← h]
  exact dvd_mul_of_dvd_right hΔ 4

private lemma three_cube_not_dvd_of_unit_delta {β γ δ : ℤ_[3]} (hδ : ¬ 3 ∣ δ) :
    ¬ (3 : ℤ_[3]) ^ 3 ∣
      -3 * β ^ 2 * (β * δ - γ ^ 2) - 32 * γ ^ 3 - 36 * δ ^ 2 + 36 * β * γ * δ := by
  rintro ⟨k, hk⟩
  obtain ⟨g, rfl⟩ : 3 ∣ γ := three_prime_in_three_adics.dvd_of_dvd_pow (n := 3) (three_dvd_of_dvd_mul
    (c := 32) (by norm_num) ⟨-β ^ 2 * (β * δ - γ ^ 2) - 12 * δ ^ 2 + 12 * β * γ * δ - 9 * k,
      by push_cast; linear_combination -hk⟩)
  obtain ⟨b, rfl⟩ : 3 ∣ β := by
    have h : (3 : ℤ_[3]) ∣ β ^ 3 * δ :=
      ⟨3 * β ^ 2 * g ^ 2 - 96 * g ^ 3 - 4 * δ ^ 2 + 12 * β * g * δ - 3 * k,
        mul_left_cancel₀ three_prime_in_three_adics.ne_zero (by linear_combination -hk)⟩
    exact three_prime_in_three_adics.dvd_of_dvd_pow ((three_prime_in_three_adics.dvd_or_dvd h).resolve_right hδ)
  refine hδ (three_prime_in_three_adics.dvd_of_dvd_pow (n := 2) (three_dvd_of_dvd_mul (c := 4) (by norm_num)
    ⟨-3 * b ^ 3 * δ + 9 * b ^ 2 * g ^ 2 - 32 * g ^ 3 + 12 * b * g * δ - k, ?_⟩))
  push_cast
  exact mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) (by linear_combination -hk)

private lemma three_fourth_not_dvd_of_unit_gamma {β γ δ : ℤ_[3]} (hγ : ¬ 3 ∣ γ) :
    ¬ (3 : ℤ_[3]) ^ 4 ∣
      -9 * β ^ 3 * δ + 3 * β ^ 2 * γ ^ 2 - 32 * γ ^ 3 - 324 * δ ^ 2 + 108 * β * γ * δ := by
  rintro ⟨k, hk⟩
  exact hγ (three_prime_in_three_adics.dvd_of_dvd_pow (n := 3) (three_dvd_of_dvd_mul (c := 32) (by norm_num)
    ⟨-3 * β ^ 3 * δ + β ^ 2 * γ ^ 2 - 108 * δ ^ 2 + 36 * β * γ * δ - 27 * k,
      by push_cast; linear_combination -hk⟩))

private lemma three_cube_not_dvd_scaled_of_unit_delta {β g δ : ℤ_[3]} (hδ : ¬ 3 ∣ δ) :
    ¬ (3 : ℤ_[3]) ^ 3 ∣
      -β ^ 3 * δ + 3 * β ^ 2 * g ^ 2 - 96 * g ^ 3 - 36 * δ ^ 2 + 36 * β * g * δ := by
  rintro ⟨k, hk⟩
  obtain ⟨b, rfl⟩ : 3 ∣ β := by
    have h : (3 : ℤ_[3]) ∣ β ^ 3 * δ :=
      ⟨β ^ 2 * g ^ 2 - 32 * g ^ 3 - 12 * δ ^ 2 + 12 * β * g * δ - 9 * k,
        by linear_combination -hk⟩
    exact three_prime_in_three_adics.dvd_of_dvd_pow ((three_prime_in_three_adics.dvd_or_dvd h).resolve_right hδ)
  obtain ⟨h, rfl⟩ : 3 ∣ g := three_prime_in_three_adics.dvd_of_dvd_pow (n := 3) (three_dvd_of_dvd_mul
    (c := 32) (by norm_num) ⟨-3 * b ^ 3 * δ + 3 * b ^ 2 * g ^ 2 - 4 * δ ^ 2 + 12 * b * g * δ -
      3 * k, by push_cast; exact mul_left_cancel₀ three_prime_in_three_adics.ne_zero (by linear_combination -hk)⟩)
  refine hδ (three_prime_in_three_adics.dvd_of_dvd_pow (n := 2) (three_dvd_of_dvd_mul (c := 4) (by norm_num)
    ⟨-b ^ 3 * δ + 9 * b ^ 2 * h ^ 2 - 96 * h ^ 3 + 12 * b * h * δ - k, ?_⟩))
  push_cast
  exact mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) (by linear_combination -hk)

private lemma three_adic_curve_condition_six : prime_curve_condition_1 3 .h_arg_11857 6 := by
  intro W hW
  simp only [has_reduction_type, HasCuspAtOrigin_1, Nat.cast_ofNat] at hW ⊢
  obtain ⟨⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩, ⟨β, h₂⟩⟩, h_ne_zero_923⟩ := hW
  have hδ : ¬ (3 : ℤ_[3]) ∣ 3 * x₃ ^ 2 + 4 * x₆ := by
    rintro ⟨k, hk⟩
    obtain ⟨m, rfl⟩ := three_dvd_of_dvd_mul (c := 4) (x := x₆) (by norm_num)
      ⟨k - x₃ ^ 2, by push_cast; linear_combination hk⟩
    exact h_ne_zero_923 ⟨m, by rw [h₆]; ring⟩
  exact fun hΔ => three_cube_not_dvd_of_unit_delta (β := β) (γ := 2 * x₄ + W.a₁ * x₃) hδ
    (three_pow_dvd_discriminant_quotient (k := 3) (by rw [four_mul_discriminant_expansion, b₄, b₆, h₂, h₃, h₄, h₆]; ring) hΔ)

private lemma three_adic_curve_condition_seven : prime_curve_condition_1 3 .h_arg_12436 7 := by
  intro W hW
  simp only [has_reduction_type, HasCuspAtOrigin_1, Nat.cast_ofNat] at hW ⊢
  obtain ⟨⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, -, ⟨β, h₂⟩⟩, ⟨y₆, h₆⟩, h_loc_24234⟩ := hW
  have hγ : ¬ (3 : ℤ_[3]) ∣ 2 * x₄ + W.a₁ * x₃ := by
    rintro ⟨g, hg⟩
    have h₈ : 4 * W.b₈ = 3 ^ 3 * (β * (x₃ ^ 2 + 4 * y₆) - 3 * g ^ 2) := by
      rw [b_relation, b₄, b₆, h₂, h₃, h₄, h₆]
      linear_combination (-9 * (2 * x₄ + W.a₁ * x₃ + 3 * g)) * hg
    exact h_loc_24234 ⟨7 * (β * (x₃ ^ 2 + 4 * y₆) - 3 * g ^ 2) - W.b₈, by linear_combination 7 * h₈⟩
  exact fun hΔ => three_fourth_not_dvd_of_unit_gamma (β := β) (δ := x₃ ^ 2 + 4 * y₆) hγ
    (three_pow_dvd_discriminant_quotient (k := 3) (by rw [four_mul_discriminant_expansion, b₄, b₆, h₂, h₃, h₄, h₆]; ring) hΔ)

private lemma three_adic_curve_condition_eight : prime_curve_condition_1 3 .h_arg_4618 8 := by
  intro W hW
  simp only [has_reduction_type, HasCuspAtOrigin_1, Nat.cast_ofNat] at hW ⊢
  obtain ⟨⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, -, ⟨β, h₂⟩⟩, ⟨y₆, h₆⟩, ⟨z, h₈⟩, h_loc_19943⟩ := hW
  have h_loc_15108 : W.b₆ = 9 * (x₃ ^ 2 + 4 * y₆) := by
    rw [b₆, h₃, h₆]
    ring
  have hδ : ¬ (3 : ℤ_[3]) ∣ x₃ ^ 2 + 4 * y₆ := fun ⟨m, hm⟩ =>
    h_loc_19943 ⟨m, by rw [h_loc_15108]; linear_combination 9 * hm⟩
  obtain ⟨g, hg⟩ : (3 : ℤ_[3]) ∣ 2 * x₄ + W.a₁ * x₃ := by
    refine three_prime_in_three_adics.dvd_of_dvd_pow (n := 2) ⟨β * (x₃ ^ 2 + 4 * y₆) - 4 * z, ?_⟩
    have := W.b_relation
    rw [b₄, h_loc_15108, h₂, h₃, h₄, h₈] at this
    exact mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) (by linear_combination this)
  have h_ne_zero_235 : W.b₄ = 9 * g := by
    rw [b₄, h₃, h₄]
    linear_combination 3 * hg
  exact fun hΔ => three_cube_not_dvd_scaled_of_unit_delta (β := β) (g := g) hδ
    (three_pow_dvd_discriminant_quotient (k := 5) (by rw [four_mul_discriminant_expansion, h_ne_zero_235, h_loc_15108, h₂]; ring) hΔ)

theorem three_adic_reduction_bound : local_prime_model_condition :=
  ⟨three_adic_curve_condition_six, three_adic_curve_condition_seven, three_adic_curve_condition_eight⟩

end Corollaries_1
