module
public import P.PadicCurveRelation_M58766

public section

namespace Corollaries_1.ConductorCount_1

open WeierstrassCurve PadicInt

variable {p : ℕ} [Fact p.Prime]

private def weierstrass_auxiliary_expression_1 {R : Type*} [CommRing R] (a b c : R) : R :=
  a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2

private lemma to_zmod_eq_zero_iff_dvd {x : ℤ_[p]} : toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

private lemma to_zmod_prime : toZMod (p : ℤ_[p]) = 0 := to_zmod_eq_zero_iff_dvd.2 dvd_rfl

private lemma prime_dvd_of_pow_mul_eq_succ_mul {u v : ℤ_[p]} (k : ℕ)
    (h : (p : ℤ_[p]) ^ k * u = (p : ℤ_[p]) ^ (k + 1) * v) : (p : ℤ_[p]) ∣ u := by
  refine ⟨v, mul_left_cancel₀ (pow_ne_zero k ?_) (by rw [h]; ring)⟩
  exact_mod_cast (Fact.out : p.Prime).ne_zero

private lemma cubic_expression_congr_mod_prime {a b c a' b' c' : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a - a')
    (hb : (p : ℤ_[p]) ∣ b - b') (hc : (p : ℤ_[p]) ∣ c - c') :
    (p : ℤ_[p]) ∣ weierstrass_auxiliary_expression_1 a b c - weierstrass_auxiliary_expression_1 a' b' c' := by
  rw [← to_zmod_eq_zero_iff_dvd, map_sub] at ha hb hc ⊢
  rw [sub_eq_zero] at ha hb hc ⊢
  simp only [weierstrass_auxiliary_expression_1, map_sub, map_add, map_mul, map_pow, map_ofNat, ha, hb, hc]

private lemma translation_coefficient_formulas (W : WeierstrassCurve ℤ_[p]) (r s t : ℤ_[p]) :
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₁ = W.a₁ + 2 * s ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₂ = W.a₂ - s * W.a₁ + 3 * r - s ^ 2 ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₃ = W.a₃ + r * W.a₁ + 2 * t ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₄ =
      W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₆ =
      W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ := by
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul, and_self]

private lemma change_parameters_dvd_of_orders {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : HasCoefficientOrders_1 W 1 1 2 2 3)
    (hW' : HasCoefficientOrders_1 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 2 3) :
    (p : ℤ_[p]) ∣ r ∧ (p : ℤ_[p]) ∣ s ∧ (p : ℤ_[p]) ^ 2 ∣ t := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := translation_coefficient_formulas W r s t
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, h_loc_3071⟩, ⟨A₄, h_loc_11312⟩, ⟨h_loc_6843, h_le_7777⟩⟩ := hW
  obtain ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩, ⟨B₃, h_loc_708⟩, ⟨B₄, h_arg_9765⟩, ⟨h_loc_22802, h_arg_14710⟩⟩ := hW'
  rw [h₁, hA₁] at hB₁
  rw [h₂, hA₁, hA₂] at hB₂
  rw [h₃, hA₁, h_loc_3071] at h_loc_708
  rw [h₄, hA₁, hA₂, h_loc_3071, h_loc_11312] at h_arg_9765
  rw [h₆, hA₁, hA₂, h_loc_3071, h_loc_11312, h_le_7777] at h_arg_14710
  have e₁ := congrArg toZMod hB₁
  have e₃ := congrArg toZMod h_loc_708
  have e₄ := congrArg toZMod h_arg_9765
  have e₆ := congrArg toZMod h_arg_14710
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, to_zmod_prime] at e₁ e₃ e₄ e₆
  have hr : (p : ℤ_[p]) ∣ r := by
    rw [← to_zmod_eq_zero_iff_dvd, ← pow_eq_zero_iff (n := 4) (by norm_num)]
    linear_combination (3 * toZMod r ^ 2 + 2 * toZMod s * toZMod t) * e₄ +
      2 * toZMod s * toZMod t ^ 2 * e₁ - 8 * toZMod r * e₆ - 4 * toZMod r * toZMod t * e₃
  obtain ⟨x, rfl⟩ := hr
  have e₂ := congrArg toZMod hB₂
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, to_zmod_prime] at e₂ e₆
  have hs : (p : ℤ_[p]) ∣ s := by
    rw [← to_zmod_eq_zero_iff_dvd, ← pow_eq_zero_iff (n := 2) (by norm_num)]
    linear_combination -e₂
  have ht : (p : ℤ_[p]) ∣ t := by
    rw [← to_zmod_eq_zero_iff_dvd, ← pow_eq_zero_iff (n := 2) (by norm_num)]
    linear_combination -e₆
  obtain ⟨z, rfl⟩ := ht
  have hz : (p : ℤ_[p]) ∣ z ^ 2 := prime_dvd_of_pow_mul_eq_succ_mul 2
    (v := h_loc_6843 + x * A₄ + x ^ 2 * A₂ + x ^ 3 - z * A₃ - x * z * A₁ - h_loc_22802) (by linear_combination -h_arg_14710)
  rw [← to_zmod_eq_zero_iff_dvd, map_pow, pow_eq_zero_iff two_ne_zero,
    to_zmod_eq_zero_iff_dvd] at hz
  exact ⟨dvd_mul_right _ _, hs, by rw [pow_two]; exact mul_dvd_mul_left _ hz⟩

private lemma change_preserves_cubic_disc_divisibility {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : HasCoefficientOrders_1 W 1 1 2 2 3)
    (hW' : HasCoefficientOrders_1 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 2 3)
    (h : (p : ℤ_[p]) ^ 7 ∣ cubicDisc_1 W) :
    (p : ℤ_[p]) ^ 7 ∣ cubicDisc_1 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) := by
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := change_parameters_dvd_of_orders hW hW'
  obtain ⟨_, h₂, _, h₄, h₆⟩ := translation_coefficient_formulas W (p * x) (p * y) (p ^ 2 * z)
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, h_loc_3071⟩, ⟨A₄, h_loc_11312⟩, ⟨h_loc_6843, h_le_7777⟩⟩ := hW
  set π : ℤ_[p] := (p : ℤ_[p])
  have hD : cubicDisc_1 W = π ^ 6 * weierstrass_auxiliary_expression_1 A₂ A₄ h_loc_6843 := by
    rw [cubicDisc_1, weierstrass_auxiliary_expression_1, hA₂, h_loc_11312, h_le_7777]
    ring
  have hD' : cubicDisc_1 ((⟨1, π * x, π * y, π ^ 2 * z⟩ : VariableChange ℤ_[p]) • W) =
      π ^ 6 * weierstrass_auxiliary_expression_1 (A₂ + 3 * x + π * (-(y * A₁) - y ^ 2))
        (A₄ + 2 * x * A₂ + 3 * x ^ 2 + π * (-(y * A₃) - (z + x * y) * A₁ - 2 * y * z))
        (h_loc_6843 + x * A₄ + x ^ 2 * A₂ + x ^ 3 + π * (-(z * A₃) - z ^ 2 - x * z * A₁)) := by
    rw [cubicDisc_1, weierstrass_auxiliary_expression_1, h₂, h₄, h₆, hA₁, hA₂, h_loc_3071, h_loc_11312, h_le_7777]
    ring
  have hT : weierstrass_auxiliary_expression_1 (A₂ + 3 * x) (A₄ + 2 * x * A₂ + 3 * x ^ 2)
      (h_loc_6843 + x * A₄ + x ^ 2 * A₂ + x ^ 3) = weierstrass_auxiliary_expression_1 A₂ A₄ h_loc_6843 := by
    simp only [weierstrass_auxiliary_expression_1]
    ring
  have hp : (p : ℤ_[p]) ^ 6 ≠ 0 := pow_ne_zero 6 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [hD, pow_succ, mul_dvd_mul_iff_left hp] at h
  rw [hD', pow_succ]
  refine mul_dvd_mul_left _ ?_
  rw [← hT] at h
  refine (dvd_sub_left h).1 (cubic_expression_congr_mod_prime ?_ ?_ ?_) <;>
    exact ⟨_, add_sub_cancel_left _ _⟩

private lemma change_preserves_a_two_divisibility {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : HasCoefficientOrders_1 W 1 1 2 3 4)
    (hW' : HasCoefficientOrders_1 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 3 4)
    (h : (p : ℤ_[p]) ^ 2 ∣ W.a₂) :
    (p : ℤ_[p]) ^ 2 ∣ ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₂ := by
  have weaken {V : WeierstrassCurve ℤ_[p]} (hV : HasCoefficientOrders_1 V 1 1 2 3 4) :
      HasCoefficientOrders_1 V 1 1 2 2 3 :=
    ⟨hV.1, hV.2.1, hV.2.2.1, (pow_dvd_pow _ (by norm_num)).trans hV.2.2.2.1,
      (pow_dvd_pow _ (by norm_num)).trans hV.2.2.2.2⟩
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := change_parameters_dvd_of_orders (weaken hW) (weaken hW')
  obtain ⟨_, h₂, _, h₄, h₆⟩ := translation_coefficient_formulas W (p * x) (p * y) (p ^ 2 * z)
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, h_loc_3071⟩, ⟨A₄, h_loc_11312⟩, ⟨h_loc_6843, h_le_7777⟩⟩ := hW
  obtain ⟨-, -, -, ⟨B₄, h_arg_9765⟩, ⟨h_loc_22802, h_arg_14710⟩⟩ := hW'
  rw [h₄, hA₁, hA₂, h_loc_3071, h_loc_11312] at h_arg_9765
  rw [h₆, hA₁, hA₂, h_loc_3071, h_loc_11312, h_le_7777] at h_arg_14710
  have e₄ := prime_dvd_of_pow_mul_eq_succ_mul 2 (u := 2 * x * A₂ + 3 * x ^ 2)
    (v := B₄ - A₄ + y * A₃ + (z + x * y) * A₁ + 2 * y * z) (by linear_combination h_arg_9765)
  have e₆ := prime_dvd_of_pow_mul_eq_succ_mul 3 (u := x ^ 2 * A₂ + x ^ 3)
    (v := h_loc_22802 - h_loc_6843 - x * A₄ + z * A₃ + z ^ 2 + x * z * A₁) (by linear_combination h_arg_14710)
  rw [← to_zmod_eq_zero_iff_dvd] at e₄ e₆
  simp only [map_add, map_mul, map_pow, map_ofNat] at e₄ e₆
  have hx : (p : ℤ_[p]) ∣ x := by
    rw [← to_zmod_eq_zero_iff_dvd, ← pow_eq_zero_iff (n := 3) (by norm_num)]
    linear_combination toZMod x * e₄ - 2 * e₆
  obtain ⟨w, rfl⟩ := hx
  rw [h₂, hA₁, show ∀ a : ℤ_[p], a - p * y * (p ^ 1 * A₁) + 3 * (p * (p * w)) - (p * y) ^ 2 =
    a + p ^ 2 * (3 * w - y * A₁ - y ^ 2) from fun _ => by ring]
  exact dvd_add h (dvd_mul_right _ _)

theorem weierstrass_change_divisibility : curve_prime_invariant_condition := by
  intro p _ W W' ⟨r, s, t, hW'⟩
  subst hW'
  exact ⟨change_preserves_cubic_disc_divisibility, change_preserves_a_two_divisibility⟩

end Corollaries_1.ConductorCount_1
