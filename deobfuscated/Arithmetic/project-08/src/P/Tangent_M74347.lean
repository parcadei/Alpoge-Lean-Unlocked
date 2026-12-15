module
public import P.RootTranslationCondition_M10717

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1

open WeierstrassCurve Polynomial
open scoped Classical

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : WeierstrassCurve K}

private def Integral (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) : Prop :=
  v W.a₁ ≤ 1 ∧ v W.a₂ ≤ 1 ∧ v W.a₃ ≤ 1 ∧ v W.a₄ ≤ 1 ∧ v W.a₆ ≤ 1

private lemma nonarchimedean_add_le_of_le (wed_100 : IsNonarchimedean v) {a b : K} {c : ℝ} (ha : v a ≤ c) (hb : v b ≤ c) :
    v (a + b) ≤ c :=
  (wed_100 a b).trans (max_le ha hb)

private lemma nonarchimedean_sub_le (wed_100 : IsNonarchimedean v) {a b : K} {c : ℝ} (ha : v a ≤ c) (hb : v b ≤ c) :
    v (a - b) ≤ c := by
  rw [sub_eq_add_neg]
  exact nonarchimedean_add_le_of_le wed_100 ha (by rwa [v.map_neg])

private lemma abs_mul_le_of_left_le_one {c a : K} {A : ℝ} (hc : v c ≤ 1) (ha : v a ≤ A) : v (c * a) ≤ A := by
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg a) hc).trans ha

private lemma valuation_mul_le_1 {a b : K} {A B : ℝ} (ha : v a ≤ A) (hb : v b ≤ B) (hA : 0 ≤ A) :
    v (a * b) ≤ A * B := by
  rw [map_mul]
  exact mul_le_mul ha hb (v.nonneg b) hA

private lemma absolute_value_le_inv (wed_100 : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 :=
  wed_100.apply_natCast_le_one (by simp) (by simp)

private lemma abs_add_eq_left_of_lt (wed_100 : IsNonarchimedean v) {a b : K} (h : v b < v a) : v (a + b) = v a :=
  wed_100.add_eq_left_of_lt (fun c => v.map_neg c) h

private lemma valuation_y_sq_eq_x_cube (wed_100 : IsNonarchimedean v) (hW : Integral v W) {x y : K}
    (h : W.toAffine.Equation x y) (hx : 1 < v x) : v y ^ 2 = v x ^ 3 := by
  obtain ⟨h1, h2, h3, h4, abv_100⟩ := hW
  rw [Affine.equation_iff] at h
  have hx0 : 0 ≤ v x := v.nonneg x
  have h23 : v x ^ 2 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  have hx2 : 1 ≤ v x ^ 2 := one_le_pow₀ hx.le
  have hB : v (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) ≤ v x ^ 2 := by
    refine nonarchimedean_add_le_of_le wed_100 (nonarchimedean_add_le_of_le wed_100 ?_ ?_) (abv_100.trans hx2)
    · exact abs_mul_le_of_left_le_one h2 (by rw [map_pow])
    · exact abs_mul_le_of_left_le_one h4 (by nlinarith)
  have hR : v (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = v x ^ 3 := by
    rw [show x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ = x ^ 3 + (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) by ring,
      abs_add_eq_left_of_lt wed_100 (by rw [map_pow]; linarith), map_pow]
  have hL := congrArg v h
  rw [hR] at hL
  rcases le_or_gt (v y) (v x) with hyx | hyx
  · exfalso
    have hy0 : 0 ≤ v y := v.nonneg y
    have : v (y ^ 2 + W.a₁ * x * y + W.a₃ * y) ≤ v x ^ 2 := by
      refine nonarchimedean_add_le_of_le wed_100 (nonarchimedean_add_le_of_le wed_100 ?_ ?_) ?_
      · rw [map_pow]; exact pow_le_pow_left₀ hy0 hyx 2
      · rw [mul_assoc]; exact abs_mul_le_of_left_le_one h1 (by rw [map_mul]; nlinarith)
      · exact abs_mul_le_of_left_le_one h3 (by nlinarith)
    linarith
  · have hy1 : 1 < v y := hx.trans hyx
    have : v (y ^ 2 + W.a₁ * x * y + W.a₃ * y) = v y ^ 2 := by
      rw [show y ^ 2 + W.a₁ * x * y + W.a₃ * y = y ^ 2 + (W.a₁ * (x * y) + W.a₃ * y) by ring,
        abs_add_eq_left_of_lt wed_100, map_pow]
      rw [map_pow]
      refine lt_of_le_of_lt (nonarchimedean_add_le_of_le wed_100 (c := v x * v y) ?_ ?_) ?_
      · exact abs_mul_le_of_left_le_one h1 (by rw [map_mul])
      · exact abs_mul_le_of_left_le_one h3 (by nlinarith)
      · nlinarith
    rw [← this, hL]

private lemma large_degree_power_bounds (wed_100 : IsNonarchimedean v) (hW : Integral v W) {x y : K}
    (h : W.toAffine.Equation x y) (hx : 1 < v x) :
    y ≠ 0 ∧ v x < v y ∧ v (x / y) ^ 2 * v x = 1 ∧ v y⁻¹ = v (x / y) ^ 3 ∧ 0 < v (x / y) ∧
      v (x / y) < 1 := by
  have hs := valuation_y_sq_eq_x_cube wed_100 hW h hx
  have hx0 : 0 < v x := by linarith
  have hy0 : 0 < v y := by
    by_contra hy; have : v y = 0 := le_antisymm (not_lt.mp hy) (v.nonneg y)
    rw [this] at hs; nlinarith [pow_pos hx0 3]
  have h_loc_21860 : y ≠ 0 := fun hy => by simp [hy] at hy0
  have hxy : v x < v y := by
    by_contra hle; push Not at hle
    nlinarith [pow_le_pow_left₀ hy0.le hle 2, pow_lt_pow_right₀ hx (by norm_num : 2 < 3)]
  have h1 : v (x / y) ^ 2 * v x = 1 := by
    rw [map_div₀, div_pow, div_mul_eq_mul_div, hs, ← pow_succ, div_self (by positivity)]
  refine ⟨h_loc_21860, hxy, h1, ?_, by rw [map_div₀]; positivity, ?_⟩
  · rw [map_inv₀, map_div₀, div_pow, ← hs]
    field_simp
  · rw [map_div₀, div_lt_one hy0]; exact hxy

private lemma valuation_negation_parameter_bound (wed_100 : IsNonarchimedean v) (hW : Integral v W) {x y : K}
    (h : W.toAffine.Equation x y) (hx : 1 < v x) :
    v (x / y + x / W.toAffine.negY x y) ≤ v (x / y) ^ 2 := by
  obtain ⟨h_loc_21860, hxy, -, -, -, -⟩ := large_degree_power_bounds wed_100 hW h hx
  obtain ⟨h1, -, h3, -, -⟩ := hW
  have hc : v (W.a₁ * x + W.a₃) ≤ v x := nonarchimedean_add_le_of_le wed_100 (abs_mul_le_of_left_le_one h1 le_rfl) (h3.trans hx.le)
  have hn : W.toAffine.negY x y = -(y + (W.a₁ * x + W.a₃)) := by simp [Affine.negY]; ring
  have h_loc_21870 : v (W.toAffine.negY x y) = v y := by
    rw [hn, v.map_neg, abs_add_eq_left_of_lt wed_100 (hc.trans_lt hxy)]
  have form_nonneg_of_mem : W.toAffine.negY x y ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_loc_21870; exact h_loc_21860 (v.eq_zero.mp h_loc_21870.symm)
  have he : x / y + x / W.toAffine.negY x y = -(x * (W.a₁ * x + W.a₃)) / (y * W.toAffine.negY x y) := by
    rw [div_add_div _ _ h_loc_21860 form_nonneg_of_mem]
    congr 1
    rw [hn]; ring
  rw [he, map_div₀, v.map_neg, map_mul, map_mul, h_loc_21870, map_div₀, div_pow]
  rw [sq, sq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (v.nonneg x)) (by positivity)

private lemma weierstrass_reciprocal_equation {x y : K} (hy : y ≠ 0) (h : W.toAffine.Equation x y) :
    y⁻¹ + W.a₁ * (x / y) * y⁻¹ + W.a₃ * y⁻¹ ^ 2 - (x / y) ^ 3 - W.a₂ * (x / y) ^ 2 * y⁻¹ -
      W.a₄ * (x / y) * y⁻¹ ^ 2 - W.a₆ * y⁻¹ ^ 3 = 0 := by
  rw [Affine.equation_iff'] at h
  calc _ = (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) / y ^ 3 := by
        field_simp; ring
    _ = 0 := by rw [h, zero_div]

private lemma pow_antitone_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {m n : ℕ} (h : m ≤ n) : r ^ n ≤ r ^ m :=
  pow_le_pow_of_le_one hr0 hr.le h

private lemma weierstrass_ratio_bound (wed_100 : IsNonarchimedean v) (hW : Integral v W) {x₁ y₁ x₂ y₂ ℓ : K} {r : ℝ}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂) (hx₁ : 1 < v x₁)
    (hx₂ : 1 < v x₂) (hr₁ : v (x₁ / y₁) ≤ r) (hr₂ : v (x₂ / y₂) ≤ r) (hr : r < 1) (eva_108 : x₁ ≠ x₂)
    (hℓ : ℓ * (x₁ - x₂) = y₁ - y₂) :
    y₁ - ℓ * x₁ ≠ 0 ∧ v (ℓ / (y₁ - ℓ * x₁)) ≤ r ^ 2 ∧ v (y₁ - ℓ * x₁)⁻¹ ≤ r ^ 3 := by
  obtain ⟨hy₁, -, -, hw₁, -, -⟩ := large_degree_power_bounds wed_100 hW h₁ hx₁
  obtain ⟨hy₂, -, -, hw₂, -, -⟩ := large_degree_power_bounds wed_100 hW h₂ hx₂
  have hr0 : 0 ≤ r := (v.nonneg _).trans hr₁
  have hF₁ := weierstrass_reciprocal_equation hy₁ h₁
  have hF₂ := weierstrass_reciprocal_equation hy₂ h₂
  obtain ⟨h1, h2, h3, h4, abv_100⟩ := hW
  have hx12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr eva_108
  set z₁ := x₁ / y₁ with hz₁
  set z₂ := x₂ / y₂ with hz₂
  set w₁ := y₁⁻¹ with h_arg_12726
  set w₂ := y₂⁻¹ with h_arg_1199
  have r32 := pow_antitone_of_lt_one hr0 hr (by norm_num : 2 ≤ 3)
  have h_loc_18365 := pow_antitone_of_lt_one hr0 hr (by norm_num : 1 ≤ 2)
  rw [pow_one] at h_loc_18365
  have h_loc_13958 : v w₁ ≤ r ^ 3 := hw₁ ▸ pow_le_pow_left₀ (v.nonneg _) hr₁ 3
  have h_le_7487 : v w₂ ≤ r ^ 3 := hw₂ ▸ pow_le_pow_left₀ (v.nonneg _) hr₂ 3
  have h_le_601 : v w₁ ≤ r := h_loc_13958.trans (r32.trans h_loc_18365)
  have h_loc_5922 : v w₂ ≤ r := h_le_7487.trans (r32.trans h_loc_18365)
  have hws : v (w₁ + w₂) ≤ r := nonarchimedean_add_le_of_le wed_100 h_le_601 h_loc_5922
  have h_loc_5812 : r * r ≤ r := by nlinarith
  set B := 1 + W.a₁ * z₂ + W.a₃ * (w₁ + w₂) - W.a₂ * z₂ ^ 2 - W.a₄ * (z₂ * (w₁ + w₂)) -
    W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) with hB
  set A := W.a₁ * w₁ - (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2) - W.a₂ * ((z₁ + z₂) * w₁) - W.a₄ * w₁ ^ 2 with hA
  have hAB : (w₁ - w₂) * B = -((z₁ - z₂) * A) := by linear_combination hF₁ - hF₂
  have hB1 : v (B - 1) ≤ r := by
    have e : B - 1 = W.a₁ * z₂ + W.a₃ * (w₁ + w₂) - W.a₂ * z₂ ^ 2 - W.a₄ * (z₂ * (w₁ + w₂)) -
        W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) := by rw [hB]; ring
    rw [e]
    refine nonarchimedean_sub_le wed_100 (nonarchimedean_sub_le wed_100 (nonarchimedean_sub_le wed_100 (nonarchimedean_add_le_of_le wed_100 (abs_mul_le_of_left_le_one h1 hr₂)
      (abs_mul_le_of_left_le_one h3 hws)) (abs_mul_le_of_left_le_one h2 ?_)) (abs_mul_le_of_left_le_one h4 ?_)) (abs_mul_le_of_left_le_one abv_100 ?_)
    · rw [sq]; exact (valuation_mul_le_1 hr₂ hr₂ hr0).trans h_loc_5812
    · exact (valuation_mul_le_1 hr₂ hws hr0).trans h_loc_5812
    · refine nonarchimedean_add_le_of_le wed_100 (nonarchimedean_add_le_of_le wed_100 ?_ ?_) ?_
      · rw [sq]; exact (valuation_mul_le_1 h_le_601 h_le_601 hr0).trans h_loc_5812
      · exact (valuation_mul_le_1 h_le_601 h_loc_5922 hr0).trans h_loc_5812
      · rw [sq]; exact (valuation_mul_le_1 h_loc_5922 h_loc_5922 hr0).trans h_loc_5812
  have h_loc_21411 : v B = 1 := by
    rw [show B = 1 + (B - 1) by ring, abs_add_eq_left_of_lt wed_100 (by rw [map_one]; linarith), map_one]
  have hB0 : B ≠ 0 := fun h0 => by rw [h0, map_zero] at h_loc_21411; exact zero_ne_one h_loc_21411
  have h_lt_65 : v A ≤ r ^ 2 := by
    have hz : ∀ a b : K, v a ≤ r → v b ≤ r → v (a * b) ≤ r ^ 2 := fun a b ha hb => by
      rw [sq]; exact valuation_mul_le_1 ha hb hr0
    refine nonarchimedean_sub_le wed_100 (nonarchimedean_sub_le wed_100 (nonarchimedean_sub_le wed_100 (abs_mul_le_of_left_le_one h1 (h_loc_13958.trans r32)) ?_)
      (abs_mul_le_of_left_le_one h2 ?_)) (abs_mul_le_of_left_le_one h4 ?_)
    · refine nonarchimedean_add_le_of_le wed_100 (nonarchimedean_add_le_of_le wed_100 ?_ (hz _ _ hr₁ hr₂)) ?_
      · rw [sq]; exact hz _ _ hr₁ hr₁
      · rw [sq]; exact hz _ _ hr₂ hr₂
    · exact hz _ _ (nonarchimedean_add_le_of_le wed_100 hr₁ hr₂) h_le_601
    · rw [sq]; exact hz _ _ h_le_601 h_le_601
  have hxz₁ : x₁ = z₁ * y₁ := by rw [hz₁]; field_simp
  have hxz₂ : x₂ = z₂ * y₂ := by rw [hz₂]; field_simp
  have h_loc_22712 : z₁ - z₂ ≠ 0 := by
    intro h0
    have hw : w₁ - w₂ = 0 := by
      have := hAB; rw [h0, zero_mul, neg_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hB0
    have hy : y₁ = y₂ := inv_injective (sub_eq_zero.mp hw)
    exact eva_108 (by rw [hxz₁, hxz₂, sub_eq_zero.mp h0, hy])
  have h_le_6452 : v (w₂ - w₁) ≤ r ^ 2 * v (z₁ - z₂) := by
    have e := congrArg v hAB
    rw [map_mul, h_loc_21411, mul_one, v.map_neg, map_mul] at e
    rw [← neg_sub, v.map_neg, e, mul_comm]
    exact mul_le_mul_of_nonneg_right h_lt_65 (v.nonneg _)
  have hν : (y₁ - ℓ * x₁) * (x₁ - x₂) = x₁ * y₂ - x₂ * y₁ := by linear_combination (-x₁) * hℓ
  have hD : x₁ * y₂ - x₂ * y₁ = y₁ * y₂ * (z₁ - z₂) := by rw [hz₁, hz₂]; field_simp
  have h_loc_5653 : y₁ - ℓ * x₁ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, hD] at hν
    exact mul_ne_zero (mul_ne_zero hy₁ hy₂) h_loc_22712 hν.symm
  have h_diff_64 : z₁ - z₂ = (y₁ - ℓ * x₁) * (x₁ - x₂) / (y₁ * y₂) := by
    rw [hν, hD]; field_simp
  have h_loc_12225 : 0 < v (z₁ - z₂) := v.pos h_loc_22712
  have hl : ℓ / (y₁ - ℓ * x₁) * (z₁ - z₂) = w₂ - w₁ := by
    calc ℓ / (y₁ - ℓ * x₁) * (z₁ - z₂) = ℓ * (x₁ - x₂) / (y₁ * y₂) := by rw [h_diff_64]; field_simp
      _ = w₂ - w₁ := by rw [hℓ, h_arg_12726, h_arg_1199]; field_simp
  have hm : (y₁ - ℓ * x₁)⁻¹ * (z₁ - z₂) = (z₁ - z₂) * w₂ + z₂ * (w₂ - w₁) := by
    calc (y₁ - ℓ * x₁)⁻¹ * (z₁ - z₂) = (x₁ - x₂) / (y₁ * y₂) := by rw [h_diff_64]; field_simp
      _ = (z₁ - z₂) * w₂ + z₂ * (w₂ - w₁) := by rw [hz₁, hz₂, h_arg_12726, h_arg_1199]; field_simp; ring
  refine ⟨h_loc_5653, ?_, ?_⟩
  · have e := congrArg v hl
    rw [map_mul] at e
    have : v (ℓ / (y₁ - ℓ * x₁)) * v (z₁ - z₂) ≤ r ^ 2 * v (z₁ - z₂) := e ▸ h_le_6452
    exact le_of_mul_le_mul_right this h_loc_12225
  · have e := congrArg v hm
    rw [map_mul] at e
    have : v (y₁ - ℓ * x₁)⁻¹ * v (z₁ - z₂) ≤ r ^ 3 * v (z₁ - z₂) := by
      rw [e]
      refine nonarchimedean_add_le_of_le wed_100 ?_ ?_
      · rw [map_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h_le_7487 (v.nonneg _)
      · rw [map_mul]
        calc v z₂ * v (w₂ - w₁) ≤ r * (r ^ 2 * v (z₁ - z₂)) :=
              mul_le_mul hr₂ h_le_6452 (v.nonneg _) hr0
          _ = r ^ 3 * v (z₁ - z₂) := by ring
    exact le_of_mul_le_mul_right this h_loc_12225

private lemma tangent_1 (wed_100 : IsNonarchimedean v) (hW : Integral v W) {x y ℓ : K} {r : ℝ}
    (h : W.toAffine.Equation x y) (hx : 1 < v x) (hr₁ : v (x / y) ≤ r)
    (hd : y ≠ W.toAffine.negY x y)
    (hℓ : ℓ * (y - W.toAffine.negY x y) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) :
    y - ℓ * x ≠ 0 ∧ v (ℓ / (y - ℓ * x)) ≤ r ^ 2 ∧ v (y - ℓ * x)⁻¹ ≤ r ^ 3 := by
  obtain ⟨hy0, hxy, -, hw, -, -⟩ := large_degree_power_bounds wed_100 hW h hx
  have hs := valuation_y_sq_eq_x_cube wed_100 hW h hx
  obtain ⟨h1, h2, h3, h4, abv_100⟩ := hW
  have hdn : y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ := by simp [Affine.negY]; ring
  rw [hdn] at hℓ
  have has_matrix_derivative_at_ratio : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [← hdn]; exact sub_ne_zero.mpr hd
  rw [Affine.equation_iff] at h
  have hvy : 1 < v y := hx.trans hxy
  have hx0 : 0 ≤ v x := v.nonneg x
  have hQ : (y - ℓ * x) * (2 * y + W.a₁ * x + W.a₃) = -y ^ 2 + (-(W.a₁ * (x * y)) - 2 * (W.a₃ * y) +
      W.a₂ * x ^ 2 + 2 * (W.a₄ * x) + 3 * W.a₆) := by
    linear_combination (-x) * hℓ + 3 * h
  set R := -(W.a₁ * (x * y)) - 2 * (W.a₃ * y) + W.a₂ * x ^ 2 + 2 * (W.a₄ * x) + 3 * W.a₆ with hR
  have hc : v x * v y < v y ^ 2 := by rw [sq]; exact mul_lt_mul_of_pos_right hxy (by linarith)
  have hRb : v R ≤ v x * v y := by
    have power_growth_estimate_of_le_pow : v (2 : K) ≤ 1 := by simpa using absolute_value_le_inv wed_100 2
    have polynomial_bound_by_sixth_power : v (3 : K) ≤ 1 := by simpa using absolute_value_le_inv wed_100 3
    have hyc : v y ≤ v x * v y := le_mul_of_one_le_left (by linarith) hx.le
    have hxc : v x ≤ v x * v y := le_mul_of_one_le_right hx0 hvy.le
    refine nonarchimedean_add_le_of_le wed_100 (nonarchimedean_add_le_of_le wed_100 (nonarchimedean_add_le_of_le wed_100 (nonarchimedean_sub_le wed_100 ?_ ?_) ?_) ?_) ?_
    · rw [v.map_neg]; exact abs_mul_le_of_left_le_one h1 (by rw [map_mul])
    · exact abs_mul_le_of_left_le_one power_growth_estimate_of_le_pow (abs_mul_le_of_left_le_one h3 hyc)
    · refine abs_mul_le_of_left_le_one h2 ?_
      rw [map_pow, sq]; exact mul_le_mul_of_nonneg_left hxy.le hx0
    · exact abs_mul_le_of_left_le_one power_growth_estimate_of_le_pow (abs_mul_le_of_left_le_one h4 hxc)
    · exact abs_mul_le_of_left_le_one polynomial_bound_by_sixth_power (abv_100.trans (by nlinarith))
  have h_loc_18550 : v (-y ^ 2 + R) = v y ^ 2 := by
    rw [abs_add_eq_left_of_lt wed_100 (by rw [v.map_neg, map_pow]; linarith), v.map_neg, map_pow]
  have h_ne_zero_368 : -y ^ 2 + R ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_loc_18550; nlinarith
  have h_loc_5653 : y - ℓ * x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hQ; exact h_ne_zero_368 hQ.symm
  have h_lt_106 : 0 < v y ^ 2 := by positivity
  refine ⟨h_loc_5653, ?_, ?_⟩
  · have e : ℓ / (y - ℓ * x) = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (-y ^ 2 + R) := by
      rw [← hQ, ← hℓ, mul_div_mul_right _ _ has_matrix_derivative_at_ratio]
    have hn : v (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ≤ v x ^ 2 := by
      have power_growth_estimate_of_le_pow : v (2 : K) ≤ 1 := by simpa using absolute_value_le_inv wed_100 2
      have polynomial_bound_by_sixth_power : v (3 : K) ≤ 1 := by simpa using absolute_value_le_inv wed_100 3
      have hx1 : v x ≤ v x ^ 2 := by nlinarith
      have hy2 : v y ≤ v x ^ 2 := by nlinarith
      refine nonarchimedean_sub_le wed_100 (nonarchimedean_add_le_of_le wed_100 (nonarchimedean_add_le_of_le wed_100 ?_ ?_) (h4.trans (by nlinarith)))
        (abs_mul_le_of_left_le_one h1 hy2)
      · exact abs_mul_le_of_left_le_one polynomial_bound_by_sixth_power (by rw [map_pow])
      · rw [mul_assoc]; exact abs_mul_le_of_left_le_one power_growth_estimate_of_le_pow (abs_mul_le_of_left_le_one h2 hx1)
    rw [e, map_div₀, h_loc_18550]
    calc _ ≤ v x ^ 2 / v y ^ 2 := div_le_div_of_nonneg_right hn h_lt_106.le
      _ = v (x / y) ^ 2 := by rw [map_div₀, div_pow]
      _ ≤ r ^ 2 := pow_le_pow_left₀ (v.nonneg _) hr₁ 2
  · have e : (y - ℓ * x)⁻¹ = (2 * y + W.a₁ * x + W.a₃) / (-y ^ 2 + R) := by
      rw [← hQ, eq_div_iff (mul_ne_zero h_loc_5653 has_matrix_derivative_at_ratio)]; field_simp
    have h_loc_17015 : v (2 * y + W.a₁ * x + W.a₃) ≤ v y := by
      have power_growth_estimate_of_le_pow : v (2 : K) ≤ 1 := by simpa using absolute_value_le_inv wed_100 2
      exact nonarchimedean_add_le_of_le wed_100 (nonarchimedean_add_le_of_le wed_100 (abs_mul_le_of_left_le_one power_growth_estimate_of_le_pow le_rfl) (abs_mul_le_of_left_le_one h1 hxy.le))
        (h3.trans hvy.le)
    rw [e, map_div₀, h_loc_18550]
    calc _ ≤ v y / v y ^ 2 := div_le_div_of_nonneg_right h_loc_17015 h_lt_106.le
      _ = v y⁻¹ := by rw [map_inv₀]; field_simp
      _ ≤ r ^ 3 := hw ▸ pow_le_pow_left₀ (v.nonneg _) hr₁ 3

private lemma analytic_coordinates_of_denominator_ne_zero (wed_100 : IsNonarchimedean v) (hW : Integral v W) {x₁ x₂ x₃ y₁ y₂ ℓ : K} {r : ℝ}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hr₁ : v (x₁ / y₁) ≤ r) (hr₂ : v (x₂ / y₂) ≤ r) (hr : r < 1)
    (hν : y₁ - ℓ * x₁ ≠ 0) (hl : v (ℓ / (y₁ - ℓ * x₁)) ≤ r ^ 2) (hm : v (y₁ - ℓ * x₁)⁻¹ ≤ r ^ 3)
    (h_arg_6661 : y₂ = ℓ * x₂ + (y₁ - ℓ * x₁)) (hc₁ : x₃ = ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x₁ - x₂)
    (hc₂ : 2 * x₁ * ℓ ^ 2 + (W.a₁ * x₁ - 2 * y₁ - W.a₃) * ℓ + (-W.a₁ * y₁ + W.a₄) =
      x₁ * x₂ + x₁ * x₃ + x₂ * x₃)
    (hc₃ : -x₁ ^ 2 * ℓ ^ 2 + (2 * x₁ * y₁ + W.a₃ * x₁) * ℓ - (y₁ ^ 2 + W.a₃ * y₁ - W.a₆) =
      -(x₁ * x₂ * x₃))
    (h₃ : W.toAffine.Equation x₃ (ℓ * (x₃ - x₁) + y₁)) :
    1 < v x₃ ∧ v (x₃ / (ℓ * (x₃ - x₁) + y₁)) ≤ r ∧
      v (x₁ / y₁ + x₂ / y₂ + x₃ / (ℓ * (x₃ - x₁) + y₁)) ≤ r ^ 2 := by
  have hr0 : 0 ≤ r := (v.nonneg _).trans hr₁
  obtain ⟨h1, h2, h3, h4, abv_100⟩ := hW
  have r2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr.le
  have r32 := pow_antitone_of_lt_one hr0 hr (by norm_num : 2 ≤ 3)
  have h_loc_18365 := pow_antitone_of_lt_one hr0 hr (by norm_num : 1 ≤ 2)
  rw [pow_one] at h_loc_18365
  obtain ⟨ν, h_mem_1821⟩ : ∃ ν, ν = y₁ - ℓ * x₁ := ⟨_, rfl⟩
  rw [← h_mem_1821] at hν hl hm h_arg_6661
  have h_loc_2712 : y₁ = ℓ * x₁ + ν := by rw [h_mem_1821]; ring
  obtain ⟨y₃, h_arg_13139⟩ : ∃ y₃, y₃ = ℓ * (x₃ - x₁) + y₁ := ⟨_, rfl⟩
  rw [← h_arg_13139] at h₃ ⊢
  have h_loc_14976 : y₃ = ℓ * x₃ + ν := by rw [h_arg_13139, h_loc_2712]; ring
  subst h_arg_6661
  rw [h_loc_2712] at hc₂ hc₃
  have hP : y₁ * (ℓ * x₂ + ν) * y₃ = ν ^ 3 - W.a₂ * ℓ * ν ^ 2 + W.a₄ * ℓ ^ 2 * ν - W.a₆ * ℓ ^ 3 := by
    rw [h_loc_2712, h_loc_14976]
    linear_combination ℓ ^ 3 * hc₃ - ℓ ^ 2 * ν * hc₂ + ℓ * ν ^ 2 * hc₁
  have hN : x₁ * (ℓ * x₂ + ν) * y₃ + x₂ * y₁ * y₃ + x₃ * y₁ * (ℓ * x₂ + ν) =
      -(W.a₁ * ℓ * ν ^ 2) - W.a₂ * ν ^ 2 + W.a₃ * ℓ ^ 2 * ν + 2 * W.a₄ * ℓ * ν - 3 * W.a₆ * ℓ ^ 2 := by
    rw [h_loc_2712, h_loc_14976]
    linear_combination 3 * ℓ ^ 2 * hc₃ - 2 * ℓ * ν * hc₂ + ν ^ 2 * hc₁
  obtain ⟨α, h_loc_24502⟩ : ∃ c, c = ℓ / ν := ⟨_, rfl⟩
  obtain ⟨β, h_loc_17078⟩ : ∃ c, c = ν⁻¹ := ⟨_, rfl⟩
  rw [← h_loc_24502] at hl
  rw [← h_loc_17078] at hm
  have h_le_2146 : v (α * β) ≤ r ^ 2 := (valuation_mul_le_1 hl hm (by positivity)).trans
    (mul_le_of_le_one_right (by positivity) ((pow_antitone_of_lt_one hr0 hr (by norm_num : 0 ≤ 3)).trans
      (by norm_num)))
  have hlk : ∀ k, k ≠ 0 → v (α ^ k) ≤ r ^ 2 := fun k hk => by
    rw [map_pow]
    exact (pow_le_pow_left₀ (v.nonneg _) hl k).trans (pow_le_of_le_one (by positivity) r2 hk)
  set c₃ := 1 - W.a₂ * α + W.a₄ * α ^ 2 - W.a₆ * α ^ 3 with h_arg_5597
  set c₂ := -(W.a₁ * α) - W.a₂ * β + W.a₃ * α ^ 2 + 2 * (W.a₄ * (α * β)) -
    3 * (W.a₆ * (α ^ 2 * β)) with h_le_1428
  have hPc : y₁ * (ℓ * x₂ + ν) * y₃ = ν ^ 3 * c₃ := by
    rw [hP, h_arg_5597, h_loc_24502]; field_simp
  have h_le_2560 : x₁ * (ℓ * x₂ + ν) * y₃ + x₂ * y₁ * y₃ + x₃ * y₁ * (ℓ * x₂ + ν) = ν ^ 3 * c₂ := by
    rw [hN, h_le_1428, h_loc_24502, h_loc_17078]; field_simp
  have h_loc_6886 : v c₃ = 1 := by
    have : v (c₃ - 1) ≤ r ^ 2 := by
      rw [show c₃ - 1 = -(W.a₂ * α) + W.a₄ * α ^ 2 - W.a₆ * α ^ 3 by rw [h_arg_5597]; ring]
      refine nonarchimedean_sub_le wed_100 (nonarchimedean_add_le_of_le wed_100 ?_ (abs_mul_le_of_left_le_one h4 (hlk 2 (by norm_num))))
        (abs_mul_le_of_left_le_one abv_100 (hlk 3 (by norm_num)))
      rw [v.map_neg]; exact abs_mul_le_of_left_le_one h2 hl
    rw [show c₃ = 1 + (c₃ - 1) by ring, abs_add_eq_left_of_lt wed_100 (by rw [map_one]; linarith), map_one]
  have h_ne_zero_956 : c₃ ≠ 0 := fun h0 => by rw [h0, map_zero] at h_loc_6886; exact zero_ne_one h_loc_6886
  have h_le_6948 : v c₂ ≤ r ^ 2 := by
    have power_growth_estimate_of_le_pow : v (2 : K) ≤ 1 := by simpa using absolute_value_le_inv wed_100 2
    have polynomial_bound_by_sixth_power : v (3 : K) ≤ 1 := by simpa using absolute_value_le_inv wed_100 3
    refine nonarchimedean_sub_le wed_100 (nonarchimedean_add_le_of_le wed_100 (nonarchimedean_add_le_of_le wed_100 (nonarchimedean_sub_le wed_100 ?_ (abs_mul_le_of_left_le_one h2
      (hm.trans r32))) (abs_mul_le_of_left_le_one h3 (hlk 2 (by norm_num)))) (abs_mul_le_of_left_le_one power_growth_estimate_of_le_pow
      (abs_mul_le_of_left_le_one h4 h_le_2146))) (abs_mul_le_of_left_le_one polynomial_bound_by_sixth_power (abs_mul_le_of_left_le_one abv_100 ?_))
    · rw [v.map_neg]; exact abs_mul_le_of_left_le_one h1 hl
    · rw [sq, mul_assoc]
      exact (valuation_mul_le_1 hl h_le_2146 (by positivity)).trans
        (by nlinarith [pow_nonneg hr0 2])
  have h_le_1983 : ν ^ 3 ≠ 0 := pow_ne_zero 3 hν
  have h_ne_zero_942 : y₃ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hPc; exact mul_ne_zero h_le_1983 h_ne_zero_956 hPc.symm
  have hy₂ : ℓ * x₂ + ν ≠ 0 := hy₂
  have hS : (x₁ / y₁ + x₂ / (ℓ * x₂ + ν) + x₃ / y₃) * c₃ = c₂ := by
    have e : (x₁ / y₁ + x₂ / (ℓ * x₂ + ν) + x₃ / y₃) * (y₁ * (ℓ * x₂ + ν) * y₃) =
        x₁ * (ℓ * x₂ + ν) * y₃ + x₂ * y₁ * y₃ + x₃ * y₁ * (ℓ * x₂ + ν) := by
      rw [div_add_div _ _ hy₁ hy₂, div_add_div _ _ (mul_ne_zero hy₁ hy₂) h_ne_zero_942,
        div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hy₁ hy₂) h_ne_zero_942)]
      ring
    rw [hPc, h_le_2560] at e
    exact mul_left_cancel₀ h_le_1983 (by linear_combination e)
  have h_mem_1658 : v (x₁ / y₁ + x₂ / (ℓ * x₂ + ν) + x₃ / y₃) ≤ r ^ 2 := by
    have e := congrArg v hS
    rw [map_mul, h_loc_6886, mul_one] at e
    rw [e]; exact h_le_6948
  have h_loc_12964 : v (x₃ / y₃) ≤ r := by
    rw [show x₃ / y₃ = (x₁ / y₁ + x₂ / (ℓ * x₂ + ν) + x₃ / y₃) - x₁ / y₁ - x₂ / (ℓ * x₂ + ν) by ring]
    exact nonarchimedean_sub_le wed_100 (nonarchimedean_sub_le wed_100 (h_mem_1658.trans h_loc_18365) hr₁) hr₂
  have hw₃ : y₃⁻¹ = β - α * (x₃ / y₃) := by
    rw [h_loc_17078, h_loc_24502]; field_simp; linear_combination -h_loc_14976
  have h_lt_132 : 1 < v y₃ := by
    have : v y₃⁻¹ ≤ r ^ 3 := by
      rw [hw₃]
      refine nonarchimedean_sub_le wed_100 hm ?_
      rw [map_mul]
      calc v α * v (x₃ / y₃) ≤ r ^ 2 * r := mul_le_mul hl h_loc_12964 (v.nonneg _) (by positivity)
        _ = r ^ 3 := by ring
    rw [map_inv₀] at this
    have hpos : 0 < v y₃ := v.pos h_ne_zero_942
    exact (inv_lt_one₀ hpos).mp (this.trans_lt (pow_lt_one₀ hr0 hr (by norm_num)))
  refine ⟨?_, h_loc_12964, h_mem_1658⟩
  by_contra hle
  push Not at hle
  rw [Affine.equation_iff] at h₃
  have hR : v (x₃ ^ 3 + W.a₂ * x₃ ^ 2 + W.a₄ * x₃ + W.a₆) ≤ 1 := by
    have hx0 := v.nonneg x₃
    refine nonarchimedean_add_le_of_le wed_100 (nonarchimedean_add_le_of_le wed_100 (nonarchimedean_add_le_of_le wed_100 ?_ ?_) ?_) abv_100
    · rw [map_pow]; exact pow_le_one₀ hx0 hle
    · exact abs_mul_le_of_left_le_one h2 (by rw [map_pow]; exact pow_le_one₀ hx0 hle)
    · exact abs_mul_le_of_left_le_one h4 hle
  have hL : v (y₃ ^ 2 + W.a₁ * x₃ * y₃ + W.a₃ * y₃) = v y₃ ^ 2 := by
    rw [show y₃ ^ 2 + W.a₁ * x₃ * y₃ + W.a₃ * y₃ = y₃ ^ 2 + (W.a₁ * x₃ * y₃ + W.a₃ * y₃) by ring,
      abs_add_eq_left_of_lt wed_100, map_pow]
    rw [map_pow]
    refine lt_of_le_of_lt (nonarchimedean_add_le_of_le wed_100 (c := v y₃) ?_ (abs_mul_le_of_left_le_one h3 le_rfl)) (by nlinarith)
    rw [map_mul, map_mul]
    have hax : v W.a₁ * v x₃ ≤ 1 := by nlinarith [v.nonneg W.a₁, v.nonneg x₃]
    nlinarith [v.nonneg W.a₁, v.nonneg x₃, v.nonneg y₃]
  rw [h₃] at hL
  nlinarith

private def affine_coordinate_ratio : W.toAffine.Point → K
  | .zero => 0
  | .some x y _ => x / y

private def CountingScaleBounds (v : AbsoluteValue K ℝ) : W.toAffine.Point → Prop
  | .zero => True
  | .some x _ _ => 1 < v x

private lemma weierstrass_value_zero : affine_coordinate_ratio (0 : W.toAffine.Point) = 0 := rfl

private lemma local_parameter_add_bound (wed_100 : IsNonarchimedean v) (hW : Integral v W) {r : ℝ} (hr : r < 1)
    {P Q : W.toAffine.Point} (hP : CountingScaleBounds v P) (hQ : CountingScaleBounds v Q) (h_le_7967 : v (affine_coordinate_ratio P) ≤ r)
    (h_loc_16921 : v (affine_coordinate_ratio Q) ≤ r) : CountingScaleBounds v (P + Q) ∧ v (affine_coordinate_ratio (P + Q) - affine_coordinate_ratio P - affine_coordinate_ratio Q) ≤ r ^ 2 := by
  have hr0 : 0 ≤ r := (v.nonneg _).trans h_le_7967
  have rea_104 : 0 ≤ r ^ 2 := by positivity
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rw [← Affine.Point.zero_def, zero_add, weierstrass_value_zero, sub_zero, sub_self, map_zero]
    exact ⟨hQ, rea_104⟩
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rw [← Affine.Point.zero_def, add_zero, weierstrass_value_zero, sub_zero, sub_self, map_zero]
    exact ⟨hP, rea_104⟩
  have hx₁ : 1 < v x₁ := hP
  have hx₂ : 1 < v x₂ := hQ
  have hr₁ : v (x₁ / y₁) ≤ r := h_le_7967
  have hr₂ : v (x₂ / y₂) ≤ r := h_loc_16921
  change CountingScaleBounds v _ ∧ v (affine_coordinate_ratio _ - x₁ / y₁ - x₂ / y₂) ≤ r ^ 2
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, weierstrass_value_zero]
    refine ⟨trivial, ?_⟩
    obtain ⟨rfl, rfl⟩ := hxy
    rw [show (0 : K) - x₁ / W.toAffine.negY x₁ y₂ - x₁ / y₂ =
      -(x₁ / y₂ + x₁ / W.toAffine.negY x₁ y₂) by ring, v.map_neg]
    exact (valuation_negation_parameter_bound wed_100 hW h₂.1 hx₂).trans (pow_le_pow_left₀ (v.nonneg _) hr₂ 2)
  rw [Affine.Point.add_some hxy]
  obtain ⟨hy₁, -, -, -, -, -⟩ := large_degree_power_bounds wed_100 hW h₁.1 hx₁
  obtain ⟨hy₂, -, -, -, -, -⟩ := large_degree_power_bounds wed_100 hW h₂.1 hx₂
  have hc := Affine.addPolynomial_slope h₁.1 h₂.1 hxy
  have h₃ := Affine.equation_negAdd h₁.1 h₂.1 hxy
  obtain ⟨ℓ, h_loc_20164⟩ : ∃ ℓ, W.toAffine.slope x₁ x₂ y₁ y₂ = ℓ := ⟨_, rfl⟩
  rw [h_loc_20164] at hc h₃
  rw [Affine.addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at hc
  obtain ⟨-, -, hc₂, hc₃⟩ := Cubic.mk.inj hc
  have key : y₁ - ℓ * x₁ ≠ 0 ∧ v (ℓ / (y₁ - ℓ * x₁)) ≤ r ^ 2 ∧ v (y₁ - ℓ * x₁)⁻¹ ≤ r ^ 3 ∧
      y₂ = ℓ * x₂ + (y₁ - ℓ * x₁) := by
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have h_loc_7969 := Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
      subst hx h_loc_7969
      rw [Affine.slope_of_Y_ne rfl hy] at h_loc_20164
      have hℓ : ℓ * (y₁ - W.toAffine.negY x₁ y₁) =
          3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ := by
        rw [← h_loc_20164, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
      obtain ⟨a, b, c⟩ := tangent_1 wed_100 hW h₁.1 hx₁ hr₁ hy hℓ
      exact ⟨a, b, c, by ring⟩
    · rw [Affine.slope_of_X_ne hx] at h_loc_20164
      have hℓ : ℓ * (x₁ - x₂) = y₁ - y₂ := by rw [← h_loc_20164, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
      obtain ⟨a, b, c⟩ := weierstrass_ratio_bound wed_100 hW h₁.1 h₂.1 hx₁ hx₂ hr₁ hr₂ hr hx hℓ
      exact ⟨a, b, c, by linear_combination hℓ⟩
  obtain ⟨hν, hl, hm, h_arg_6661⟩ := key
  obtain ⟨hx₃, h_loc_12964, hS⟩ := analytic_coordinates_of_denominator_ne_zero wed_100 hW hy₁ hy₂ hr₁ hr₂ hr hν hl hm h_arg_6661 rfl hc₂ hc₃ h₃
  refine ⟨show 1 < v (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)) by rw [h_loc_20164]; exact hx₃, ?_⟩
  change v (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) /
    W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁ / y₁ - x₂ / y₂) ≤ r ^ 2
  rw [h_loc_20164, Affine.addY]
  have hn := valuation_negation_parameter_bound wed_100 hW h₃ hx₃
  rw [show W.toAffine.addX x₁ x₂ ℓ / W.toAffine.negY (W.toAffine.addX x₁ x₂ ℓ)
      (W.toAffine.negAddY x₁ x₂ y₁ ℓ) - x₁ / y₁ - x₂ / y₂ =
    (W.toAffine.addX x₁ x₂ ℓ / W.toAffine.negAddY x₁ x₂ y₁ ℓ + W.toAffine.addX x₁ x₂ ℓ /
      W.toAffine.negY (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.negAddY x₁ x₂ y₁ ℓ)) -
    (x₁ / y₁ + x₂ / y₂ + W.toAffine.addX x₁ x₂ ℓ / W.toAffine.negAddY x₁ x₂ y₁ ℓ) by ring]
  exact nonarchimedean_sub_le wed_100 (hn.trans (pow_le_pow_left₀ (v.nonneg _) h_loc_12964 2)) hS

private lemma local_parameter_nsmul_error (wed_100 : IsNonarchimedean v) (hW : Integral v W) {x y : K}
    (h : W.toAffine.Nonsingular x y) (hx : 1 < v x) (k : ℕ) :
    CountingScaleBounds v (k • Affine.Point.some x y h) ∧
      v (affine_coordinate_ratio (k • Affine.Point.some x y h) - k * (x / y)) ≤ v (x / y) ^ 2 := by
  obtain ⟨-, -, -, -, exc_101, ht⟩ := large_degree_power_bounds wed_100 hW h.1 hx
  have height_pair_one : v (x / y) ^ 2 ≤ v (x / y) := by nlinarith
  induction k with
  | zero =>
    rw [zero_smul, weierstrass_value_zero, Nat.cast_zero, zero_mul, sub_zero, map_zero]
    exact ⟨trivial, by positivity⟩
  | succ k ih =>
    rw [succ_nsmul]
    have hk : v (affine_coordinate_ratio (k • Affine.Point.some x y h)) ≤ v (x / y) := by
      rw [show affine_coordinate_ratio (k • Affine.Point.some x y h) =
        (affine_coordinate_ratio (k • Affine.Point.some x y h) - k * (x / y)) + k * (x / y) by ring]
      exact nonarchimedean_add_le_of_le wed_100 (ih.2.trans height_pair_one) (abs_mul_le_of_left_le_one (absolute_value_le_inv wed_100 k) le_rfl)
    obtain ⟨hL, hb⟩ := local_parameter_add_bound wed_100 hW ht ih.1 (show CountingScaleBounds v (Affine.Point.some x y h) from hx) hk
      (le_refl (v (x / y)))
    refine ⟨hL, ?_⟩
    have e : affine_coordinate_ratio (k • Affine.Point.some x y h + Affine.Point.some x y h) - ((k + 1 : ℕ) : K) * (x / y) =
        (affine_coordinate_ratio (k • Affine.Point.some x y h + Affine.Point.some x y h) -
          affine_coordinate_ratio (k • Affine.Point.some x y h) - affine_coordinate_ratio (Affine.Point.some x y h)) +
        (affine_coordinate_ratio (k • Affine.Point.some x y h) - k * (x / y)) := by
      change _ = _ - _ - x / y + _
      push_cast; ring
    rw [e]
    exact nonarchimedean_add_le_of_le wed_100 hb ih.2

theorem weierstrass_absolute_value_bound_3 : elliptic_height_condition := by
  intro K _ v W m x y h wed_100 h1 h2 h3 h4 abv_100 hm
  have hW : Integral v W := ⟨h1, h2, h3, h4, abv_100⟩
  have h_cont_63 : v (m : K) ≤ 1 := absolute_value_le_inv wed_100 m
  have hm0 := v.nonneg (m : K)
  rw [map_mul, map_pow]
  rcases le_or_gt (v x) 1 with hx | hx
  · have : v (m : K) ^ 2 ≤ 1 := pow_le_one₀ hm0 h_cont_63
    nlinarith [v.nonneg x]
  · obtain ⟨-, -, hsq, -, exc_101, -⟩ := large_degree_power_bounds wed_100 hW h.1 hx
    have hb := (local_parameter_nsmul_error wed_100 hW h hx m).2
    rw [hm, weierstrass_value_zero, zero_sub, v.map_neg, map_mul] at hb
    have hmt : v (m : K) ≤ v (x / y) := by
      by_contra hlt; push Not at hlt; nlinarith
    calc v (m : K) ^ 2 * v x ≤ v (x / y) ^ 2 * v x := by gcongr
      _ = 1 := hsq

end Corollaries_1.zilber_pink_conjecture_1
