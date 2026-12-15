module

public import P.CurveOfInvariants_M50496

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces

open WeierstrassCurve
open scoped Classical

namespace torsion_abscissa_bound

variable {K : Type} [Field K]

lemma nonsingular_of_change_coordinates {c₄ c₆ t x y : K} (ht : t ≠ 0)
    (h : (curve_of_invariants c₄ c₆).toAffine.Nonsingular x y) :
    (curve_of_invariants (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.Nonsingular (t ^ 2 * x) (t ^ 3 * y) := by
  rw [Affine.nonsingular_iff] at h ⊢
  obtain ⟨he, hd⟩ := h
  rw [Affine.equation_iff] at he ⊢
  simp only [curve_of_invariants] at he hd ⊢
  refine ⟨by linear_combination t ^ 6 * he, ?_⟩
  rcases hd with hd | hd
  · left
    intro h'
    apply hd
    apply mul_left_cancel₀ (pow_ne_zero 4 ht)
    linear_combination h'
  · right
    intro h'
    apply hd
    apply mul_left_cancel₀ (pow_ne_zero 3 ht)
    linear_combination h'

lemma affine_slope_scale {c₄ c₆ t x₁ x₂ y₁ y₂ : K} (ht : t ≠ 0) :
    (curve_of_invariants (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.slope (t ^ 2 * x₁) (t ^ 2 * x₂) (t ^ 3 * y₁)
      (t ^ 3 * y₂) = t * (curve_of_invariants c₄ c₆).toAffine.slope x₁ x₂ y₁ y₂ := by
  have h2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have h3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
  by_cases hx : x₁ = x₂
  · have hx' : t ^ 2 * x₁ = t ^ 2 * x₂ := by rw [hx]
    by_cases hy : y₁ = (curve_of_invariants c₄ c₆).toAffine.negY x₂ y₂
    · have hy' : t ^ 3 * y₁ =
          (curve_of_invariants (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.negY (t ^ 2 * x₂) (t ^ 3 * y₂) := by
        rw [hy]; simp only [Affine.negY, curve_of_invariants]; ring
      rw [Affine.slope_of_Y_eq hx' hy', Affine.slope_of_Y_eq hx hy, mul_zero]
    · have hy' : t ^ 3 * y₁ ≠
          (curve_of_invariants (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.negY (t ^ 2 * x₂) (t ^ 3 * y₂) := by
        intro h
        refine hy (mul_left_cancel₀ h3 ?_)
        simp only [Affine.negY, curve_of_invariants] at   h ⊢
        linear_combination h
      rw [Affine.slope_of_Y_ne hx' hy', Affine.slope_of_Y_ne hx hy]
      simp only [Affine.negY, curve_of_invariants]
      rw [show 3 * (t ^ 2 * x₁) ^ 2 + 2 * 0 * (t ^ 2 * x₁) + -27 * (c₄ * t ^ 4) - 0 * (t ^ 3 * y₁) =
          t ^ 3 * (t * (3 * x₁ ^ 2 + 2 * 0 * x₁ + -27 * c₄ - 0 * y₁)) by ring,
        show t ^ 3 * y₁ - (-(t ^ 3 * y₁) - 0 * (t ^ 2 * x₁) - 0) =
          t ^ 3 * (y₁ - (-y₁ - 0 * x₁ - 0)) by ring, mul_div_mul_left _ _ h3, mul_div_assoc]
  · have hx' : t ^ 2 * x₁ ≠ t ^ 2 * x₂ := fun h => hx (mul_left_cancel₀ h2 h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx,
      show t ^ 3 * y₁ - t ^ 3 * y₂ = t ^ 2 * (t * (y₁ - y₂)) by ring,
      show t ^ 2 * x₁ - t ^ 2 * x₂ = t ^ 2 * (x₁ - x₂) by ring, mul_div_mul_left _ _ h2, mul_div_assoc]

noncomputable def scale_weierstrass_point (c₄ c₆ : K) {t : K} (ht : t ≠ 0) :
    (curve_of_invariants c₄ c₆).toAffine.Point → (curve_of_invariants (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (t ^ 2 * x) (t ^ 3 * y) (nonsingular_of_change_coordinates ht h)

lemma scale_weierstrass_point_add (c₄ c₆ : K) {t : K} (ht : t ≠ 0) (P Q : (curve_of_invariants c₄ c₆).toAffine.Point) :
    scale_weierstrass_point c₄ c₆ ht (P + Q) = scale_weierstrass_point c₄ c₆ ht P + scale_weierstrass_point c₄ c₆ ht Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  · have h2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    have h3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
    by_cases hxy : x₁ = x₂ ∧ y₁ = (curve_of_invariants c₄ c₆).toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      simp only [scale_weierstrass_point]
      rw [Affine.Point.add_of_Y_eq (by rw [hxy.1]) (by
        rw [hxy.2]; simp only [Affine.negY, curve_of_invariants]; ring)]
      rfl
    · rw [Affine.Point.add_some hxy]
      have hxy' : ¬(t ^ 2 * x₁ = t ^ 2 * x₂ ∧
          t ^ 3 * y₁ = (curve_of_invariants (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.negY (t ^ 2 * x₂) (t ^ 3 * y₂)) := by
        rintro ⟨hx, hy⟩
        refine hxy ⟨mul_left_cancel₀ h2 hx, mul_left_cancel₀ h3 ?_⟩
        simp only [Affine.negY, curve_of_invariants] at hy ⊢
        linear_combination hy
      simp only [scale_weierstrass_point]
      rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, affine_slope_scale ht]
      simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, curve_of_invariants]
      constructor <;> ring

noncomputable def scale_weierstrass_points (c₄ c₆ : K) {t : K} (ht : t ≠ 0) :
    (curve_of_invariants c₄ c₆).toAffine.Point →+ (curve_of_invariants (c₄ * t ^ 4) (c₆ * t ^ 6)).toAffine.Point :=
  AddMonoidHom.mk' (scale_weierstrass_point c₄ c₆ ht) (scale_weierstrass_point_add c₄ c₆ ht)

lemma nat_cast_le_one_of_nonarchimedean {v : AbsoluteValue K ℝ} (wed_100 : IsNonarchimedean v) (n : ℕ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) wed_100

lemma torsion_coordinate_valuation (hT : elliptic_height_condition) {v : AbsoluteValue K ℝ}
    (wed_100 : IsNonarchimedean v) {a b x y : K} {m : ℕ} (h : (curve_of_invariants a b).toAffine.Nonsingular x y)
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hP : m • (.some x y h : (curve_of_invariants a b).toAffine.Point) = 0) :
    v ((m : K) ^ 2 * x) ≤ 1 := by
  have h_loc_8971 : v (27 : K) ≤ 1 := by exact_mod_cast nat_cast_le_one_of_nonarchimedean wed_100 27
  have h_loc_16838 : v (54 : K) ≤ 1 := by exact_mod_cast nat_cast_le_one_of_nonarchimedean wed_100 54
  refine hT K v (curve_of_invariants a b) m x y h wed_100 ?_ ?_ ?_ ?_ ?_ hP <;>
    simp only [curve_of_invariants, map_zero, zero_le_one, map_mul, AbsoluteValue.map_neg]
  · nlinarith [v.nonneg (27 : K), v.nonneg a]
  · nlinarith [v.nonneg (54 : K), v.nonneg b]

end torsion_abscissa_bound

open torsion_abscissa_bound in
theorem torsion_x_bound : torsion_abscissa_bound := by
  intro hT K _ v c₄ c₆ x y m h wed_100 hc _ hP
  have hsq : c₆ ^ 2 = c₄ ^ 3 + -1728 := by linear_combination -hc
  have h1728 : v (1728 : K) ≤ 1 := by exact_mod_cast nat_cast_le_one_of_nonarchimedean wed_100 1728
  by_cases hlo_110 : v c₄ ≤ 1
  · have h_loc_21023 : v c₆ ≤ 1 := by
      have abv_100 : v c₆ ^ 2 ≤ 1 := by
        rw [← map_pow, hsq]
        refine (wed_100 _ _).trans (max_le ?_ ?_)
        · rw [map_pow]; exact pow_le_one₀ (v.nonneg _) hlo_110
        · rwa [AbsoluteValue.map_neg]
      nlinarith [v.nonneg c₆]
    exact (torsion_coordinate_valuation hT wed_100 h hlo_110 h_loc_21023 hP).trans (le_max_left _ _)
  · replace hlo_110 := lt_of_not_ge hlo_110
    set a := v c₄ with ha
    have h_le_5589 : v c₆ ^ 2 = a ^ 3 := by
      rw [← map_pow, hsq, ← map_pow]
      refine IsNonarchimedean.add_eq_left_of_lt (fun z => AbsoluteValue.map_neg v z) ?_ wed_100
      rw [AbsoluteValue.map_neg, map_pow]
      exact h1728.trans_lt (one_lt_pow₀ hlo_110 (by norm_num))
    set b := v c₆ with hb
    have ha0 : 0 < a := zero_lt_one.trans hlo_110
    have hb1 : 1 ≤ b := by nlinarith [v.nonneg c₆, one_lt_pow₀ hlo_110 (n := 3) (by norm_num)]
    have h_ne_zero_486 : c₄ ≠ 0 := fun h0 => by rw [h0, map_zero] at ha; linarith
    have h_ne_zero_655 : c₆ ≠ 0 := fun h0 => by rw [h0, map_zero] at hb; linarith
    have ht : c₄ / c₆ ≠ 0 := div_ne_zero h_ne_zero_486 h_ne_zero_655
    have hvt : v (c₄ / c₆) ^ 2 = a⁻¹ := by
      rw [map_div₀, div_pow, h_le_5589, ← ha]
      field_simp
    have hP' : m • (.some _ _ (nonsingular_of_change_coordinates ht h) :
        (curve_of_invariants (c₄ * (c₄ / c₆) ^ 4) (c₆ * (c₄ / c₆) ^ 6)).toAffine.Point) = 0 := by
      have := map_nsmul (scale_weierstrass_points c₄ c₆ ht) m (.some x y h)
      rw [hP, map_zero] at this
      exact this.symm
    have hA : v (c₄ * (c₄ / c₆) ^ 4) ≤ 1 := by
      rw [map_mul, map_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hvt, ← ha]
      rw [show a * (a⁻¹) ^ 2 = a⁻¹ by field_simp]
      exact inv_le_one_of_one_le₀ hlo_110.le
    have hB : v (c₆ * (c₄ / c₆) ^ 6) ≤ 1 := by
      rw [map_mul, map_pow, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hvt, ← hb]
      have : b * (a⁻¹) ^ 3 = b⁻¹ := by
        field_simp
        nlinarith [h_le_5589]
      rw [this]
      exact inv_le_one_of_one_le₀ hb1
    have key := torsion_coordinate_valuation hT wed_100 (nonsingular_of_change_coordinates ht h) hA hB hP'
    rw [show ((m : K) ^ 2 * ((c₄ / c₆) ^ 2 * x)) = ((m : K) ^ 2 * x) * (c₄ / c₆) ^ 2 by ring,
      map_mul, map_pow, hvt] at key
    refine le_trans ?_ (le_max_right _ _)
    have := mul_le_mul_of_nonneg_right key ha0.le
    rwa [mul_assoc, inv_mul_cancel₀ ha0.ne', mul_one, one_mul] at this

end Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces
