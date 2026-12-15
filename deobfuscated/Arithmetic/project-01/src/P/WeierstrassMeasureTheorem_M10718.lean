module
public import P.TwoCubic_M22568

public section

namespace Corollaries_1

open MeasureTheory

private lemma two_cubic_eq_shifted_cubic (W : WeierstrassCurve ℝ) (x : ℝ) :
    twoCubic_1 W x = 4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  simp only [twoCubic_1, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma max_invariants_pos_of_discriminant_ne_zero (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  by_cases h4 : W.c₄ = 0
  · have abv_100 : W.c₆ ≠ 0 := by
      intro abv_100
      apply hΔ
      have h := W.c_relation
      rw [h4, abv_100] at h
      linarith
    exact lt_max_of_lt_right (by positivity)
  · exact lt_max_of_lt_left (by positivity)

private lemma weierstrass_interval_bound (W : WeierstrassCurve ℝ) {s x : ℝ} (hs : 0 < s)
    (h4 : |W.c₄| ≤ s ^ 4) (abv_100 : |W.c₆| ≤ s ^ 6)
    (hx : x ∈ Set.Icc (s ^ 2 - W.b₂ / 12) (2 * s ^ 2 - W.b₂ / 12)) :
    0 < twoCubic_1 W x ∧ twoCubic_1 W x ≤ 36 * s ^ 6 := by
  rw [two_cubic_eq_shifted_cubic]
  set X := x + W.b₂ / 12 with hX
  have hX1 : s ^ 2 ≤ X := by linarith [hx.1]
  have hX2 : X ≤ 2 * s ^ 2 := by linarith [hx.2]
  have det_eq_weight_two_minor : 0 < s ^ 2 := by positivity
  have h_loc_24386 : 0 < X := lt_of_lt_of_le det_eq_weight_two_minor hX1
  have hlo_110 : |W.c₄ * X| ≤ s ^ 4 * (2 * s ^ 2) := by
    rw [abs_mul, abs_of_pos h_loc_24386]
    exact mul_le_mul h4 hX2 h_loc_24386.le (by positivity)
  have h_loc_1302 := abs_le.1 hlo_110
  have h_loc_10836 := abs_le.1 abv_100
  have h_le_2326 : (s ^ 2) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ det_eq_weight_two_minor.le hX1 3
  have h_le_805 : X ^ 3 ≤ (2 * s ^ 2) ^ 3 := pow_le_pow_left₀ h_loc_24386.le hX2 3
  have h_lt_1280 : 0 < s ^ 6 := by positivity
  constructor
  · nlinarith
  · nlinarith

theorem weierstrass_measure_theorem : sharp_szpiro_conjecture_of_bound := by
  intro hInt W hΔ
  set M := max (|W.c₄| ^ 3) (W.c₆ ^ 2) with hM
  have h_lt_1269 : 0 < M := max_invariants_pos_of_discriminant_ne_zero W hΔ
  set s := M ^ (1 / 12 : ℝ) with h_arg_579
  have hs : 0 < s := Real.rpow_pos_of_pos h_lt_1269 _
  have h_loc_11355 : s ^ 12 = M := by
    rw [h_arg_579, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_1269.le]
    norm_num
  have hneg : M ^ (-(1 / 12 : ℝ)) = s⁻¹ := Real.rpow_neg h_lt_1269.le _
  have h4 : |W.c₄| ≤ s ^ 4 := by
    have h : |W.c₄| ^ 3 ≤ (s ^ 4) ^ 3 := by
      rw [← pow_mul, h_loc_11355]
      exact le_max_left _ _
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h
  have abv_100 : |W.c₆| ≤ s ^ 6 := by
    have h : |W.c₆| ^ 2 ≤ (s ^ 6) ^ 2 := by
      rw [← pow_mul, h_loc_11355, sq_abs]
      exact le_max_right _ _
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h
  set I := Set.Icc (s ^ 2 - W.b₂ / 12) (2 * s ^ 2 - W.b₂ / 12) with hI
  have hIS : I ⊆ {x : ℝ | 0 < twoCubic_1 W x} := fun x hx =>
    (weierstrass_interval_bound W hs h4 abv_100 hx).1
  have hfI : ∀ x ∈ I, (6 * s ^ 3)⁻¹ ≤ (√(twoCubic_1 W x))⁻¹ := by
    intro x hx
    obtain ⟨hpos, hle⟩ := weierstrass_interval_bound W hs h4 abv_100 hx
    apply inv_anti₀ (Real.sqrt_pos.2 hpos)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hvol : volume.real I = s ^ 2 := by
    rw [hI, Real.volume_real_Icc_of_le (by nlinarith)]
    ring
  have hei_109 : (6 * s ^ 3)⁻¹ * s ^ 2 ≤ ∫ x in I, (√(twoCubic_1 W x))⁻¹ := by
    rw [← hvol]
    exact setIntegral_ge_of_const_le_real measurableSet_Icc (by simp [hI]) hfI
      ((hInt W hΔ).mono_set hIS)
  have hmono : ∫ x in I, (√(twoCubic_1 W x))⁻¹ ≤
      ∫ x in {x : ℝ | 0 < twoCubic_1 W x}, (√(twoCubic_1 W x))⁻¹ :=
    setIntegral_mono_set (hInt W hΔ)
      (Filter.Eventually.of_forall fun x => inv_nonneg.2 (Real.sqrt_nonneg _))
      (Filter.Eventually.of_forall hIS)
  rw [real_curve_invariant, hneg]
  have hlo_102 : 1 / 3 * s⁻¹ = 2 * ((6 * s ^ 3)⁻¹ * s ^ 2) := by
    field_simp
    ring
  rw [hlo_102]
  linarith

end Corollaries_1
