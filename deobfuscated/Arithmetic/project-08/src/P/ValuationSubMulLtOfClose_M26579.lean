module
public import P.LocalFieldTower_M61855

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace DedekindWeierstrass_1

section Cases

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

omit [Algebra F L] in
private lemma valuation_lt_one_or_of_mul_2 {a b : L} (ha : w.valuation L a ≤ 1) (hb : w.valuation L b ≤ 1)
    (h : w.valuation L (a * b) < 1) : w.valuation L a < 1 ∨ w.valuation L b < 1 := by
  by_contra hc
  simp only [not_or, not_lt] at hc
  have e1 := le_antisymm ha hc.1
  have e2 := le_antisymm hb hc.2
  rw [map_mul, e1, e2, one_mul] at h
  exact lt_irrefl _ h

omit [Algebra F L] in
private lemma valuation_sub_mul_lt_of_close {a b c r s : L} (h1 : w.valuation L (c - r * a) < w.valuation L b)
    (h2 : w.valuation L (r - s) < 1) (ha : w.valuation L a ≤ w.valuation L b)
    (hb : w.valuation L b ≠ 0) : w.valuation L (c - s * a) < w.valuation L b := by
  have e : c - s * a = (c - r * a) + (r - s) * a := by ring
  rw [e]
  refine Valuation.map_add_lt _ h1 ?_
  rw [map_mul]
  calc w.valuation L (r - s) * w.valuation L a
        ≤ w.valuation L (r - s) * w.valuation L b := mul_le_mul' le_rfl ha
    _ < 1 * w.valuation L b := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 hb)
    _ = w.valuation L b := one_mul _

private lemma inertia_eigenvalue_estimate {σ : L ≃ₐ[F] L} (hσ : prime_stabilizer_condition w σ) {z r : L}
    (hz : w.valuation L z ≤ 1) (hr : σ z = r * z) : w.valuation L (z * (r - 1)) < 1 := by
  have := hσ z hz
  rwa [hr, show r * z - z = z * (r - 1) by ring] at this

omit [Algebra F L] in
private lemma valuation_lt_one_of_unit_mul {u a : L} (hu : w.valuation L u = 1)
    (h : w.valuation L (u * a) < 1) : w.valuation L a < 1 := by
  rwa [map_mul, hu, one_mul] at h

omit [Algebra F L] in
private lemma valuation_sub_add_le_one {a b : L} (ha : w.valuation L a ≤ 1) (hb : w.valuation L b ≤ 1) :
    w.valuation L (a - b) ≤ 1 ∧ w.valuation L (a + b) ≤ 1 :=
  ⟨le_trans (Valuation.map_sub _ _ _) (max_le ha hb),
    le_trans (Valuation.map_add _ _ _) (max_le ha hb)⟩

private lemma stabilizer_torsion_coordinate_bound (hI : elliptic_discriminant_condition_3) (blo_104 : weierstrass_condition)
    (hG : LocalFieldTower w (W.baseChange L) p) {σ : L ≃ₐ[F] L} (hσ : prime_stabilizer_condition w σ)
    (P₀ : (W.baseChange L).toAffine.Point) (hP₀ : p • P₀ = 0) (h_ne_zero_807 : P₀ ≠ 0)
    (h_le_5730 : w.valuation L (normalized_x_coordinate_1 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (S : (W.baseChange L).toAffine.Point) (hS : p • S = 0) (h_le_2334 : (galois_point_hom W σ S).xRep ≠ S.xRep)
    (h1 : w.valuation L (normalized_x_coordinate_1 _ (galois_point_hom W σ P₀) / normalized_x_coordinate_1 _ P₀ - 1) < 1)
    (hχ : w.valuation L (weierstrass_y_derivative _ (galois_point_hom W σ P₀) / weierstrass_y_derivative _ P₀ - 1) < 1 ∨
      w.valuation L (weierstrass_y_derivative _ (galois_point_hom W σ P₀) / weierstrass_y_derivative _ P₀ + 1) < 1) : False := by
  have h_ne_zero_829 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hS0 : S ≠ 0 := by rintro rfl; exact h_le_2334 (by rw [map_zero])
  have h_ne_zero_370 : galois_point_hom W σ S ≠ 0 := galois_point_hom_ne_zero W σ hS0
  have h_loc_10511 : p • galois_point_hom W σ S = 0 := by rw [← map_nsmul, hS, map_zero]
  have h_mem_2286 := torsion_y_derivative_fourth_pow_valuation hI blo_104 hG P₀ hP₀ h_ne_zero_807
  have h_ne_zero_246 : w.valuation L (normalized_x_coordinate_1 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_le_5730; exact h_ne_zero_829 h_le_5730.symm
  have hlt_103 : w.valuation L (weierstrass_y_derivative _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_mem_2286; exact h_ne_zero_829 h_mem_2286.symm
  have h_loc_23074 : w.valuation L (normalized_x_coordinate_1 _ S) ≤ w.valuation L (normalized_x_coordinate_1 _ P₀) :=
    le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le
      (by rw [h_le_5730]; exact (coordinate_valuations_le_discriminant hI hG S hS).1)
  have h_le_8482 : w.valuation L (weierstrass_y_derivative _ S) ≤ w.valuation L (weierstrass_y_derivative _ P₀) :=
    le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le
      (by rw [h_mem_2286]; exact (coordinate_valuations_le_discriminant hI hG S hS).2)
  have hX := valuation_sub_mul_lt_of_close (normalized_x_valuation_comparison hI hG hσ P₀ h_le_5730 S hS) h1 h_loc_23074 h_ne_zero_246
  rw [one_mul] at hX
  have h_le_6370 : w.valuation L (normalized_x_coordinate_1 _ (galois_point_hom W σ S) - normalized_x_coordinate_1 _ S) ^ 6 <
      w.valuation L (W.baseChange L).Δ := by
    rw [← h_le_5730]; exact pow_lt_pow_left₀ hX zero_le (by norm_num)
  rcases hχ with hc | hc
  · have hY := valuation_sub_mul_lt_of_close (torsion_point_relation hI blo_104 hG hσ P₀ hP₀ h_ne_zero_807 S hS) hc h_le_8482 hlt_103
    rw [one_mul] at hY
    have h_lt_904 : w.valuation L (weierstrass_y_derivative _ (galois_point_hom W σ S) - weierstrass_y_derivative _ S) ^ 4 <
        w.valuation L (W.baseChange L).Δ := by
      rw [← h_mem_2286]; exact pow_lt_pow_left₀ hY zero_le (by norm_num)
    exact h_le_2334 (by rw [weierstrass_coordinate_proximity blo_104 hG _ _ h_loc_10511 hS h_ne_zero_370 hS0 h_le_6370 h_lt_904])
  · have hY := valuation_sub_mul_lt_of_close (s := -1) (torsion_point_relation hI blo_104 hG hσ P₀ hP₀ h_ne_zero_807 S hS)
      (by rwa [sub_neg_eq_add]) h_le_8482 hlt_103
    have e : weierstrass_y_derivative _ (galois_point_hom W σ S) - (-1) * weierstrass_y_derivative _ S =
        weierstrass_y_derivative _ (galois_point_hom W σ S) - weierstrass_y_derivative _ (-S) := by
      rw [(weierstrass_coordinates_neg _ S).2]; ring
    rw [e] at hY
    have h_lt_904 : w.valuation L (weierstrass_y_derivative _ (galois_point_hom W σ S) - weierstrass_y_derivative _ (-S)) ^ 4 <
        w.valuation L (W.baseChange L).Δ := by
      rw [← h_mem_2286]; exact pow_lt_pow_left₀ hY zero_le (by norm_num)
    have h_le_5060 : w.valuation L (normalized_x_coordinate_1 _ (galois_point_hom W σ S) - normalized_x_coordinate_1 _ (-S)) ^ 6 <
        w.valuation L (W.baseChange L).Δ := by rw [(weierstrass_coordinates_neg _ S).1]; exact h_le_6370
    have := weierstrass_coordinate_proximity blo_104 hG _ _ h_loc_10511 (by rw [smul_neg, hS, neg_zero]) h_ne_zero_370
      (neg_ne_zero.2 hS0) h_le_5060 h_lt_904
    exact h_le_2334 (by rw [this, Affine.Point.xRep_neg])

end Cases

section h_arg_11338

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

private lemma stabilizer_discriminant_scaling (hG : LocalFieldTower w (W.baseChange L) p) {σ : L ≃ₐ[F] L}
    (hσ : prime_stabilizer_condition w σ) {h_loc_13854 η α χ : L} (h_ne_zero_246 : h_loc_13854 ≠ 0) (hlt_103 : η ≠ 0)
    (h_le_5730 : w.valuation L h_loc_13854 ^ 6 = w.valuation L (W.baseChange L).Δ)
    (h_mem_2286 : w.valuation L η ^ 4 = w.valuation L (W.baseChange L).Δ)
    (h_loc_19902 : σ h_loc_13854 = α * h_loc_13854) (h_loc_1997 : σ η = χ * η)
    (projection_intertwines_matrix : w.valuation L (α - 1) < 1 →
      (w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1) → False)
    (ξ : L) (hξ : IsPrimitiveRoot ξ 12) :
    (w.valuation L (α + 1) < 1 ∧ w.valuation L (χ ^ 2 + 1) < 1 ∧
      w.valuation L (W.baseChange L).c₄ ^ 3 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv_1 (W.baseChange L) - 1728) < 1) ∨
    (∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧ w.valuation L (α - θ) < 1 ∧
      (w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1) ∧
      w.valuation L (W.baseChange L).c₆ ^ 2 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv_1 (W.baseChange L)) < 1) := by
  obtain ⟨-, -, -, hlo_110, h_loc_21023, -⟩ := galois_fixes_curve_coefficients W σ
  set E := W.baseChange L with hE
  have hΔ := hG.hΔ
  have h_ne_zero_829 : w.valuation L E.Δ ≠ 0 := by simpa using hΔ
  have h_ne_zero_698 : w.valuation L h_loc_13854 ≠ 0 := by simpa using h_ne_zero_246
  have h_ne_zero_1068 : w.valuation L η ≠ 0 := by simpa using hlt_103
  obtain ⟨h2, h3, -⟩ := valuation_units_of_six_unit w p hG.abv_100
  have h_loc_5505 : w.valuation L (σ h_loc_13854) = w.valuation L h_loc_13854 :=
    (pow_left_inj₀ zero_le zero_le (n := 6) (by norm_num)).1
      (by rw [h_le_5730]; exact valuation_pow_galois_invariant W hσ hΔ h_le_5730)
  have h_loc_20545 : w.valuation L (σ η) = w.valuation L η :=
    (pow_left_inj₀ zero_le zero_le (n := 4) (by norm_num)).1
      (by rw [h_mem_2286]; exact valuation_pow_galois_invariant W hσ hΔ h_mem_2286)
  have h_loc_731 : w.valuation L α = 1 := by
    rw [h_loc_19902, map_mul] at h_loc_5505
    calc w.valuation L α = w.valuation L α * w.valuation L h_loc_13854 / w.valuation L h_loc_13854 := by
          rw [mul_div_assoc, div_self h_ne_zero_698, mul_one]
      _ = 1 := by rw [h_loc_5505, div_self h_ne_zero_698]
  have h_loc_2353 : w.valuation L χ = 1 := by
    rw [h_loc_1997, map_mul] at h_loc_20545
    calc w.valuation L χ = w.valuation L χ * w.valuation L η / w.valuation L η := by
          rw [mul_div_assoc, div_self h_ne_zero_1068, mul_one]
      _ = 1 := by rw [h_loc_20545, div_self h_ne_zero_1068]
  have h_le_4882 : χ ≠ 0 := by intro h; rw [h, map_zero] at h_loc_2353; exact zero_ne_one h_loc_2353
  have h_loc_21822 : w.valuation L (χ ^ 2) = 1 := by rw [map_pow, h_loc_2353, one_pow]
  have h_loc_4887 : w.valuation L (1728 : L) = 1 := by
    rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have h_lt_65 : w.valuation L (h_loc_13854 ^ 3 / η ^ 2) = 1 := by
    have : w.valuation L h_loc_13854 ^ 3 = w.valuation L η ^ 2 :=
      (pow_left_inj₀ zero_le zero_le (n := 2) (by norm_num)).1
        (by rw [← pow_mul, ← pow_mul]; norm_num; rw [h_le_5730, h_mem_2286])
    rw [map_div₀, map_pow, map_pow, this, div_self (pow_ne_zero _ h_ne_zero_1068)]
  have hrel : E.c₄ ^ 3 / E.Δ - E.c₆ ^ 2 / E.Δ = 1728 := by
    rw [div_sub_div_same, ← E.c_relation, mul_div_assoc, div_self hΔ, mul_one]
  have h_le_771 : w.valuation L (E.c₄ ^ 3 / E.Δ) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hG.hc zero_le
  have h_loc_2970 : w.valuation L (E.c₆ ^ 2 / E.Δ) ≤ 1 := by
    have e : E.c₆ ^ 2 / E.Δ = E.c₄ ^ 3 / E.Δ - 1728 := by rw [← hrel]; ring
    rw [e]; exact (valuation_sub_add_le_one h_le_771 h_loc_4887.le).1
  have hunit : w.valuation L (E.Δ / η ^ 4) = 1 := by
    rw [map_div₀, map_pow, h_mem_2286, div_self h_ne_zero_829]
  have h_loc_4856 : w.valuation L (E.c₄ * h_loc_13854 / η ^ 2) ^ 3 = w.valuation L (E.c₄ ^ 3 / E.Δ) := by
    rw [← map_pow, show (E.c₄ * h_loc_13854 / η ^ 2) ^ 3 =
        E.c₄ ^ 3 / E.Δ * (E.Δ / η ^ 4) * (h_loc_13854 ^ 3 / η ^ 2) by field_simp,
      map_mul, map_mul, h_lt_65, hunit, mul_one, mul_one]
  have h_loc_1476 : w.valuation L (E.c₆ / η ^ 2) ^ 2 = w.valuation L (E.c₆ ^ 2 / E.Δ) := by
    rw [← map_pow, show (E.c₆ / η ^ 2) ^ 2 = E.c₆ ^ 2 / E.Δ * (E.Δ / η ^ 4) by field_simp,
      map_mul, hunit, mul_one]
  have h_le_8287 : w.valuation L (E.c₄ * h_loc_13854 / η ^ 2) ≤ 1 :=
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) zero_le (by rw [h_loc_4856, one_pow]; exact h_le_771)
  have h_le_578 : w.valuation L (E.c₆ / η ^ 2) ≤ 1 :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [h_loc_1476, one_pow]; exact h_loc_2970)
  have analytic_germ_condition_holds : w.valuation L (α ^ 3 - χ ^ 2) < 1 := by
    have hr : σ (h_loc_13854 ^ 3 / η ^ 2) = α ^ 3 / χ ^ 2 * (h_loc_13854 ^ 3 / η ^ 2) := by
      rw [map_div₀, map_pow, map_pow, h_loc_19902, h_loc_1997]; field_simp
    have := valuation_lt_one_of_unit_mul h_lt_65 (inertia_eigenvalue_estimate hσ h_lt_65.le hr)
    rw [show α ^ 3 - χ ^ 2 = χ ^ 2 * (α ^ 3 / χ ^ 2 - 1) by field_simp, map_mul, h_loc_21822, one_mul]
    exact this
  have hb : w.valuation L (E.c₆ / η ^ 2 * (1 - χ ^ 2)) < 1 := by
    have hr : σ (E.c₆ / η ^ 2) = 1 / χ ^ 2 * (E.c₆ / η ^ 2) := by
      rw [map_div₀, map_pow, h_loc_1997, h_loc_21023]; field_simp
    have := inertia_eigenvalue_estimate hσ h_le_578 hr
    rw [show E.c₆ / η ^ 2 * (1 - χ ^ 2) = χ ^ 2 * (E.c₆ / η ^ 2 * (1 / χ ^ 2 - 1)) by
      field_simp, map_mul, h_loc_21822, one_mul]
    exact this
  have hc : w.valuation L (E.c₄ * h_loc_13854 / η ^ 2 * (α - χ ^ 2)) < 1 := by
    have hr : σ (E.c₄ * h_loc_13854 / η ^ 2) = α / χ ^ 2 * (E.c₄ * h_loc_13854 / η ^ 2) := by
      rw [map_div₀, map_mul, map_pow, h_loc_19902, h_loc_1997, hlo_110]; field_simp
    have := inertia_eigenvalue_estimate hσ h_le_8287 hr
    rw [show E.c₄ * h_loc_13854 / η ^ 2 * (α - χ ^ 2) =
        χ ^ 2 * (E.c₄ * h_loc_13854 / η ^ 2 * (α / χ ^ 2 - 1)) by field_simp, map_mul, h_loc_21822, one_mul]
    exact this
  have h_loc_15042 := valuation_sub_add_le_one h_loc_731.le (le_of_eq (map_one _))
  have h_loc_21847 := valuation_sub_add_le_one h_loc_2353.le (le_of_eq (map_one _))
  have h_loc_22285 : jInv_1 E = E.c₄ ^ 3 / E.Δ := rfl
  rcases lt_or_eq_of_le h_loc_2970 with hK | hK
  · have hJ1 : w.valuation L (E.c₄ ^ 3 / E.Δ) = 1 := by
      refine le_antisymm h_le_771 (not_lt.1 fun blo_104 => ?_)
      have := Valuation.map_sub_lt _ blo_104 hK
      rw [hrel, h_loc_4887] at this
      exact lt_irrefl _ this
    have h_loc_9121 : w.valuation L (E.c₄ * h_loc_13854 / η ^ 2) = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 (by rw [h_loc_4856, hJ1, one_pow])
    have hc' := valuation_lt_one_of_unit_mul h_loc_9121 hc
    have h_loc_14523 : w.valuation L (α * ((α - 1) * (α + 1))) < 1 := by
      rw [show α * ((α - 1) * (α + 1)) = (α ^ 3 - χ ^ 2) - (α - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ analytic_germ_condition_holds hc'
    have hlo_119 : w.valuation L (χ ^ 2 - α) < 1 := by rwa [Valuation.map_sub_swap]
    rcases valuation_lt_one_or_of_mul_2 h_loc_15042.1 h_loc_15042.2 (valuation_lt_one_of_unit_mul h_loc_731 h_loc_14523) with hm | hp1
    · exfalso
      refine projection_intertwines_matrix hm (valuation_lt_one_or_of_mul_2 h_loc_21847.1 h_loc_21847.2 ?_)
      rw [show (χ - 1) * (χ + 1) = (χ ^ 2 - α) + (α - 1) by ring]
      exact Valuation.map_add_lt _ hlo_119 hm
    · left
      refine ⟨hp1, ?_, ?_, ?_⟩
      · rw [show χ ^ 2 + 1 = (χ ^ 2 - α) + (α + 1) by ring]
        exact Valuation.map_add_lt _ hlo_119 hp1
      · rw [map_div₀, map_pow, div_eq_one_iff_eq h_ne_zero_829] at hJ1; exact hJ1
      · rw [h_loc_22285, show E.c₄ ^ 3 / E.Δ - 1728 = E.c₆ ^ 2 / E.Δ by rw [← hrel]; ring]
        exact hK
  · have h_loc_10078 : w.valuation L (E.c₆ / η ^ 2) = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 2) (by norm_num)).1 (by rw [h_loc_1476, hK, one_pow])
    have hb' := valuation_lt_one_of_unit_mul h_loc_10078 hb
    have h_lt_1000 : w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1 := by
      refine valuation_lt_one_or_of_mul_2 h_loc_21847.1 h_loc_21847.2 ?_
      rw [show (χ - 1) * (χ + 1) = -(1 - χ ^ 2) by ring, Valuation.map_neg]
      exact hb'
    have hα1 : ¬ w.valuation L (α - 1) < 1 := fun h => projection_intertwines_matrix h h_lt_1000
    have h_lt_1135 : w.valuation L (E.c₄ ^ 3 / E.Δ) < 1 := by
      refine lt_of_le_of_ne h_le_771 fun hJ1 => hα1 ?_
      have h_loc_9121 : w.valuation L (E.c₄ * h_loc_13854 / η ^ 2) = 1 :=
        (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 (by rw [h_loc_4856, hJ1, one_pow])
      have hc' := valuation_lt_one_of_unit_mul h_loc_9121 hc
      rw [show α - 1 = (α - χ ^ 2) - (1 - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ hc' hb'
    have h_loc_10997 : w.valuation L (α - 1) = 1 := le_antisymm h_loc_15042.1 (not_lt.1 hα1)
    have h31 : w.valuation L ((α - 1) * (α ^ 2 + α + 1)) < 1 := by
      rw [show (α - 1) * (α ^ 2 + α + 1) = (α ^ 3 - χ ^ 2) - (1 - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ analytic_germ_condition_holds hb'
    have hq := valuation_lt_one_of_unit_mul h_loc_10997 h31
    set θ₁ := ξ ^ 4 with hθ₁
    have h_loc_7856 : θ₁ ^ 3 = 1 := by rw [hθ₁, ← pow_mul]; exact hξ.pow_eq_one
    have h_ne_zero_749 : θ₁ ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have hθ : θ₁ ^ 2 + θ₁ + 1 = 0 := by
      have : (θ₁ - 1) * (θ₁ ^ 2 + θ₁ + 1) = 0 := by rw [← sub_eq_zero.2 h_loc_7856]; ring
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h_ne_zero_749)
    have h_loc_10231 : w.valuation L θ₁ = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1
        (by rw [← map_pow, h_loc_7856, map_one, one_pow])
    have h_loc_21412 : w.valuation L (θ₁ ^ 2) = 1 := by rw [map_pow, h_loc_10231, one_pow]
    have hf : w.valuation L ((α - θ₁) * (α - θ₁ ^ 2)) < 1 := by
      rw [show (α - θ₁) * (α - θ₁ ^ 2) = α ^ 2 + α + 1 + (θ₁ - 1 - α) * (θ₁ ^ 2 + θ₁ + 1) by
        ring, hθ, mul_zero, add_zero]
      exact hq
    have hJ' : w.valuation L (jInv_1 E) < 1 := by rw [h_loc_22285]; exact h_lt_1135
    have hK' : w.valuation L E.c₆ ^ 2 = w.valuation L E.Δ := by
      rw [map_div₀, map_pow, div_eq_one_iff_eq h_ne_zero_829] at hK; exact hK
    right
    rcases valuation_lt_one_or_of_mul_2 (valuation_sub_add_le_one h_loc_731.le h_loc_10231.le).1 (valuation_sub_add_le_one h_loc_731.le h_loc_21412.le).1 hf with
      h | h
    · exact ⟨θ₁, hθ, h, h_lt_1000, hK', hJ'⟩
    · exact ⟨θ₁ ^ 2, by linear_combination (θ₁ ^ 2 - θ₁ + 1) * hθ, h, h_lt_1000, hK', hJ'⟩

lemma local_torsion_stabilizer_estimate (hI : elliptic_discriminant_condition_3) (blo_104 : weierstrass_condition)
    (hG : LocalFieldTower w (W.baseChange L) p) {σ : L ≃ₐ[F] L} (hσ : prime_stabilizer_condition w σ)
    (P₀ : (W.baseChange L).toAffine.Point) (hP₀ : p • P₀ = 0) (h_ne_zero_807 : P₀ ≠ 0)
    (h_le_5730 : w.valuation L (normalized_x_coordinate_1 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (S : (W.baseChange L).toAffine.Point) (hS : p • S = 0) (h_le_2334 : (galois_point_hom W σ S).xRep ≠ S.xRep)
    (ξ : L) (hξ : IsPrimitiveRoot ξ 12) :
    (w.valuation L (normalized_x_coordinate_1 _ (galois_point_hom W σ P₀) / normalized_x_coordinate_1 _ P₀ + 1) < 1 ∧
      w.valuation L ((weierstrass_y_derivative _ (galois_point_hom W σ P₀) / weierstrass_y_derivative _ P₀) ^ 2 + 1) < 1 ∧
      w.valuation L (W.baseChange L).c₄ ^ 3 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv_1 (W.baseChange L) - 1728) < 1) ∨
    (∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧
      w.valuation L (normalized_x_coordinate_1 _ (galois_point_hom W σ P₀) / normalized_x_coordinate_1 _ P₀ - θ) < 1 ∧
      (w.valuation L (weierstrass_y_derivative _ (galois_point_hom W σ P₀) / weierstrass_y_derivative _ P₀ - 1) < 1 ∨
        w.valuation L (weierstrass_y_derivative _ (galois_point_hom W σ P₀) / weierstrass_y_derivative _ P₀ + 1) < 1) ∧
      w.valuation L (W.baseChange L).c₆ ^ 2 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv_1 (W.baseChange L)) < 1) := by
  have h_ne_zero_829 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have h_mem_2286 := torsion_y_derivative_fourth_pow_valuation hI blo_104 hG P₀ hP₀ h_ne_zero_807
  have h_ne_zero_246 : normalized_x_coordinate_1 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at h_le_5730; exact h_ne_zero_829 h_le_5730.symm
  have hlt_103 : weierstrass_y_derivative _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at h_mem_2286; exact h_ne_zero_829 h_mem_2286.symm
  refine stabilizer_discriminant_scaling hG hσ h_ne_zero_246 hlt_103 h_le_5730 h_mem_2286 ?_ ?_
    (stabilizer_torsion_coordinate_bound hI blo_104 hG hσ P₀ hP₀ h_ne_zero_807 h_le_5730 S hS h_le_2334) ξ hξ
  · rw [div_mul_cancel₀ _ h_ne_zero_246, (galois_map_weierstrass_derivatives W σ P₀).1]
  · rw [div_mul_cancel₀ _ hlt_103, (galois_map_weierstrass_derivatives W σ P₀).2]

end h_arg_11338

end DedekindWeierstrass_1

end Corollaries_1
