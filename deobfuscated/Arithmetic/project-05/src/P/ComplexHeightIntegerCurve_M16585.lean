module
public import P.TwoCubic_M22568

public section

namespace Corollaries_1

open AbcStatement_1 Real

private lemma complex_height_integer_curve (W : WeierstrassCurve ℤ) :
    complex_curve_height (W.map (Int.castRingHom ℂ)) = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  simp [complex_curve_height, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast,
    sq_abs]

private lemma discriminant_le_max_invariants (W : WeierstrassCurve ℤ) :
    1728 * |(W.Δ : ℝ)| ≤ 2 * max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have h1 : 1728 * |(W.Δ : ℝ)| ≤ |(W.c₄ : ℝ)| ^ 3 + (W.c₆ : ℝ) ^ 2 := by
    calc 1728 * |(W.Δ : ℝ)| = |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
          rw [← hrel, abs_mul]; norm_num
      _ ≤ |(W.c₄ : ℝ) ^ 3| + |(W.c₆ : ℝ) ^ 2| := abs_sub _ _
      _ = |(W.c₄ : ℝ)| ^ 3 + (W.c₆ : ℝ) ^ 2 := by rw [abs_pow, abs_pow, sq_abs]
  have h2 := le_max_left (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2)
  have h3 := le_max_right (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2)
  linarith

private lemma height_le_log_complex_height (hA : sharp_szpiro_inequality) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hs : 0 < complex_curve_height (W.map (Int.castRingHom ℂ))) :
    faltingsHeightInt_1 W ≤ (1 / 12) * log (complex_curve_height (W.map (Int.castRingHom ℂ))) := by
  set V := W.map (Int.castRingHom ℂ)
  have h_ne_zero_79 : V.Δ ≠ 0 := by simpa [V, WeierstrassCurve.map_Δ] using hΔ
  have hei_109 := hA V h_ne_zero_79
  have hpos : 0 < complex_curve_height V ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hs _
  have exh_100 := log_le_log hpos hei_109
  rw [log_rpow hs] at exh_100
  unfold faltingsHeightInt_1
  linarith

theorem dedekind_curve_condition_3 : sharp_szpiro_of_natural_inequality_bounds := by
  intro hA hG ε K hε hε' hK hN W hΔ stable_subspace_of_commuting_span
  have hS := hG ε K hε hε' hK hN W hΔ stable_subspace_of_commuting_span
  set s := complex_curve_height (W.map (Int.castRingHom ℂ))
  have hsize : s = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := complex_height_integer_curve W
  have h_lt_1169 : 0 < |(W.Δ : ℝ)| := abs_pos.mpr (by exact_mod_cast hΔ)
  have hs : 0 < s := by
    have := discriminant_le_max_invariants W
    rw [← hsize] at this
    linarith
  have hM :
      s ≤ 6 ^ 12 * (K * (36 * (weierstrass_conductor_1 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
    refine le_trans ?_ hS
    rw [hsize]
    push_cast
    exact le_max_left _ _
  have h5 : 0 < 1 - 5 * ε := by linarith
  have lie_103 : 0 < (weierstrass_conductor_1 W : ℝ) := by
    rcases (Nat.cast_nonneg (weierstrass_conductor_1 W) : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero, zero_rpow (by linarith), mul_zero,
        zero_rpow (div_pos (by norm_num) h5).ne', mul_zero] at hM
      linarith
  have h_loc_21707 : 0 < 36 * (weierstrass_conductor_1 W : ℝ) := by positivity
  have hK0 : 0 < K := by linarith
  have hX : 0 < K * (36 * (weierstrass_conductor_1 W : ℝ)) ^ (1 + ε) := mul_pos hK0 (rpow_pos_of_pos h_loc_21707 _)
  have exh_100 := log_le_log hs hM
  rw [log_mul (by positivity) (rpow_pos_of_pos hX _).ne', log_rpow hX, log_mul hK0.ne'
    (rpow_pos_of_pos h_loc_21707 _).ne', log_rpow h_loc_21707, log_pow] at exh_100
  have hh := height_le_log_complex_height hA W hΔ hs
  have key : (1 / 12 : ℝ) * (↑(12 : ℕ) * log 6 + 6 / (1 - 5 * ε) *
      (log K + (1 + ε) * log (36 * (weierstrass_conductor_1 W : ℝ)))) =
      log 6 + (log K + (1 + ε) * log (36 * (weierstrass_conductor_1 W : ℝ))) / (2 * (1 - 5 * ε)) := by
    field_simp
    push_cast
    ring
  linarith [key]

end Corollaries_1
