module
public import P.TwoCubic_M22568

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real

private lemma rpow_div_six_pow_six {x : ℝ} (hx : 0 ≤ x) (e : ℝ) :
    (x ^ (e / 6)) ^ 6 = x ^ e := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

private lemma sixth_power_rpow_identity {A r : ℝ} (ε : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r) :
    ((8 * A) ^ (1 / 6 : ℝ) * 4 ^ (1 + ε) * r ^ (1 + ε)) ^ 6 =
      8 * A * (4 * r) ^ (6 + 6 * ε) := by
  have h_loc_9582 : ((8 * A) ^ (1 / 6 : ℝ)) ^ 6 = 8 * A := by
    rw [rpow_div_six_pow_six (by positivity) 1, Real.rpow_one]
  have h4 : ((4 : ℝ) ^ (1 + ε)) ^ 6 = 4 ^ (6 + 6 * ε) := by
    rw [show 1 + ε = (6 + 6 * ε) / 6 by ring, rpow_div_six_pow_six (by norm_num)]
  have hlo_151 : (r ^ (1 + ε)) ^ 6 = r ^ (6 + 6 * ε) := by
    rw [show 1 + ε = (6 + 6 * ε) / 6 by ring, rpow_div_six_pow_six hr]
  rw [mul_pow, mul_pow, h_loc_9582, h4, hlo_151, Real.mul_rpow (by norm_num) hr]
  ring

theorem dedekind_weierstrass_condition_23 : szpiro_conductor_condition := by
  intro h_arg_758 h_loc_18029 ε hε
  obtain ⟨C, hC⟩ := h_loc_18029 (6 * ε) (by positivity)
  refine ⟨(8 * |C|) ^ (1 / 6 : ℝ) * 4 ^ (1 + ε), ?_⟩
  intro a b c ha hb hab habc
  obtain ⟨W, hΔ, stable_subspace_of_commuting_span, hc₄, hN⟩ := h_arg_758 a b c ha hb hab habc
  have hS := hC W hΔ stable_subspace_of_commuting_span
  have hr : (0 : ℝ) ≤ (naturalRadical_1 (a * b * c) : ℝ) := Nat.cast_nonneg _
  have hc : (c : ℝ) ^ 6 ≤ 8 * |(W.c₄ : ℝ)| ^ 3 := by
    have h2 : (c : ℝ) ^ 2 ≤ 2 * |(W.c₄ : ℝ)| := by exact_mod_cast hc₄
    calc (c : ℝ) ^ 6 = ((c : ℝ) ^ 2) ^ 3 := by ring
      _ ≤ (2 * |(W.c₄ : ℝ)|) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
      _ = 8 * |(W.c₄ : ℝ)| ^ 3 := by ring
  have h_loc_7616 : |(W.c₄ : ℝ)| ^ 3 ≤ C * (weierstrass_conductor_1 W : ℝ) ^ (6 + 6 * ε) := by
    refine le_trans ?_ hS
    have hmax : |W.c₄| ^ 3 ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    exact_mod_cast hmax
  have hN' : (weierstrass_conductor_1 W : ℝ) ≤ 4 * (naturalRadical_1 (a * b * c) : ℝ) := by exact_mod_cast hN
  have h_le_1955 : C * (weierstrass_conductor_1 W : ℝ) ^ (6 + 6 * ε) ≤
      |C| * (4 * (naturalRadical_1 (a * b * c) : ℝ)) ^ (6 + 6 * ε) :=
    calc C * (weierstrass_conductor_1 W : ℝ) ^ (6 + 6 * ε)
        ≤ |C| * (weierstrass_conductor_1 W : ℝ) ^ (6 + 6 * ε) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (4 * (naturalRadical_1 (a * b * c) : ℝ)) ^ (6 + 6 * ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hN' (by positivity)) (abs_nonneg C)
  have abv_100 : (c : ℝ) ^ 6 ≤
      ((8 * |C|) ^ (1 / 6 : ℝ) * 4 ^ (1 + ε) * (naturalRadical_1 (a * b * c) : ℝ) ^ (1 + ε)) ^ 6 := by
    rw [sixth_power_rpow_identity ε (abs_nonneg C) hr]
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 abv_100

end Corollaries_1

