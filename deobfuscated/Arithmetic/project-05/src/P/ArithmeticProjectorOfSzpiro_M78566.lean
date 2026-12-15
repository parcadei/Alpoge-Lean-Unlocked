module
public import P.ArithmeticProjectorCondition_M22359

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

private lemma natural_inequality_mono {ε K K' : ℝ} (h : NaturalInequalityAt_1 ε K) (hK : K ≤ K') : NaturalInequalityAt_1 ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma simplify_rational_bound (m : ℝ) (hm : 0 ≤ m) :
    6 / (1 - 5 * (1 / (36 * m + 41))) = (36 * m + 41) / (6 * (m + 1)) := by
  have h1 : (36 * m + 41) ≠ 0 := by positivity
  have h2 : (m + 1) ≠ 0 := by positivity
  have h3 : 1 - 5 * (1 / (36 * m + 41)) = 36 * (m + 1) / (36 * m + 41) := by
    field_simp
    ring
  rw [h3]
  field_simp
  ring

private lemma epsilon_ratio_eq (m : ℝ) (hm : 0 ≤ m) :
    (1 + 1 / (36 * m + 41)) * (6 / (1 - 5 * (1 / (36 * m + 41)))) = 6 + 1 / (m + 1) := by
  rw [simplify_rational_bound m hm]
  have h1 : (36 * m + 41) ≠ 0 := by positivity
  have h2 : (m + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem arithmetic_projector_of_szpiro : arithmetic_projector_of_szpiro_conditions := by
  intro hInt h_loc_3049 h_loc_8485 h_loc_8050 K hK m W hΔ stable_subspace_of_commuting_span
  set n : ℕ := szpiroIndex_1 m with hn
  set K' : ℝ := ((max (K n) 1 : ℕ) : ℝ) with hK'
  set ε : ℝ := 1 / (36 * (m : ℝ) + 41) with hε
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_loc_21925 : 1 / ((n : ℝ) + 1) = ε := by
    rw [hn, hε]
    push_cast [szpiroIndex_1]
    ring_nf
  have hK1 : (1 : ℝ) ≤ K' := by
    rw [hK']
    exact_mod_cast le_max_right _ _
  have h_le_7632 : ((K n : ℕ) : ℝ) ≤ K' := by
    rw [hK']
    exact_mod_cast le_max_left _ _
  have h_loc_4785 : NaturalInequalityAt_1 ε K' := natural_inequality_mono (h_loc_21925 ▸ hK n) h_le_7632
  have hε0 : 0 < ε := by positivity
  have h_le_8804 : ε < 1 / 5 := by
    rw [hε, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hW := h_loc_8050 ε K' hε0 h_le_8804 hK1 h_loc_8485 (h_loc_3049 ε K' hε0 h_le_8804 hK1 (hInt ε K' h_loc_4785)) W hΔ stable_subspace_of_commuting_span
  set a : ℝ := 6 / (1 - 5 * ε) with ha
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hδ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 + ε) * a = 6 + δ := epsilon_ratio_eq m hm
  have h_le_5614 : a ≤ 7 := by
    rw [ha, hε, simplify_rational_bound m hm, div_le_iff₀ (by positivity)]
    linarith
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have hN : (0 : ℝ) ≤ weierstrass_conductor_1 W := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K' := zero_le_one.trans hK1
  have h_le_8262 : K' ^ a ≤ K' ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num; exact h_le_5614)
  have h_loc_21707 : (36 : ℝ) ^ (6 + δ) ≤ 36 ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith)
  have hconst : ((szpiro_bound_of_unary_function K m : ℕ) : ℝ) = 6 ^ 12 * 36 ^ 7 * K' ^ 7 := by
    simp only [szpiro_bound_of_unary_function, hK', hn, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hconst]
  calc ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ)
      ≤ ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) := by
        exact_mod_cast max_le_max le_rfl (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))
    _ ≤ 6 ^ 12 * (K' * (36 * (weierstrass_conductor_1 W : ℝ)) ^ (1 + ε)) ^ a := hW
    _ = 6 ^ 12 * K' ^ a * 36 ^ (6 + δ) * (weierstrass_conductor_1 W : ℝ) ^ (6 + δ) := by
        rw [Real.mul_rpow hK0 (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity),
          parabolic_lie_automorphism_exp_of_nilpotent_ad, Real.mul_rpow (by norm_num) hN]
        ring
    _ ≤ 6 ^ 12 * 36 ^ 7 * K' ^ 7 * (weierstrass_conductor_1 W : ℝ) ^ (6 + δ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN _)
        have h1 : 0 ≤ K' ^ a := Real.rpow_nonneg hK0 _
        have h2 : (0 : ℝ) ≤ 36 ^ (6 + δ) := Real.rpow_nonneg (by norm_num) _
        calc 6 ^ 12 * K' ^ a * 36 ^ (6 + δ) = 6 ^ 12 * (K' ^ a * 36 ^ (6 + δ)) := by ring
          _ ≤ 6 ^ 12 * (K' ^ 7 * 36 ^ 7) := by
            gcongr
          _ = 6 ^ 12 * 36 ^ 7 * K' ^ 7 := by ring

end Corollaries_1
