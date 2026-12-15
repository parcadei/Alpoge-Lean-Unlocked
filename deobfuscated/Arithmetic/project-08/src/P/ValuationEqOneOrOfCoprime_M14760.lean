module

public import P.WeierstrassBoundConstant_M45620

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open AbcStatement_1 IsDedekindDomain NumberField WeierstrassCurve

private theorem valuation_int_cast_le_one_7 (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≤ 1 := by
  simpa using v.valuation_le_one (K := ℚ) (n : 𝓞 ℚ)

private theorem integral_at_base_change_int (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℤ) :
    IntegralAt_1 v (W.baseChange ℚ) := by
  simp only [IntegralAt_1, DivAt_1, Nat.cast_zero, neg_zero, WithZero.exp_zero]
  exact ⟨valuation_int_cast_le_one_7 v _, valuation_int_cast_le_one_7 v _,
    valuation_int_cast_le_one_7 v _, valuation_int_cast_le_one_7 v _, valuation_int_cast_le_one_7 v _⟩

private theorem valuation_eq_one_or_of_coprime (v : HeightOneSpectrum (𝓞 ℚ)) {a b : ℤ}
    (h : IsCoprime a b) : v.valuation ℚ (a : ℚ) = 1 ∨ v.valuation ℚ (b : ℚ) = 1 := by
  obtain ⟨x, y, hxy⟩ := h
  have hq : (x : ℚ) * a + y * b = 1 := by exact_mod_cast hxy
  by_contra eva_108
  rw [not_or] at eva_108
  have ha := lt_of_le_of_ne (valuation_int_cast_le_one_7 v a) eva_108.1
  have hb := lt_of_le_of_ne (valuation_int_cast_le_one_7 v b) eva_108.2
  have hlt : v.valuation ℚ ((x : ℚ) * a + y * b) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' (valuation_int_cast_le_one_7 v x)).trans_lt ha
    · exact (mul_le_of_le_one_left' (valuation_int_cast_le_one_7 v y)).trans_lt hb
  rw [hq, map_one] at hlt
  exact lt_irrefl _ hlt

theorem dedekind_weierstrass_criterion_14 : arithmetic_model_bound := by
  intro hunit W hΔ hcop
  have h_loc_21985 : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad (v : HeightOneSpectrum (𝓞 ℚ)) : condExp_1 v (W.baseChange ℚ) ≠ 2 := by
    have := hunit ℚ v _ h_loc_21985 (integral_at_base_change_int v W) (by
      simpa [baseChange, map_Δ, map_c₄] using valuation_eq_one_or_of_coprime v hcop)
    omega
  simp [elliptic_curve_height, parabolic_lie_automorphism_exp_of_nilpotent_ad]

end Corollaries_1.WeierstrassArithmetic_3
