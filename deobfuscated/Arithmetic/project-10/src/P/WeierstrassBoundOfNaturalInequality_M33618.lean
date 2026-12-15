module
public import P.SizeRoot_M66928
public import P.SzpiroPairingConditionHolds_M86726
public import P.DedekindWeierstrassTheorem_M63382
public import P.SzpiroConjecture_M15763
public import P.SzpiroConjectureHolds_M72165

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real

private theorem weierstrass_bound_of_natural_inequality {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    (h : NaturalInequalityAt_1 ε K) : szpiro_bound_with_loss_and_constant ε K :=
  dedekind_weierstrass_theorem_2 ε K hε hε' hK szpiro_conjecture
    (szpiro_conjecture_holds_1 ε K hε hε' hK (szpiro_pairing_condition_holds ε K h))

private theorem complex_curve_height_eq (W : WeierstrassCurve ℤ) :
    complex_curve_height (W.map (Int.castRingHom ℂ)) = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  simp only [complex_curve_height, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom,
    Complex.norm_intCast, sq_abs]

private theorem weierstrass_conductor_power_bound {ε K : ℝ} (hG : szpiro_bound_with_loss_and_constant ε K)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (stable_subspace_of_commuting_span : IsGloballyMinimal_1 W) :
    complex_curve_height (W.map (Int.castRingHom ℂ)) ≤
      6 ^ 12 * (K * (36 * (weierstrass_conductor_1 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
  refine le_trans ?_ (hG W hΔ stable_subspace_of_commuting_span)
  rw [complex_curve_height_eq]
  push_cast
  exact le_max_left _ _

private theorem twelfth_root_scaled_power {ε X : ℝ} (hε' : ε < 1 / 5) (hX : 0 ≤ X) :
    ((6 : ℝ) ^ 12 * X ^ (6 / (1 - 5 * ε))) ^ (1 / 12 : ℝ) =
      6 * X ^ (1 / (2 * (1 - 5 * ε))) := by
  have eva_108 : (1 - 5 * ε) ≠ 0 := by linarith
  rw [mul_rpow (by positivity) (rpow_nonneg hX _), ← rpow_mul hX, ← rpow_natCast,
    ← rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
  congr 1
  · norm_num
  · congr 1
    field_simp
    ring

theorem integral_curve_bound : weierstrass_size_twelfth_root_bound := by
  intro ε K hε hε' hK log_height_nat_cast_le_finrank_mul W hΔ stable_subspace_of_commuting_span
  have hS := weierstrass_conductor_power_bound (weierstrass_bound_of_natural_inequality hε hε' hK log_height_nat_cast_le_finrank_mul) W hΔ stable_subspace_of_commuting_span
  have hX : 0 ≤ K * (36 * (weierstrass_conductor_1 W : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have hS0 : 0 ≤ complex_curve_height (W.map (Int.castRingHom ℂ)) := by
    rw [complex_curve_height_eq]
    positivity
  calc complex_curve_height (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ)
      ≤ (6 ^ 12 * (K * (36 * (weierstrass_conductor_1 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))) ^
          (1 / 12 : ℝ) := rpow_le_rpow hS0 hS (by norm_num)
    _ = sizeRoot_1 ε K (weierstrass_conductor_1 W) := by
      rw [twelfth_root_scaled_power hε' hX, sizeRoot_1]

end Corollaries_1
