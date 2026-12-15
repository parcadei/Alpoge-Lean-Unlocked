import P.CurvePrimeBound_M64755
import P.SharpSzpiroConjectureOfSzpiroCondition_M56423
import P.EtaleSolutionOfDegreeStep_M15099

namespace w_arith.siegel_family_valued_extension_condition.SzpiroConjectureSharp_1

open AbcStatement_1 Corollaries_1 Corollaries_1.ConductorCount_1  Real

theorem sharp_szpiro_conjecture_holds : sharp_szpiro_conjecture_6 :=
  sharp_szpiro_conjecture_of_szpiro_conditions sharp_szpiro_condition_holds szpiro_prime_condition_holds

theorem sharp_szpiro_inequality_holds : sharp_szpiro_inequality_1 :=
  sharp_szpiro_inequality_of_szpiro_conditions sharp_szpiro_condition_holds sharp_szpiro_bound_condition_holds

theorem OverRationals_1 (n : ℕ) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal_1 W)
    (B : ℝ) (hB : B = sizeRoot_1 (1 / ((n + 5 : ℕ) + 1)) (w_arith.ExplicitConstantsForm_1.integerConstant_1 (n + 5))
      (conductor_1 (W.baseChange ℚ))) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧ faltingsHeightInt_1 W ≤ log B ∧
      ∀ k : ℕ, 1 ≤ k → (tamagawaProduct_1 W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ) := by
  subst hB
  refine sharp_szpiro_conjecture_holds _ _ (by positivity) ?_ ?_ (w_arith.ExplicitConstantsForm_1.natural_inequality_at_reciprocal (n + 5)) W hΔ hW _ rfl
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ tower_1 2 (12 * (n + 5) + 90))

end w_arith.siegel_family_valued_extension_condition.SzpiroConjectureSharp_1
