import P.NumberFieldPolynomialProperty_M65210

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.FinitePolynomialData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable [Pol_100]

theorem degree_constant_bounds_1 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : RelationCountingBound ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ Pol_100.sz k ∧ 2 / (Pol_100.sz k : ℝ) ≤ ArithmeticGrowth.degree_constant_3 k / k ∧ ArithmeticGrowth.degree_constant_3 k /
        k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((ArithmeticGrowth.four_parameter_polynomial_complexity_bound (Fintype.card ι) n k s + 2) *
        (k + 1)) + 2 ≤ ArithmeticGrowth.degree_constant_3 k / k * Pol_100.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have prime_measure_eq_4 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : ArithmeticGrowth.degree_constant_3 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold ArithmeticGrowth.degree_constant_3; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h_loc_19667 : 24 * (k:ℝ) ^ 3 ≤ Pol_100.sz k :=
      by exact_mod_cast (show 24 * k ^ 3 ≤ Pol_100.sz k by have := Pol_100.exi_138 k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith










end ExplicitBounds_1.FinitePolynomialData
