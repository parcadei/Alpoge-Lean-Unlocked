module
public import P.ExistsMaximalIdealOfValuation_M25131

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field.AdelicMeasure_6.GaloisMeasure_2
open Ari_102 MetricCone Had_100

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

def derivation_expansion_comparison {k : ℕ} (E : h.IntegralUnimodularLifts k) (Hp : ℕ) : ℝ :=
  ∑ v, h.height_1 (E.z v) + ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) +
    ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * Real.log Hp

def unimodular_lift_bound_3 (c : ℝ) {k : ℕ} (E : h.IntegralUnimodularLifts k) (Hp : ℕ) : ℝ :=
  c * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * (∑ v, h.height_1 (E.z v) +
    ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) + ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * Real.log Hp)

def unimodular_lift_bound (c : ℝ) {k : ℕ} (E : h.IntegralUnimodularLifts k) : ℝ :=
  ∑ v, h.height_1 (E.z v) + c * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1))

theorem sum_height_nonneg {k : ℕ} (E : h.IntegralUnimodularLifts k) : 0 ≤ ∑ v, h.height_1 (E.z v) :=
  Finset.sum_nonneg fun v _ => h.lie_word_height_nonneg (E.fin v)

theorem log_lift_height_nonneg {k : ℕ} (E : h.IntegralUnimodularLifts k) : 0 ≤ Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) := by
  apply Real.log_nonneg
  have h1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  nlinarith

theorem derivation_expansion_comparison_nonneg {k : ℕ} (E : h.IntegralUnimodularLifts k) {Hp : ℕ} (hHp : 1 ≤ Hp) : 0 ≤ derivation_expansion_comparison h E Hp := by
  have h0 := sum_height_nonneg h E
  have h1 := log_lift_height_nonneg h E
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  unfold derivation_expansion_comparison
  positivity

theorem lift_bound_eq_mul (c : ℝ) {k : ℕ} (E : h.IntegralUnimodularLifts k) (Hp : ℕ) :
    unimodular_lift_bound_3 h c E Hp = c * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * derivation_expansion_comparison h E Hp := rfl

theorem unimodular_lift_bound_mono {c c' : ℝ} (hc : c ≤ c') {k : ℕ} (E : h.IntegralUnimodularLifts k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    unimodular_lift_bound_3 h c E Hp ≤ unimodular_lift_bound_3 h c' E Hp := by
  rw [lift_bound_eq_mul, lift_bound_eq_mul]
  have := derivation_expansion_comparison_nonneg h E hHp
  have h3 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have : 0 ≤ ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * derivation_expansion_comparison h E Hp := by positivity
  nlinarith

theorem lift_bound_one_le {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (E : h.IntegralUnimodularLifts k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    unimodular_lift_bound_3 h c E 1 ≤ unimodular_lift_bound_3 h c E Hp := by
  rw [lift_bound_eq_mul, lift_bound_eq_mul]
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have : derivation_expansion_comparison h E 1 ≤ derivation_expansion_comparison h E Hp := by
    unfold derivation_expansion_comparison
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
    nlinarith
  have : 0 ≤ c * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left ‹_› this

theorem unimodular_lift_bound_add (c c' : ℝ) {k : ℕ} (E : h.IntegralUnimodularLifts k) (Hp : ℕ) :
    unimodular_lift_bound_3 h c E Hp + unimodular_lift_bound_3 h c' E Hp = unimodular_lift_bound_3 h (c + c') E Hp := by
  rw [lift_bound_eq_mul, lift_bound_eq_mul, lift_bound_eq_mul]; ring

theorem log_term_le_lift_bound {c : ℝ} {k : ℕ} (E : h.IntegralUnimodularLifts k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    (2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * unimodular_lift_bound h c E ≤ unimodular_lift_bound_3 h (2 * max 1 c) E Hp := by
  rw [lift_bound_eq_mul]
  have h0 := sum_height_nonneg h E
  have h1 := log_lift_height_nonneg h E
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ max 1 c := le_max_left _ _
  have parabolic_automorphism_and_mul_inv : c ≤ max 1 c := le_max_right _ _
  have hg : unimodular_lift_bound h c E ≤ max 1 c * derivation_expansion_comparison h E Hp := by
    unfold unimodular_lift_bound derivation_expansion_comparison
    have a1 : ∑ v, h.height_1 (E.z v) ≤ max 1 c * ∑ v, h.height_1 (E.z v) := by nlinarith
    have a2 : c * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) ≤
        max 1 c * (((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1))) := by
      have : 0 ≤ ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) := by positivity
      nlinarith
    have a3 : 0 ≤ max 1 c * (((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * Real.log Hp) := by positivity
    nlinarith
  have hb := derivation_expansion_comparison_nonneg h E hHp
  have hg0 : 0 ≤ unimodular_lift_bound h c E ∨ unimodular_lift_bound h c E < 0 := le_or_gt _ _
  rcases hg0 with hg0 | hg0
  · calc (2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * unimodular_lift_bound h c E ≤ (2 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) * unimodular_lift_bound h c E := by nlinarith
      _ ≤ (2 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) * (max 1 c * derivation_expansion_comparison h E Hp) := by
          apply mul_le_mul_of_nonneg_left hg; positivity
      _ = 2 * max 1 c * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * derivation_expansion_comparison h E Hp := by ring
  · have : 0 ≤ 2 * max 1 c * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * derivation_expansion_comparison h E Hp := by positivity
    nlinarith

end com_125.Field.AdelicMeasure_6.GaloisMeasure_2
