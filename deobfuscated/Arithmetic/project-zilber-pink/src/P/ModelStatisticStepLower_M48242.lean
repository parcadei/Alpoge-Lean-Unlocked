module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.SublatticeWeightTop_M83406
public import P.ProdScaledConjugatesEqMinpoly_M42902
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.AevalPreservesCongruence_M34102

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102
namespace GaloisDescent_1
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem model_statistic_step_lower {k : ℕ} (E : h.IntegralUnimodularLifts k) {Q : ℕ} (hQ : 1 ≤ Q)
    (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) :
    h.height_1 (E.exi_113 ((Q : L), 1)) =
      ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), -h.finite_model_statistic ((E.exi_113 ((Q : L), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)) := by
  have hoff := ArithmeticMeasure_12.uniform_polynomial_criterion_nat h E hg hQ
  have hI : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 ((Q : L), 1)) E.arithmetic_compatibility_of_three_comparisons := by
    rw [← E.toData_1.fiber_value_eq_of_criterion hoff]
    exact E.toData_1.integral_filtration_at_infty hoff.1
  show -∫ a, h.finite_model_statistic ((E.exi_113 ((Q : L), 1)).step a) = _
  rw [hI.integral_step_eq_sum_1 (fun S => h.finite_model_statistic S) h.submodule_measure_bot h.sublattice_weight_top, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_bij' (fun i _ => ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - i).toNat) (fun j _ => (E.arithmetic_compatibility_of_three_comparisons : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have hz : ((((E.arithmetic_compatibility_of_three_comparisons : ℤ) - i).toNat : ℤ) : ℝ) = (((E.arithmetic_compatibility_of_three_comparisons : ℤ) - i : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have h2 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) - (((E.arithmetic_compatibility_of_three_comparisons : ℤ) - i).toNat : ℝ) = (i : ℝ) := by
      push_cast at hz
      linarith
    rw [h2]

end GaloisDescent_1
end com_125.Field
