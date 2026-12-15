module
public import P.PadicComplexValuation_M73159
public import P.ExistsIterateCloseToConstant_M47972
public import P.ProjectionActionEqZeroOfLoc_M30268
import P.PairingSingletonEqIntegral_M11882

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem projection_weight_finset_sum {h : MaskedCoefficientBounds L} {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) :
    (prime_power_fiber_scaling_finset_sum s p).mul_volume_ball_le_lintegral_of_circle_average = ∑ i ∈ s, (p i).mul_volume_ball_le_lintegral_of_circle_average := by
  have key : ∀ l : List h.W.M.F, (l.foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = (l.map Mri_100.mul_volume_ball_le_lintegral_of_circle_average).sum := by
    intro l
    induction l with
    | nil => simpa using Mri_100.projection_eq_zero_of_galois
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Mri_100.filtration_sum_projection, ih]
  unfold prime_power_fiber_scaling_finset_sum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem maximal_ideal_map_fixed {h : MaskedCoefficientBounds L} {y : h.W.M.F} (hm : y.mul_volume_ball_le_lintegral_of_circle_average = 0) : y.exists_maximal_ideal_of_valuation = y := by
  have h1 : dist y.exists_maximal_ideal_of_valuation y = |y.mul_volume_ball_le_lintegral_of_circle_average| := by
    rw [dist_comm]
    exact number_field_zeta_condition.RealScaleEstimates.dist_normalized_eq_abs_shift (by rw [Fin_101.weight_integral_eq_double_sum]; exact h.W.mass) y
  rw [hm, abs_zero] at h1
  exact dist_eq_zero.1 h1

theorem projection_component_eq_zero {h : MaskedCoefficientBounds L} {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, characteristic_locus → Γ j} (hL : ∀ j, Loc (Z j))
    (t : ι → ℝ≥0) : (com_125.exists_iterate_close_to_constant h.W Z t).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold com_125.exists_iterate_close_to_constant
  rw [projection_weight_finset_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Mri_100.residue_weight_eq_succ, com_125.projection_action_eq_zero_of_loc h.W (hL j), mul_zero]

end com_125.Field.Quantitative_1
