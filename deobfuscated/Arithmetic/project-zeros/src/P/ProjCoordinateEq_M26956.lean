module

public import P.InvariantSiegelFamily_M68732
import P.FinitePolynomialSystemEstimate_M26091
import P.PrimePowerLiftConditionReindex_M74183
import P.UniformCriterionIffCongruent_M26108
import P.PairingSingletonEqIntegral_M94734
import P.ResidueWeightEqSucc_M71103

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

namespace Inv_100

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

open Classical in
def evaluate_invariant_family (y : Inv_100 w (Γ × Δ)) (X : characteristic_locus → Δ) : w.A.M.F :=
  if h : ∃ C : characteristic_locus → Γ, siegel_uniformization_1 (exi_114 C X) then filtration_level_condition_bounded_filtration_map X (y.Y (exi_114 h.choose X)) else 0

theorem measure_eq_filtered_pair (y : Inv_100 w (Γ × Δ)) (C : characteristic_locus → Γ) (X : characteristic_locus → Δ) (h : siegel_uniformization_1 (exi_114 C X)) :
    evaluate_invariant_family y X = filtration_level_condition_bounded_filtration_map X (y.Y (exi_114 C X)) := by
  have hex : ∃ C : characteristic_locus → Γ, siegel_uniformization_1 (exi_114 C X) := ⟨C, h⟩
  rw [evaluate_invariant_family, dif_pos hex]
  obtain ⟨g, h_loc_20745, h_le_6348⟩ := siegel_uniformization_1.weight_three_modular_form_comparison hex.choose_spec h
  have hfix : bou_100 X (filtration_level_condition_bounded_filtration_map X (y.Y (exi_114 hex.choose X))) := SiegelGeneratorStep.bounded_filtration_map_mem X _
  have hp : prime_power_lift_condition_reindex g (exi_114 hex.choose X) = exi_114 (prime_power_lift_condition_reindex g hex.choose) (prime_power_lift_condition_reindex g X) := rfl
  calc filtration_level_condition_bounded_filtration_map X (y.Y (exi_114 hex.choose X))
      = g • filtration_level_condition_bounded_filtration_map X (y.Y (exi_114 hex.choose X)) := (hfix g h_le_6348).symm
    _ = filtration_level_condition_bounded_filtration_map (prime_power_lift_condition_reindex g X) (g • y.Y (exi_114 hex.choose X)) := smul_bounded_filtration_map g X _
    _ = filtration_level_condition_bounded_filtration_map X (y.Y (exi_114 C X)) := by rw [y.eqv g _ hex.choose_spec, hp, h_loc_20745, h_le_6348]

theorem marginal_equivariant (y : Inv_100 w (Γ × Δ)) : Eqv (evaluate_invariant_family y) := by
  intro g X hX
  by_cases hex : ∃ C : characteristic_locus → Γ, siegel_uniformization_1 (exi_114 C X)
  · obtain ⟨C, hC⟩ := hex
    have hp : prime_power_lift_condition_reindex g (exi_114 C X) = exi_114 (prime_power_lift_condition_reindex g C) (prime_power_lift_condition_reindex g X) := rfl
    have hC' : siegel_uniformization_1 (exi_114 (prime_power_lift_condition_reindex g C) (prime_power_lift_condition_reindex g X)) := by rw [← hp]; exact hC.prime_power_lift_condition_reindex g
    rw [measure_eq_filtered_pair y C X hC, measure_eq_filtered_pair y _ _ hC', smul_bounded_filtration_map, y.eqv g _ hC, hp]
  · have hex' : ¬ ∃ C : characteristic_locus → Γ, siegel_uniformization_1 (exi_114 C (prime_power_lift_condition_reindex g X)) := by
      rintro ⟨C', hC'⟩
      apply hex
      refine ⟨prime_power_lift_condition_reindex g⁻¹ C', ?_⟩
      have hu := hC'.prime_power_lift_condition_reindex g⁻¹
      have hp : prime_power_lift_condition_reindex g⁻¹ (exi_114 C' (prime_power_lift_condition_reindex g X)) = exi_114 (prime_power_lift_condition_reindex g⁻¹ C') (prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g X)) := rfl
      rwa [hp, FiniteSetMeasure.reindex_inv_reindex_1] at hu
    rw [evaluate_invariant_family, dif_neg hex, evaluate_invariant_family, dif_neg hex', pri_109]

theorem marginal_vanishes (y : Inv_100 w (Γ × Δ)) (X : characteristic_locus → Δ) (hX : siegel_uniformization_1 X) : (evaluate_invariant_family y X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  by_cases hex : ∃ C : characteristic_locus → Γ, siegel_uniformization_1 (exi_114 C X)
  · obtain ⟨C, hC⟩ := hex
    rw [measure_eq_filtered_pair y C X hC]
    exact SiegelGeneratorStep.projection_zero_bounded_map X (y.mean _ hC)
  · rw [evaluate_invariant_family, dif_neg hex]
    exact Mri_100.projection_eq_zero_of_galois

theorem marginal_bounded (y : Inv_100 w (Γ × Δ)) (X : characteristic_locus → Δ) (hX : siegel_uniformization_1 X) : bou_100 X (evaluate_invariant_family y X) := by
  by_cases hex : ∃ C : characteristic_locus → Γ, siegel_uniformization_1 (exi_114 C X)
  · obtain ⟨C, hC⟩ := hex
    rw [measure_eq_filtered_pair y C X hC]
    exact SiegelGeneratorStep.bounded_filtration_map_mem X _
  · rw [evaluate_invariant_family, dif_neg hex]
    intro g _
    exact pri_109 g

def proj (y : Inv_100 w (Γ × Δ)) : Inv_100 w Δ where
  Y := evaluate_invariant_family y
  eqv := marginal_equivariant y
  mean := marginal_vanishes y
  fix := marginal_bounded y

theorem proj_coordinate_eq (y : Inv_100 w (Γ × Δ)) (C : characteristic_locus → Γ) (X : characteristic_locus → Δ) (h : siegel_uniformization_1 (exi_114 C X)) :
    (proj y).Y X = filtration_level_condition_bounded_filtration_map X (y.Y (exi_114 C X)) :=
  measure_eq_filtered_pair y C X h

end Inv_100

end ExtendedRiemannHypothesis_1
