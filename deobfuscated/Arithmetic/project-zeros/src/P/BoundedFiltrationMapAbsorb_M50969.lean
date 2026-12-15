module

public import P.InvariantSiegelFamily_M68732
public import P.BoundedFiltrationMapAddSmul_M67664

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.ResidueDistribution_6
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

variable {w : FlatUltrafilterModel}

theorem bounded_filtration_map_absorb {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : Inv_100 w Δ) (C : characteristic_locus → Γ) (Z : characteristic_locus → Δ)
    (h_loc_21661 : siegel_uniformization_1 (exi_114 C Z)) (ρ : ℝ≥0) :
    filtration_level_condition_bounded_filtration_map Z (y.Y Z ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) = y.Y Z := by
  obtain ⟨hC, int_109, h_arg_1573⟩ := uniform_pair_iff.1 h_loc_21661
  exact OppositeUnipotentFactorization.cartier_image_condition.bounded_filtration_map_add_smul w.A int_109.1 hC.1 h_arg_1573.symm (y.mean Z int_109) (y.fix Z int_109) ρ

end ExtendedRiemannHypothesis_1.ResidueDistribution_6
