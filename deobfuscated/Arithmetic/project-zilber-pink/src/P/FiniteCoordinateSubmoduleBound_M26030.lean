module
public import P.PolynomialSumBound_M52273
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.IsTranscendenceBasisSumElim_M90161
public import P.DisjointAverageNormDistBounds_M28661
public import P.ExistsUniformTraceBound_M27058
public import P.CompactChartDensityGluing_M69642

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.ScaleStepHypotheses
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

def modify_divisor_spaces (ν : h.LocalDivisorSpaces) (t : PadicComplexValuation L → h.W.M.F) (γ : residue_coordinate_space) : h.LocalDivisorSpaces where
  supp := ν.supp
  n p := (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (γ • t p)
  compact_chart_density_gluing p := ((h.exists_alg_closed_valuation_extension p).filtration_projection_properties (γ • t p) (γ • t p)).2.1

theorem finite_coordinate_submodule_bound (p : PadicComplexValuation L) (γ : residue_coordinate_space) (u t : h.W.M.F) :
    (h.exists_alg_closed_valuation_extension p).b (γ • u) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (γ • t)) = (h.exists_alg_closed_valuation_extension p).b u ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent t) := by
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix, h.equivariant_permutation p γ t, h.pairing_action_invariant p γ u]

theorem galois_local_divisor_weight (ν : h.LocalDivisorSpaces) (t : PadicComplexValuation L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t p))
    (γ : residue_coordinate_space) {y : h.W.M.F} (hy : h.type_a_weight_parity_condition y) : h.local_divisor_weight (modify_divisor_spaces h ν t γ) (γ • y) = h.local_divisor_weight ν y := by
  have hH : h.height_1 (γ • y) = h.height_1 y := by
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]
    exact h.height_invariant_of_parity γ hy
  have hs : ∑ p ∈ (modify_divisor_spaces h ν t γ).supp, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b (γ • y) ((modify_divisor_spaces h ν t γ).n p) =
      ∑ p ∈ ν.supp, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b y (ν.n p) :=
    Finset.sum_congr rfl fun p hp => by
      rw [show (modify_divisor_spaces h ν t γ).n p = (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (γ • t p) from rfl, ht p hp, finite_coordinate_submodule_bound h p γ y (t p)]
  rw [MaskedCoefficientBounds.local_divisor_weight, MaskedCoefficientBounds.local_divisor_weight, hH, hs]

theorem galois_local_divisor_measure (ν : h.LocalDivisorSpaces) (t : PadicComplexValuation L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t p))
    (γ : residue_coordinate_space) : h.local_divisor_measure (modify_divisor_spaces h ν t γ) = h.local_divisor_measure ν := by
  rw [MaskedCoefficientBounds.local_divisor_measure, MaskedCoefficientBounds.local_divisor_measure]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e : dist ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem γ ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t p))) ProjectiveKobayashiChain.o = dist ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (t p)) ProjectiveKobayashiChain.o := by
    conv_lhs => rw [← (h.exists_universal_polynomial_system p).action_fixes_origin γ]
    exact ((h.exists_universal_polynomial_system p).isometry_action γ).dist_eq _ _
  rw [show (modify_divisor_spaces h ν t γ).n p = (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (γ • t p) from rfl, ht p hp, NormalizedMeasureAction.smul_eq_left_mul_matrix,
    h.equivariant_permutation p γ (t p)]
  exact congrArg (fun r => h.log_place_weight p * r) e

end com_125.Field.Quantitative_1.ScaleStepHypotheses
