module
public import P.RelativeDifferentialPointData_M26888

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure ValuativeScaleFamily (w : FlatUltrafilterModel L) (c c₂ cF : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α))
    (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) where
  sc₂ : RationalUltrascale
  inner : ultrascale_ball_condition_1 w sc sc₂ g c₂ cF
  lv : GaloisScaleComparison w c sc sc₂ g σ iA is_term_binary_apply S q J X V Ps
  ctx : ∀ p ∈ Ps, UltrascaleBallData w c₂ cF sc₂ (finite_ball_data_1 g sc.T) sc.T σ p κ
  context_index_eq : ∀ p (hp : p ∈ Ps), (ctx p hp).iA = iA
  place_context_eq : ∀ p (hp : p ∈ Ps), (ctx p hp).Γ = discretization_index (place_index p) (ball_scale_1 g sc.T)
  paired_bounds : ∀ p (hp : p ∈ Ps), (ctx p hp).galois_profile_condition (ball_index_weight (Ps := Ps) g sc.T sc.n q) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S)

end com_125.Field.Quantitative_1.subspace_bound_condition
