module

public import P.NonnegativeFamilyBoundZero_M44270
public import P.ProjectivePolynomialPairEstimate_M05399

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PolynomialMoments

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.ring_lift_compatible ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Filter.NormalizedActionData

def eval_valuation_subring_compatibility (p : ℕ) [Fact p.Prime] (f g : (ZMod p)[X]) (e : Fin 3 → ℕ) (t : marked_geometric_fiber) : Prop :=
  IsCoprime f g ∧ 1 ≤ polynomial_pair_index f g ∧
    (∀ v, e v ≠ 0 → factorization_residue_coordinates f g (exists_intermediate_field_with_indep_generators p (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation v))) = exists_intermediate_field_with_indep_generators p (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation v)) ∧
      e v ≤ local_polynomial_order f g (exists_intermediate_field_with_indep_generators p (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation v)))) ∧
    exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (t.exists_multiple_of_eigenvalue_mem p) = factorization_residue_coordinates f g (exists_intermediate_field_with_indep_generators p (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)))

def localized_weight (a : ℝ≥0) (k : ℕ) (𝒥 : Set ℝ) : ℝ → ℝ≥0 :=
  𝒥.indicator fun μ => min a ((k : ℝ) * μ).toNNReal

def interval_weight (a : ℝ≥0) (k : ℕ) (𝒥 : Set ℝ) : ℝ → ℝ≥0 :=
  𝒥.indicator fun μ => a - ((k : ℝ) * μ).toNNReal

end ExtendedRiemannHypothesis_1.Filter.PolynomialMoments
