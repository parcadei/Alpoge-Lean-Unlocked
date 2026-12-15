module

public import P.LineDerivativePairingNonnegative_M66966
import P.ClosedSetPolynomialCondition_M54445

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
namespace EquivariantVectorCovectorFamily
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) {X G L P R T T' W : EquivariantVectorCovectorFamily a}
include hM
theorem scalar_retraction_comparison (hL : L.equivariant_pair_condition) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {C : ℝ≥0}
    (hT : Le T (C • L)) (hT' : Le T' (C • L)) (hc : theta_transformation_law T T') (h0 : has_line_deriv_at_pairing T T' = 0)
    (hW : ScalarRetractionFamily (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : ScalarRetractionFamily ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (exists_intermediate_field_with_indep_generators p s) = T.change_box_modulus s ⊞₂ T'.change_box_modulus s :=
  weighted_order_bound.scalar_retraction_comparison hM hL h₁ h₂ hT hT' hc h0 hW hW' s
theorem theta_comparison_of_scale (hR : R.equivariant_pair_condition) (hP : P.equivariant_pair_condition) (h : theta_transformation_law P R)
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : EquivariantVectorCovectorFamily a, ScalarRetractionFamily ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ CompatibleThetaPair Y Q ∧
      theta_transformation_law P Q ∧ theta_transformation_law R Q)
    {θ : ℝ≥0} (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R :=
  weighted_order_bound.theta_comparison_of_scale hM hR hP h sat hθ hle
end EquivariantVectorCovectorFamily

end Ari_102.PrimeLocalAnalysis
