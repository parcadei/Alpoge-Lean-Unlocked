module

public import P.MapSubSumZsmul_M48901
import P.AdjointRelationOfTraceSqEq_M45690

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open EquivariantVectorCovectorFamily
theorem GradedOperatorExpansion.exists_equivariant_expansion (O : ProbabilityAction K (residue_linear_subgroup p)) (Q : GradedOperatorExpansion O.a) (hQ : Q.uniform_number_field_property_2) :
    ∃ (O' : ProbabilityAction K (residue_linear_subgroup p)) (d : EquivariantSubobjectMap O.a O'.a) (P : EquivariantVectorCovectorFamily O'.a),
      (∀ v ≠ 0, P.F v = d.adjoint_sub_eq_smul_imaginary_unit (Q.F v)) ∧
      ∀ G : EquivariantVectorCovectorFamily O.a, Q.equivariant_expansion_condition G → ∃ G' : EquivariantVectorCovectorFamily O'.a, d.PrescribedLocalFactors G G' ∧ theta_transformation_law G' P :=
  Top.exists_equivariant_expansion O Q hQ
end Ari_102.PrimeLocalAnalysis
