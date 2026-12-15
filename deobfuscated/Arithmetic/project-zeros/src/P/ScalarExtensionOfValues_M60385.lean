module

public import P.NumberFieldCoordinateConditions_M09897
public import P.CompatiblePairWeightEstimate_M47331

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
open weighted_atlas_transform
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
open EquivariantVectorCovectorFamily
def projective_line_incidence (v : finite_coordinate_space p) : OnePoint (ZMod p) → finite_coordinate_space p
  | OnePoint.infty => rescale_invariant_form subsequence_embedding v
  | (s : ZMod p) => e p 0 + s • rescale_invariant_form subsequence_embedding v
open Classical in
def scalar_extension_of_values (z : OnePoint (ZMod p) → M.F) : scalar_extension_condition_1 p M :=
  linear_relation_space p (Finset.univ.map (exists_intermediate_field_with_indep_generators p)) fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)
def EquivariantVectorCovectorFamily.weighted_equivariant_vector (X : EquivariantVectorCovectorFamily a) (j : ℕ) (θ : ℝ) (ϱ : ℕ) (v : finite_coordinate_space p) : M.F :=
  (scalar_extension_of_values fun s => X.F (projective_line_incidence v s)).matrix_action_value j (0 : K) (core_of_compatible_pair p X.adj_100 j θ ϱ)

end Ari_102.PrimeLocalAnalysis
