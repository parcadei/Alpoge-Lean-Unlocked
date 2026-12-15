module

public import P.ExistsBoundedCounterexampleCondition_M84136
import P.ExistsUniformWeightRelation_M13886
import P.ExistsAdjoinLift_M02363

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

theorem FilteredMatrixGauge.nonempty_monotone_subspace_pair {C R : Type} [Preorder C] [Preorder R] (r : FilteredMatrixGauge C R) :
    Nonempty (MonotoneSubspacePair r) :=
  MatrixFamily.nonempty_monotone_subspace_pair_2 r fun _ _ => MatrixFamily.nonempty_monotone_subspace_pair_1 _

end Ari_102.FiniteConfigurations
