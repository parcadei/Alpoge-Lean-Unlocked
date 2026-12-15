module

public import P.ScaledTransferNonzero_M98607
public import P.TaggedMatrixTransfer_M54107
import P.FlatConditionTranspose_M28794

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

theorem nonempty_product_matrix_model {F : Flat} (hF : F.finsupp_integer_weight_compatibility) {r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)} (h : preserves_flat F r)
    (h0 : MatrixMoveCompatibility r) {I I' : Finset indexed_three_by_three_matrix} (hd : Disjoint I I') : Nonempty (ProductMatrixModel r I I') := by
  obtain ⟨F', hF', hm⟩ := exists_compatible_integral_flat F hF
  exact polynomial_specialization_condition.ResidueDerivationData.nonempty_product_matrix_model ⟨hm, hF, hF', h, h0⟩ hd

end Ari_102.FiniteConfigurations
