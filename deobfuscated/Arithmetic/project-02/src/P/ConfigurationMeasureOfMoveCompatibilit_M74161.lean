module

public import P.PairedIntegralsEqDiagonal_M76592
public import P.MapProductEqSupColumns_M51586
import P.ExistsBoundedLocalIdealExpansion_M55004

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {r : FinitelyGeneratedRelAlgClosedBase (configuration_space indexed_three_by_three_matrix) (configuration_space indexed_three_by_three_matrix)}

open MatrixSpans in
theorem matrix_move_product_compatibility (h : MatrixMoveCompatibility r) {ρ : MonotoneSubspacePair r} (m : ConfigurationQuotientModel ρ) {I I' : Finset indexed_three_by_three_matrix} (hd : Disjoint I I')
    (w : ProductMatrixModel r I I') {ι κ : Type} [Fintype ι] [Fintype κ] (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : GeneratedSubspace (configuration_subspaces configuration_space.ProjectiveKobayashiChain m.F I) ι S) (hT : GeneratedSubspace (configuration_subspaces configuration_space.ProjectiveKobayashiChain m.F I') κ T) :
    Fin_101.eta_100 (M := m.W.N) (S.sum_bilinear_columns_mul_transpose T) = Fin_101.eta_100 S * Fin_101.eta_100 T := by
  obtain ⟨ρ'⟩ := w.r.nonempty_monotone_subspace_pair
  obtain ⟨W⟩ : Nonempty (NumberFieldApproximationData ρ' (w.A.pc configuration_space.exists_bounded_local_ideal_expansion, w.B.pc configuration_space.exists_bounded_local_ideal_expansion) (w.A.pr configuration_space.exists_bounded_local_ideal_expansion, w.B.pr configuration_space.exists_bounded_local_ideal_expansion)) :=
    exists_prime_rich_interval _ _ _ le_sup_right (by rw [ρ'.M.rel_sup_right_1, ρ'.eval_relations_eq_zero_iff]; exact ENNReal.ofReal_ne_top)
  have L := matrix_relation_of_modular_compatibility ρ ρ'
  obtain ⟨S', logarithmic_error_bound_1, _, _, U, hU, complexity_functional_splitting⟩ := exists_same_power_classes_source W m h hS
  obtain ⟨T', eT, _, _, U', hU', rational_box_approximation_of_coordinates⟩ := exists_same_power_classes_target W m h hT
  exact (L.relation_eq_of_same_power_classes (L.sum_bilinear_columns_mul_transpose logarithmic_error_bound_1 eT)).trans ((column_weight_eq_finrank_mul W hU hU' complexity_functional_splitting rational_box_approximation_of_coordinates).trans
    (congrArg₂ (· * ·) (L.relation_eq_of_same_power_classes logarithmic_error_bound_1).symm (L.relation_eq_of_same_power_classes eT).symm))

theorem configuration_measure_of_move_compatibility (h : MatrixMoveCompatibility r) {ρ : MonotoneSubspacePair r} (m : ConfigurationQuotientModel ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (ProductMatrixModel r I I')) : configuration_measure_condition_1 configuration_space.ProjectiveKobayashiChain m.F :=
  fun I I' hd _ _ _ _ S T hS hT => (w I I' hd).elim fun w =>
    bounded_multiplier_of_filtered_subspace _ _ (fun S T hS hT => matrix_move_product_compatibility h m hd w S T hS hT) S T hS hT

end Ari_102.FiniteConfigurations
