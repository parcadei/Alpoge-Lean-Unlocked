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
theorem matrix_move_product_compatibility (h : MatrixMoveCompatibility r) {ρ : MonotoneSubspacePair r} (m : ConfigurationQuotientModel ρ) {I I' : Finset indexed_three_by_three_matrix}
    (hd : Disjoint I I') (w : ProductMatrixModel r I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : GeneratedSubspace (configuration_subspaces configuration_space.ProjectiveKobayashiChain m.F I) ι S) (hT : GeneratedSubspace (configuration_subspaces configuration_space.ProjectiveKobayashiChain m.F I') κ T) :
    Fin_101.eta_100 (M := m.W.N) (S.sum_bilinear_columns_mul_transpose T) = Fin_101.eta_100 S * Fin_101.eta_100 T := by
  obtain ⟨ρ'⟩ := FilteredMatrixGauge.nonempty_monotone_subspace_pair w.r
  have L := matrix_relation_of_modular_compatibility (w := w) ρ ρ'
  have hfin (a b) : ρ'.M.rel (ρ'.U a ⊔ ρ'.K b) (ρ'.K b) ≠ ⊤ := by
    have := ρ'.M.rel_map 1 (ρ'.U a) (ρ'.K b); simp_all [MonotoneSubspacePair.eval_relations_eq_zero_iff]
  obtain ⟨W⟩ := exists_prime_rich_interval _ _ _ L.le' (hfin _ _)
  obtain ⟨S', analytic_condition_12, _, _, U, hU, hS'⟩ := exists_same_power_classes_source W m h hS
  obtain ⟨T', h_loc_10516, _, _, U', hU', hT'⟩ := exists_same_power_classes_target W m h hT
  rw [L.relation_eq_of_same_power_classes (L.sum_bilinear_columns_mul_transpose analytic_condition_12 h_loc_10516), L.relation_eq_of_same_power_classes analytic_condition_12, L.relation_eq_of_same_power_classes h_loc_10516, column_weight_eq_finrank_mul W hU hU' hS' hT']

theorem configuration_measure_of_move_compatibility (h : MatrixMoveCompatibility r) {ρ : MonotoneSubspacePair r} (m : ConfigurationQuotientModel ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (ProductMatrixModel r I I')) : configuration_measure_condition_1 configuration_space.ProjectiveKobayashiChain m.F :=
  fun I I' hd => bounded_multiplier_of_filtered_subspace _ _ (matrix_move_product_compatibility h m hd (w I I' hd).some)

end Ari_102.FiniteConfigurations
