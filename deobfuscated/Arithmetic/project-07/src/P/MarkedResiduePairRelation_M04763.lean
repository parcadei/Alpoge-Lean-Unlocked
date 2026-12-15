module

public import P.LocalValuationTransfer_M87689
public import P.MaxEntryValuationLtInverseBound_M95262
import P.ExistsValuationAdaptedCoordinates_M49778

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace finite_index_family_2

def marked_labels : Fin 4 → MarkedLabel := ![(0, false), (1, false), (0, true), (1, true)]

def marked_label (i : Fin 4) (b : Bool) : MarkedLabel := marked_labels (PolynomialEliminationData.max_101 i b)

open FiniteCounting_3 in
private theorem marked_residue_pair_relation {g : ℕ} (s : EquivariantResidueModel g) (i : Fin 4) :
    SiegelGeneratorStep (mul_eq_map_inv_of_inv_eq (marked_residue_condition s (marked_label i false))) (mul_eq_map_inv_of_inv_eq (marked_residue_condition s (marked_label i true))) ∨
      SiegelGeneratorStep (mul_eq_map_inv_of_inv_eq (marked_residue_condition s (marked_label i true))) (mul_eq_map_inv_of_inv_eq (marked_residue_condition s (marked_label i false))) := by
  fin_cases i <;> simp [SiegelGeneratorStep, mul_eq_map_inv_of_inv_eq, marked_residue_condition, marked_label, marked_labels, PolynomialEliminationData.max_101] <;> omega

theorem exists_paired_positions (κ : ℕ) : ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → double_block_equiv)
    (hm : Moc_101 κ → Λ), Function.Injective pos ∧ (∀ i j, dist (pos (hm (i, true, j))) (pos (hm (i, false, j))) = κ) ∧
    (∀ p q, dist (pos p) (pos q) ≤ 4 * κ + 8) ∧
    ∀ h : ℕ, 0 < h → ∀ load : EquivariantResidueModel (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : PairedFrameCondition (κ * h) → Λ,
      ∑ s, ∑ i, load s i * dist (pos (π (marked_residue_condition s (marked_label i false)))) (pos (π (marked_residue_condition s (marked_label i true)))) ≤
        √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
      ∀ e, dist (pos (π (measure_condition_of_local_transfer e))) (pos (hm (rescale_ultrascale e))) ≤ 3 := by
  refine ⟨FiniteCounting_3.eli_100 κ, inferInstance, inferInstance, fun p => FiniteCounting_3.exists_alg_closed_valuation_extension p, fun e => ⟨_, FiniteCounting_3.adapted_coordinate_mem e⟩,
    FiniteCounting_3.valuation_extension_injective.comp Subtype.val_injective, FiniteCounting_3.dist_paired_coordinates, fun p q => ?_, fun h hh load hl => ?_⟩
  · linarith [FiniteCounting_3.dist_le_four_mul_scale p.2 q.2]
  · obtain ⟨t, ht, h_loc_2824⟩ := FiniteCounting_3.exists_subset_shift_of_norm_le hh
      (fun w : EquivariantResidueModel (κ * h) × Fin 4 => FiniteCounting_3.mul_eq_map_inv_of_inv_eq (marked_residue_condition w.1 (marked_label w.2 false)))
      (fun w => FiniteCounting_3.mul_eq_map_inv_of_inv_eq (marked_residue_condition w.1 (marked_label w.2 true))) (fun w => marked_residue_pair_relation w.1 w.2)
      (fun w => load w.1 w.2) fun w => hl w.1 w.2
    refine ⟨fun e => ⟨_, FiniteCounting_3.box_mem_elimination_bound ht e⟩, ?_, fun e => ?_⟩
    · simpa only [Fintype.sum_prod_type] using h_loc_2824
    · linarith [FiniteCounting_3.rescaled_coordinate_bound ht e]

end finite_index_family_2

end Ari_102
