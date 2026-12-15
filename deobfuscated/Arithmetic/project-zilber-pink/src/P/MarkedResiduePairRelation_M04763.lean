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
  fin_cases i <;> simp [marked_label, marked_labels, PolynomialEliminationData.max_101, marked_residue_condition, mul_eq_map_inv_of_inv_eq, SiegelGeneratorStep] <;> omega

theorem exists_paired_positions (κ : ℕ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → double_block_equiv)
    (hm : Moc_101 κ → Λ), Function.Injective pos ∧
    (∀ i j, dist (pos (hm (i, true, j))) (pos (hm (i, false, j))) = κ) ∧
    (∀ p q, dist (pos p) (pos q) ≤ 4 * κ + 8) ∧
    ∀ h : ℕ, 0 < h → ∀ load : EquivariantResidueModel (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) →
      ∃ π : PairedFrameCondition (κ * h) → Λ,
      ∑ s, ∑ i, load s i *
          dist (pos (π (marked_residue_condition s (marked_label i false)))) (pos (π (marked_residue_condition s (marked_label i true)))) ≤
        √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
      ∀ e, dist (pos (π (measure_condition_of_local_transfer e))) (pos (hm (rescale_ultrascale e))) ≤ 3 := by
  open FiniteCounting_3 in
  refine ⟨eli_100 κ, inferInstance, inferInstance, (exists_alg_closed_valuation_extension ·), fun e => ⟨exists_valuation_adapted_coordinates e, adapted_coordinate_mem e⟩,
    valuation_extension_injective.comp Subtype.val_injective, dist_paired_coordinates,
    fun p q => by linarith [dist_le_four_mul_scale p.2 q.2], fun h hh load hl => ?_⟩
  obtain ⟨s, hs, hsum⟩ := exists_subset_shift_of_norm_le hh (W := _ × _)
    (fun w => mul_eq_map_inv_of_inv_eq (marked_residue_condition w.1 (marked_label w.2 false))) (fun w => mul_eq_map_inv_of_inv_eq (marked_residue_condition w.1 (marked_label w.2 true)))
    (fun w => marked_residue_pair_relation w.1 w.2) (Function.uncurry load) (fun w => hl w.1 w.2)
  refine ⟨fun e => ⟨box h s (mul_eq_map_inv_of_inv_eq e), box_mem_elimination_bound hs e⟩, ?_,
    fun e => by linarith [rescaled_coordinate_bound hs e]⟩
  simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using hsum

end finite_index_family_2

end Ari_102
