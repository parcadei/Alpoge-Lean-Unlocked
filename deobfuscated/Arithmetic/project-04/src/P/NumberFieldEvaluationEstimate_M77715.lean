import P.ValuationSubringExtensionCondition_M44815
import P.TendstoOfFlatValuationTransfer_M55610
set_option autoImplicit false
namespace ValuedFieldExtensions_3.DifferentialGeneratingSystem
open Submodule
theorem number_field_evaluation_estimate : eval_zero_set_volume_zero := fun _ _ _ _ _ _ _ _ _ x X s _ h k => complex_binary_matrix.number_field_evaluation_estimate fun j => complex_binary_matrix.tendsto_of_flat_valuation_transfer _ (span_le.2 (Set.range_subset_iff.2 k)) fun O o z => by
  obtain ⟨i, -, q⟩ := (Finset.le_sup_iff (pow_pos (O.valuation.pos_iff.2 z) s)).1
    ((pow_le_pow_left' (Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ j)) s).trans (h O o))
  exact ⟨X i, subset_span ⟨i, rfl⟩, q⟩
theorem bound_of_valuation_tests : trace_mem_span_pow_of_valuation_bounds := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j i t h => complex_binary_matrix.bound_of_valuation_tests i t fun O o _ a b =>
  (h O o).trans (pow_le_pow_left' (max_le a (Finset.sup_le fun i _ => b i)) j)
end ValuedFieldExtensions_3.DifferentialGeneratingSystem
