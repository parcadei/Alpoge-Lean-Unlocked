import P.ExistsSubstHomPreservingConstant_M19671
import P.ValuationSpanLe_M21755
set_option autoImplicit false
namespace UniformPoints_1.ValuationIntegrality_7
open Set

theorem pointed_extension_bound {K ι : Type} [Field K] [Fintype ι] {b : ι → K} {O : ValuationSubring K} {γ : O.ValueGroup} : UniformBounds_1.ht b O ≤ γ ↔ 1 ≤ γ ∧ ∀ i, O.valuation (b i) ≤ γ :=
  max_le_iff.trans (and_congr_right' (Finset.sup_le_iff.trans ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩))

theorem exists_injective_aeval_in_adjoin : UniformPoints_1.subst_hom_valuation_extension := by
  intro k K _ _ _ _ ι _ ξ
  obtain ⟨n, l, y, a1, a2, a3⟩ := exists_span_tuple_of_valuation_control (k := k) ξ
  refine ⟨n, l, y, a1, a2, fun O hO => ?_, fun i => int _ _ fun O h => (O.valuation_le_one_iff _).1 (a3 O (fun a => h _ (Subalgebra.algebraMap_mem _ a)) 1 le_rfl
    (fun j => (O.valuation_le_one_iff _).2 (h _ (Algebra.subset_adjoin ⟨j, rfl⟩))) i)⟩
  have evr_100 := (pointed_extension_bound (b := ξ) (O := O)).1 le_rfl
  have blm_100 := (pointed_extension_bound (b := y) (O := O)).1 le_rfl
  exact le_antisymm (pointed_extension_bound.2 ⟨blm_100.1, a3 O hO _ blm_100.1 blm_100.2⟩) (pointed_extension_bound.2 ⟨evr_100.1, fun j => valuation_span_le O hO evr_100.2 (a2 j)⟩)

end UniformPoints_1.ValuationIntegrality_7
