module
public import P.LocalizedPolynomialAdjoinRoot_M80466

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

theorem finite_submodule_principle : valuation_extension_condition_26 := by
  classical
  intro k Λ D _ _ _ _ S _ _ v wed_100
  have eva_108 : ∀ j, LinearMap.ker (Fintype.linearCombination k (v j)) ≠ ⊤ := by
    intro j htop
    obtain ⟨l, hl⟩ := Function.ne_iff.mp (wed_100 j)
    have hmem : Pi.single l (1 : k) ∈ LinearMap.ker (Fintype.linearCombination k (v j)) :=
      htop ▸ Submodule.mem_top
    exact hl (by simpa [Fintype.linearCombination_apply_single] using hmem)
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ eva_108
  exact ⟨c, fun j => by simpa [Fintype.linearCombination_apply] using hc j⟩

end w_arith.AbelianHeights_1.valuation_level_condition
