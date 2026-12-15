module
public import P.BombieriLangConjecture_M17540

@[expose] public section

namespace w_arith.V.SchemeSetting_1

theorem has_trdeg_over_rat_of_number_field : bombieri_lang_conjecture_17 := by
  intro k K _ _ _ _ _ n ⟨s, hs⟩
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨s, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hs⟩

end w_arith.V.SchemeSetting_1
