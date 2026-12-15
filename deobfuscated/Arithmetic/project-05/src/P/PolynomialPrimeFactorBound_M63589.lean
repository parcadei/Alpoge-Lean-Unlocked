module
public import P.PrimeBound_M29757

public section

namespace Corollaries_1

open AbcStatement_1

theorem polynomial_prime_factor_bound : prime_residue_condition_27 := by
  intro h_loc_1568
  refine ⟨fun H ε hε => ?_, fun H ε hε => ?_⟩
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hc hab => ?_⟩
    rw [← h_loc_1568]
    exact hK a b c ha hb hab hc
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hab hc => ?_⟩
    rw [h_loc_1568]
    exact hK a b c ha hb hc hab

end Corollaries_1
