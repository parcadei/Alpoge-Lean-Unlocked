module
public import P.DegreeMajorant_M53100
public import P.SumLogNormLe_M00377
public import P.LogHeightAlgebraMapEqFinrankMul_M31855

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

theorem intermediate_field_condition_of_bounds (hN : field_height_bound_satisfies_degree_bound) (hG : extension_growth_of_degree_majorant) :
    intermediate_field_condition_47 :=
  hG _ hN

theorem degree_bound_pos (B : ℕ → ℕ → ℕ) (d : ℕ) : 0 < degree_majorant B d :=
  Nat.mul_pos d.succ_pos (Nat.succ_pos _)

theorem intermediate_field_criterion_of_bounds (hN : field_height_bound_satisfies_degree_bound) (hG : extension_growth_of_degree_majorant)
    (hF : subfield_constant_of_extension_growth) (hD : number_field_tower_condition_4) :
    intermediate_field_criterion_1 := fun A C hA hC ↦
  hD _ number_field_log_height_estimate (hF A C _ (degree_bound_pos _) height_one_place_estimate hC
    (intermediate_field_condition_of_bounds hN hG) hA)

theorem intermediate_field_condition_of_bounds_1 (hN : field_height_bound_satisfies_degree_bound) (hG : extension_growth_of_degree_majorant)
    (hF : subfield_constant_of_extension_growth) (hD : intermediate_field_condition_1) : number_field_extension_condition_4 :=
  fun A C hA hC ↦ hD _ (hF A C _ (degree_bound_pos _) height_one_place_estimate hC
    (intermediate_field_condition_of_bounds hN hG) hA)

end Corollaries_1
