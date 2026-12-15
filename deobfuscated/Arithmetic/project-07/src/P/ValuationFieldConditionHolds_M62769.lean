module
public import P.HasUniqueValuationExtension_M15773

@[expose] public section

namespace w_arith.tower_pairing_criterion

theorem valuation_field_condition_holds : valuation_extension_property_7 := by
  intro F K _ _ _ _ O O' hO h_loc_12522 hle
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨c, hc⟩ := h_loc_12522.2 x hx
  have hnon : x - algebraMap F K c ∈ O.nonunits :=
    (ValuationSubring.nonunits_le_nonunits.mpr hle) (O'.mem_nonunits_iff.mpr hc)
  have hmem : x - algebraMap F K c ∈ O :=
    (O.valuation_le_one_iff _).mp (le_of_lt (O.mem_nonunits_iff.mp hnon))
  simpa using O.add_mem _ _ hmem (hO.1 c)

end w_arith.tower_pairing_criterion
