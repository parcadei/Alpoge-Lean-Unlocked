import P.AdmissiblePairOfWeightNonpos_M74285

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

theorem prime_residue_condition_holds_15 : character_sum_eq_term_add_erase := by
  intro p _ _ W _ σ Γ _ _ Z x s i int_109 hx hi
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar int_109 hx
  rw [← uniformized_polar_family_bound h_loc_5357 (s.notMem_erase i) fun j _ => hmem j, Finset.insert_erase hi]

end w_arith.E.PrimePowerResidues
