module
public import P.BinaryMapMatrixReduction_M87487

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

namespace coordinate_derivation_of_ideal_conditions

variable {F : Type} [Field F] {δ : ℕ}

theorem number_field_bound_mono {f : HomogeneousBinaryMap F δ} {B C : ℕ} (h : f.binary_map_bound_condition B) (hBC : B ≤ C) : f.binary_map_bound_condition C :=
  le_trans h (by exact_mod_cast hBC)

end coordinate_derivation_of_ideal_conditions

open coordinate_derivation_of_ideal_conditions in
theorem number_field_ideal_bound_holds : coordinate_derivation_of_ideal_conditions := by
  intro h_arg_4026 hMin F _ _ H δ hδ
  obtain ⟨B, hB⟩ := H δ hδ
  refine ⟨max B 2, fun f => ?_⟩
  by_cases h2 : f.binary_map_bound_condition 2
  · exact number_field_bound_mono h2 (le_max_right B 2)
  · obtain ⟨g, M, hfg, hg⟩ := hMin F δ f h2
    exact number_field_bound_mono ((h_arg_4026 F δ f g M B hfg).mp (hB g hg)) (le_max_left B 2)

end w_arith.uniform_boundedness_of_preperiodic_points
