module
public import P.DedekindIdealOfUniformBounds_M20550

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1

open w_arith.uniform_boundedness_of_preperiodic_points

namespace primitive_recursive_construction_1

variable {F : Type} [Field F] {δ : ℕ}

theorem number_field_bound_mono {f : HomogeneousBinaryMap F δ} {B C : ℕ} (h : f.binary_map_bound_condition B) (hBC : B ≤ C) : f.binary_map_bound_condition C :=
  le_trans h (by exact_mod_cast hBC)

end primitive_recursive_construction_1

open primitive_recursive_construction_1 in
theorem field_construction_primrec : primitive_recursive_construction_1 := by
  intro h_arg_4026 hMin F _ _ B hB δ hδ f
  by_cases h2 : f.binary_map_bound_condition 2
  · exact number_field_bound_mono h2 (by omega)
  · obtain ⟨g, M, hfg, hg⟩ := hMin F δ f h2
    exact number_field_bound_mono ((h_arg_4026 F δ f g M (B δ) hfg).mp (hB δ hδ g hg)) (by omega)

end w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1
