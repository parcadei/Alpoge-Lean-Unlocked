import P.ExistsChartForParameterFiber_M91935
import P.TensorPowerSmul_M14031

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurve_1 TopologicalSpace
open scoped TensorProduct

open integer_integral_property in
theorem integer_integral_criterion : arithmetic_valuation_condition_16 := by
  intro exists_map_of_projective_relations hI hP hC hS hL hF E _ _ C 𝒳 f i m hM hm
  have hf : IsFunctionField_1 E C.field := (exists_map_of_projective_relations.differential_membership_iff E C).1
  obtain ⟨t, ht, -⟩ := hf.1
  obtain ⟨d, h1, hD, hreg, -⟩ := Scheme.absolute_value_bound_condition_holds_1 exists_map_of_projective_relations.toAri_101 E C t ht
  obtain ⟨hA, hH⟩ := hF E C 𝒳 f i m hM hm d t ht h1 hD
  obtain ⟨M, h_loc_3483, hfg, hlo_136⟩ := hL E C.field hf d t m ht h1 hD hm hA
  let L := LinearMap.toSpanSingleton C.field _ (exists_joint_modular_model E m (D E C.field t))
  have hL : ∀ φ, L φ = φ • exists_joint_modular_model E m (D E C.field t) := fun _ => rfl
  have hb := bijective_smul_differential_pow exists_map_of_projective_relations ht m
  have h_loc_4613 : (integral_differential_tensor_lattice C f i m : Set _) = L '' M := by
    ext ω
    obtain ⟨φ, rfl⟩ := hb.2 ω
    rw [h_loc_3483]
    exact (hH φ).trans (Function.Injective.mem_set_image (f := L) hb.1).symm
  refine ⟨fun U δ hU eva_108 => ?_, valuation_base_change_of_order_one hP hM h1 hD m, fun ω => ⟨fun hω y => ?_, fun H => ?_⟩, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (Opens.ne_bot_iff_nonempty U).mp eva_108
    have h := tangent_finrank_eq_trdeg_of_adjoin_eq_top hI hM hy
    obtain ⟨_, e, hg, -, hr, -⟩ := hI E (𝓞 E) C 𝒳 f i hM
    have g : genericPoint 𝒳 ∈ U := hg ▸ h
    obtain ⟨B, θ, -, -, hθ⟩ := exists_chart_for_parameter_fiber hP hM h1 hD h hU
    exact ⟨h, fun a b hab => germ_injective_of_isIntegral 𝒳 _ g (e.injective (by rw [hr U g h, hr U g h, hab])),
      _, (hθ _).mpr rfl, fun ϑ => (hθ ϑ).mp⟩
  · obtain ⟨U, h, ϑ, hy, hU⟩ := prime_ideal_of_principal_kernel hI hP hM h1 hD y
    obtain ⟨a, ha⟩ := (valuation_base_change_of_order_one hP hM h1 hD m ω).mp hω U h ϑ hU
    exact ⟨U, h, ϑ, a, hy, hU, ha⟩
  · obtain ⟨φ, rfl⟩ := hb.2 ω
    exact (hH φ).mpr (curve_derivation_estimate exists_map_of_projective_relations hP hC hS hM ht h1 hD hm φ H)
  · have : integral_differential_tensor_lattice C f i m = M.map (L.restrictScalars (𝓞 E)) := SetLike.coe_injective h_loc_4613
    rw [Module.Finite.iff_fg, this]
    exact hfg.map _
  · have h2 : Submodule.span E (integral_differential_tensor_lattice C f i m : Set _) =
        (Submodule.span E (M : Set C.field)).map (L.restrictScalars E) := by
      rw [h_loc_4613, Submodule.map_span]
      rfl
    rw [h2]
    ext ω
    obtain ⟨φ, rfl⟩ := hb.2 ω
    refine Iff.trans ?_ ((hreg m φ).trans (hlo_136 φ)).symm
    exact Function.Injective.mem_set_image (f := L) hb.1

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
