import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

theorem intermediate_field_valuation_bound_17 : valuation_extension_condition_76 := by
  intro hX k F _ _ _ hF L hL
  obtain ⟨x, hxL, h_arg_2663⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hL)
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c hc =>
    h_arg_2663 (IntermediateField.mem_bot.mpr ⟨c, hc.symm⟩)
  obtain ⟨trace_bound_of_entry_bounds, hfin⟩ := hX k F x hxc
  set x' : L := ⟨x, hxL⟩
  set M : IntermediateField k L := IntermediateField.adjoin k {x'}
  let _ : Algebra M F := ((algebraMap L F).comp (algebraMap M L)).toAlgebra
  have _ : IsScalarTower M L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have is_unit_of_matrix_base_change : M.map L.val = IntermediateField.adjoin k {x} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let e : IntermediateField.adjoin k {x} ≃+* M :=
    ((M.equivMap L.val).trans (IntermediateField.equivOfEq is_unit_of_matrix_base_change)).symm.toRingEquiv
  have _ : FiniteDimensional M F :=
    Module.Finite.of_equiv_equiv e (RingEquiv.refl F) (by
      ext y
      obtain ⟨w, rfl⟩ := e.symm.surjective y
      have key : ((e.symm w : IntermediateField.adjoin k {x}) : F) = ((w : L) : F) := rfl
      simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.apply_symm_apply,
        RingEquiv.refl_apply]
      exact key.symm)
  have _ : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite M L F
  refine ⟨⟨hF.is_alg_closed, hF.field_identity_eq, x', ?_, FiniteDimensional.left M L F⟩, inferInstance⟩
  exact (transcendental_algebraMap_iff (A := F) (algebraMap L F).injective).mp trace_bound_of_entry_bounds

end w_arith.IntermediateFieldIndependence_2
