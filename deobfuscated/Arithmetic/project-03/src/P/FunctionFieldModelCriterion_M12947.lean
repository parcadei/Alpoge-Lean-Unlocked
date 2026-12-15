module
public import P.DedekindExtensionCondition_M65650

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def kahler_exterior_base_change (g : ℕ) :
    Ω[K⁄L] [⋀^Fin g]→ₗ[K] (⋀[K']^g Ω[K'⁄L']) where
  toMultilinearMap :=
    ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      (fun _ => KaehlerDifferential.map L L' K K')
  map_eq_zero_of_eq' v i j wed_100 hij := by
    exact (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
      (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [wed_100]) hij

private def exterior_differential_map_2 (g : ℕ) : (⋀[K]^g Ω[K⁄L]) →ₗ[K] (⋀[K']^g Ω[K'⁄L']) :=
  exteriorPower.alternatingMapLinearEquiv (kahler_exterior_base_change (L := L) (L' := L') g)

private theorem function_field_model_criterion [NumberField L] {g : ℕ} (m : AffineFunctionFieldModel L K g) :
    exterior_differential_map_2 (L := L) (L' := L') (K' := K') g m.gram_form_eq_quadratic_of_sum = m.base_change_volume_form L' K' := by
  rw [AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum, AffineFunctionFieldModel.base_change_volume_form, map_smul, exterior_differential_map_2,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, ← algebraMap_smul K']
  congr 1
  change (exteriorPower.ιMulti K' g) (fun j => KaehlerDifferential.map L L' K K'
    (KaehlerDifferential.D L K (m.coord j : K))) = _
  simp only [KaehlerDifferential.map_D]

theorem number_field_model_theorem : base_change_volume_forms_eq := by
  intro g L K _ _ _ _ m m' h L' K' _ _ _ _ _ _ _ _
  rw [← function_field_model_criterion, ← function_field_model_criterion, show m.gram_form_eq_quadratic_of_sum = m'.gram_form_eq_quadratic_of_sum from h]

end w_arith.AbelianHeights_1
