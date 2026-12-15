module
public import P.ProjectiveDifferentialForm_M39175

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def exterior_differential_map_1 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def exterior_differential_map : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (exterior_differential_map_1 L K L' K')

private lemma map_exterior_differentials (v : Fin g → Ω[K⁄L]) :
    exterior_differential_map L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [exterior_differential_map, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma differential_map_scaling (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    exterior_differential_map L K L' K' (k • x) = algebraMap K K' k • exterior_differential_map L K L' K' x := by
  rw [map_smul, algebraMap_smul]

private lemma map_field_algebra_eq (f : Fin (g + 1) → K) :
    exterior_differential_map L K L' K' (projective_differential_form L f) =
      projective_differential_form L' (fun j => algebraMap K K' (f j)) := by
  simp only [projective_differential_form, map_sum, differential_map_scaling, map_exterior_differentials, KaehlerDifferential.map_D,
    map_mul, map_pow, map_neg, map_one]

private lemma map_base_change_volume_form [NumberField L] (m : AffineFunctionFieldModel L K g) :
    exterior_differential_map L K L' K' (m.base_change_volume_form L K) = m.base_change_volume_form L' K' := by
  rw [AffineFunctionFieldModel.base_change_volume_form, AffineFunctionFieldModel.base_change_volume_form, differential_map_scaling, map_exterior_differentials]
  simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]

end Transport

theorem finite_support_condition_holds_1 : finite_support_condition_1 := by
  intro g L K _ _ _ _ m L' _ _ _ K' _ _ _ _ _ _ f e h
  rw [← map_field_algebra_eq L K L' K', h, differential_map_scaling, map_base_change_volume_form]

end w_arith.AbelianHeights_1
