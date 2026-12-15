module
public import P.PeriodNeighborhood_M54826

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open KaehlerDifferential

variable {g : ℕ} {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private lemma scalar_actions_commute : SMulCommClass L' K K' :=
  ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩

attribute [local instance] scalar_actions_commute

variable (g L K L' K') in
private def exterior_differential_base_change_1 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  { ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      fun _ => (KaehlerDifferential.map L L' K K').restrictScalars K with
    map_eq_zero_of_eq' := fun v i j wed_100 hij =>
      (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
        (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [wed_100]) hij }

variable (g L K L' K') in
private def exterior_differential_map : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (exterior_differential_base_change_1 g L K L' K')

private lemma exterior_derivative_base_change (c : K) (x : Fin g → K) :
    exterior_differential_map g L K L' K' (c • exteriorPower.ιMulti K g fun j => D L K (x j)) =
      algebraMap K K' c • exteriorPower.ιMulti K' g fun j => D L' K' (algebraMap K K' (x j)) := by
  rw [LinearMap.map_smul, exterior_differential_map, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    algebraMap_smul]
  simp [exterior_differential_base_change_1]

theorem number_field_algebra_property : base_change_volume_forms_proportional := by
  intro g L K _ _ _ _ m m₀ a L' K' _ _ _ _ _ _ _ _ h
  have h' := congrArg (exterior_differential_map g L K L' K') h
  simp only [AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum, ← smul_assoc, smul_eq_mul] at h'
  rw [exterior_derivative_base_change, exterior_derivative_base_change, map_mul, mul_smul,
    ← IsScalarTower.algebraMap_apply] at h'
  exact h'

end w_arith.AbelianHeights_1
