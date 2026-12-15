import P.GeometricDegreeBound_M56823

namespace AbelianSetting_1.jacobian_finiteness_reduction
open NumberField Module Height

theorem exists_number_field_lift {F : Ground_1} [NumberField F] (F' : IntermediateField F Algebraic_1) [NumberField F']
    {ι : Type} (y : ι → F') :
    ∃ (F'' : Ground_1) (_ : NumberField F'') (y'' : ι → F''), F ≤ F'' ∧ (∀ l, (y'' l : Algebraic_1) = y l) ∧
      finrank ℚ F'' = finrank ℚ F * finrank F F' ∧ logHeight y'' = logHeight y := by
  have : NumberField (F'.restrictScalars ℚ) := ‹NumberField F'›
  have : FiniteDimensional F F' := Module.Finite.of_restrictScalars_finite ℚ F F'
  refine ⟨F'.restrictScalars ℚ, inferInstance, fun l => ⟨y l, (y l).2⟩, fun x hx => ?_, fun _ => rfl,
    (Module.finrank_mul_finrank ℚ F F').symm, rfl⟩
  exact (IntermediateField.mem_restrictScalars ℚ).2 (F'.algebraMap_mem ⟨x, hx⟩)

end AbelianSetting_1.jacobian_finiteness_reduction
