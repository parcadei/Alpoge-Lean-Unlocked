module
public import P.ExistsIntermediateFieldOfAnnihilators_M08889

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
open Module

theorem extension_bound_of_annihilating_polynomials {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    (F₁ : IntermediateField F E) [NumberField F₁] {ν : Type} [Fintype ν] (e : ν → E) (exists_continuous_polynomial_divided_difference : ν → ℕ)
    (hd : ∀ l, ∃ p : Polynomial F₁, p ≠ 0 ∧ p.natDegree ≤ exists_continuous_polynomial_divided_difference l ∧ Polynomial.aeval (e l) p = 0) :
    ∃ (F' : IntermediateField F E) (_ : NumberField F'), F₁ ≤ F' ∧ (∀ l, e l ∈ F') ∧
      finrank F F' ≤ finrank F F₁ * ∏ l, exists_continuous_polynomial_divided_difference l := by
  classical
  obtain ⟨F'', h_loc_19734, he, exists_weighted_homogeneous_monic_relation⟩ := growth_duality_local_valuation_bound.exists_intermediate_field_of_annihilators (F := F₁) (E := E) e exists_continuous_polynomial_divided_difference hd
  have : NumberField F'' := h_loc_19734
  let φ : F'' ≃ₐ[F] F''.restrictScalars F :=
    { toFun := fun x => ⟨x, x.2⟩
      invFun := fun x => ⟨x, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have : NumberField (F''.restrictScalars F) := NumberField.of_ringEquiv _ _ φ.toRingEquiv
  refine ⟨F''.restrictScalars F, inferInstance, fun x hx => ?_, he, ?_⟩
  · exact (IntermediateField.mem_restrictScalars F).2 (by simpa using F''.algebraMap_mem ⟨x, hx⟩)
  · have : Module.Free F₁ F'' := Module.Free.of_divisionRing F₁ F''
    rw [← φ.toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank F F₁ F'']
    exact Nat.mul_le_mul_left _ exists_weighted_homogeneous_monic_relation

end Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
