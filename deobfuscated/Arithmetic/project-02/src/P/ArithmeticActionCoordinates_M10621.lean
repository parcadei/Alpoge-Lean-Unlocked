module
public import P.GrowthDualityHypotheses_M48503
public import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_bound_8

theorem mem_intermediate_field_of_fixed {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [IsAlgClosure F E]
    (L : IntermediateField F E) {a : E} (h : ∀ τ : E ≃ₐ[F] E, (∀ t ∈ L, τ t = t) → τ a = a) : a ∈ L := by
  have : IsGalois F E := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  exact fun τ hτ => h τ ((IntermediateField.mem_fixingSubgroup_iff L τ).mp hτ)

theorem arithmetic_action_coordinates (S : SmoothHomogeneousPresentation) (τ : S.E ≃ₐ[S.k] S.E) {p : S.G.FieldValuedPoint S.E} {x : Fin (S.r + 1) → S.E} (h : p.BaseChangeCompatibility x) :
    (S.arithmeticAction_1 τ p).BaseChangeCompatibility fun l => τ (x l) := by
  exact S.G.base_change_compatibility_map S.homogeneous (τ : S.E →ₐ[S.k] S.E) h

theorem finite_bound_of_coordinate_one {r : ℕ} {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (hΛ : ∀ b, Λ b = ∅) {F : Type}
    [Field F] [NumberField F] (w : NumberField.FinitePlace F) {x : Fin (r + 1) → F} {o : Fin (r + 1)} (ho : x o = 1) :
    finite_place_coordinate_condition_1 Λ w x := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun l => w (x l)) Finset.univ_nonempty
  refine ⟨m, hΛ m, fun h0 => ?_, fun l => hm l (Finset.mem_univ l)⟩
  have h1 := hm o (Finset.mem_univ o)
  rw [ho, h0, map_one, map_zero] at h1
  exact absurd h1 (by norm_num)

end Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
