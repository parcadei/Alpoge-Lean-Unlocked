import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

namespace absolute_value_restriction_1

variable {F K : Type} [Field F] [Algebra F base_field] [Field K] [Algebra base_field K] {n : ℕ}
  (C : GaloisEquivariantPlaneData F K n)

def finite_base_intermediate_field : IntermediateField base_field K where
  carrier := {x | ∃ Z : Finset base_field, ∀ γ : base_field ≃ₐ[F] base_field, (∀ a ∈ Z, γ a = a) → C.ρ γ x = x}
  mul_mem' := by
    rintro x y ⟨Z, int_109⟩ ⟨Z', hZ'⟩
    refine ⟨Z ∪ Z', fun γ hγ => ?_⟩
    rw [map_mul, int_109 γ fun a ha => hγ a (Finset.mem_union_left _ ha),
      hZ' γ fun a ha => hγ a (Finset.mem_union_right _ ha)]
  add_mem' := by
    rintro x y ⟨Z, int_109⟩ ⟨Z', hZ'⟩
    refine ⟨Z ∪ Z', fun γ hγ => ?_⟩
    rw [map_add, int_109 γ fun a ha => hγ a (Finset.mem_union_left _ ha),
      hZ' γ fun a ha => hγ a (Finset.mem_union_right _ ha)]
  algebraMap_mem' := by
    intro c
    refine ⟨{c}, fun γ hγ => ?_⟩
    rw [C.map_aeval_eq_aeval_map_of_compatible, hγ c (Finset.mem_singleton_self c)]
  inv_mem' := by
    rintro x ⟨Z, int_109⟩
    exact ⟨Z, fun γ hγ => by rw [map_inv₀, int_109 γ hγ]⟩

theorem generated_intermediate_field_eq_top : finite_base_intermediate_field C = ⊤ := by
  apply eq_top_iff.2
  rw [← C.energy_gap_le_perturbed_norm_sq.1]
  exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨∅, fun γ _ => C.fix γ i⟩)

end absolute_value_restriction_1

theorem absolute_value_restriction_1 : number_field_abs_extension_condition := by
  intro F K _ _ _ _ _ _ n C S
  have h : ∀ φ ∈ S, ∃ Z : Finset base_field, ∀ γ : base_field ≃ₐ[F] base_field, (∀ a ∈ Z, γ a = a) →
      C.ρ γ φ = φ := by
    intro φ _
    have hφ : φ ∈ absolute_value_restriction_1.finite_base_intermediate_field C := by
      rw [absolute_value_restriction_1.generated_intermediate_field_eq_top]; exact IntermediateField.mem_top
    exact hφ
  choose Z int_109 using h
  refine ⟨S.attach.biUnion fun φ => Z φ.1 φ.2, ?_⟩
  intro E _ _ _ hE φ hφ γ hγ
  apply int_109 φ hφ γ
  intro a ha
  obtain ⟨c, rfl⟩ := hE a (Finset.mem_biUnion.2 ⟨⟨φ, hφ⟩, Finset.mem_attach _ _, ha⟩)
  exact hγ c

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
