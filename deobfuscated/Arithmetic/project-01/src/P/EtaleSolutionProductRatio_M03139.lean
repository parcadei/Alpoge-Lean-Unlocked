import P.NumberFieldCoordinateConditions_M62711
import P.ExistsBoundedConjugateFields_M48771
set_option autoImplicit false

theorem CanonicalHeights_1.P.eta_100 (he : CanonicalHeights_1.weighted_polynomial_atlas_transform) : CanonicalHeights_1.number_field_absolute_value_bound_1 := by
  intro ι κ μ _ _ _ x y z Δ a b C h_ne_zero_33 hy hz C0 h
  obtain ⟨F, _, hF⟩ := CanonicalHeights_1.P.RationalMatrixFamilyBounds.exists_bounded_conjugate_fields (insert Δ (Set.range x ∪ Set.range y ∪ Set.range z))
    ((((Set.finite_range x).union (Set.finite_range y)).union (Set.finite_range z)).insert Δ)
  obtain ⟨x, rfl⟩ : ∃ x' : ι → F, x = algebraMap F CanonicalHeights_1.Q ∘ x' := ⟨fun i => ⟨x i, hF _ (Or.inr (Or.inl (Or.inl ⟨i, rfl⟩)))⟩, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y' : κ → F, y = algebraMap F CanonicalHeights_1.Q ∘ y' := ⟨fun i => ⟨y i, hF _ (Or.inr (Or.inl (Or.inr ⟨i, rfl⟩)))⟩, rfl⟩
  obtain ⟨z, rfl⟩ : ∃ z' : μ → F, z = algebraMap F CanonicalHeights_1.Q ∘ z' := ⟨fun i => ⟨z i, hF _ (Or.inr (Or.inr ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨Δ, rfl⟩ : ∃ d : F, Δ = algebraMap F CanonicalHeights_1.Q d := ⟨⟨Δ, hF _ (Or.inl rfl)⟩, rfl⟩
  rw [he ι F _ x, he κ F _ y, he μ F _ z]
  exact CanonicalHeights_1.P.RationalMatrixFamilyBounds.prime_specialization_of_uniformizer (L := CanonicalHeights_1.Q) x a b C (fun e => h_ne_zero_33 (by rw [e, map_zero])) (fun e => hy (by rw [e]; exact funext fun _ => map_zero _))
    (fun e => hz (by rw [e]; exact funext fun _ => map_zero _)) C0 h
