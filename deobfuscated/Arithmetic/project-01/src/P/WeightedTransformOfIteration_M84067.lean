import P.NumberFieldCoordinateConditions_M62711
import P.ArithmeticAction_M01580
set_option autoImplicit false

open Module in
theorem CanonicalHeights_1.P.weighted_transform_of_iteration : CanonicalHeights_1.weighted_polynomial_atlas_transform := by
  intro ι F _ _ _ i y
  have := Fintype.ofFinite ι
  have f : FiniteDimensional ℚ i.toRatAlgHom.fieldRange := (AlgHom.equivFieldRange _).toLinearEquiv.finiteDimensional
  have n : NumberField i.toRatAlgHom.fieldRange := { to_finiteDimensional := f }
  unfold CanonicalHeights_1.ht
  refine IsGreatest.csSup_eq ⟨⟨i.toRatAlgHom.fieldRange, n, i.codRestrict i.toRatAlgHom.fieldRange (fun a => ⟨a, rfl⟩) ∘ y, rfl, (AlgebraicCoordinates_1.map_ad_intertwiner _ y).symm⟩, ?_⟩
  rintro _ ⟨K, _, z, e, rfl⟩
  refine le_of_eq ?_
  have : FiniteDimensional ℚ K := NumberField.to_finiteDimensional
  have : NumberField (K ⊔ i.toRatAlgHom.fieldRange : CanonicalHeights_1.LevelFieldConditions) := { to_finiteDimensional := IntermediateField.finiteDimensional_sup _ _ }
  exact (AlgebraicCoordinates_1.map_ad_intertwiner (IntermediateField.inclusion (le_sup_left : K ≤ K ⊔ i.toRatAlgHom.fieldRange)).toRingHom z).symm.trans
    ((congrArg AlgebraicCoordinates_1.lie_hom_of_commutator (funext fun j => Subtype.ext (congrFun e j).symm)).trans
      (AlgebraicCoordinates_1.map_ad_intertwiner (i.codRestrict (K ⊔ i.toRatAlgHom.fieldRange : CanonicalHeights_1.LevelFieldConditions) fun a => (le_sup_right : i.toRatAlgHom.fieldRange ≤ K ⊔ i.toRatAlgHom.fieldRange) (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)) y))
