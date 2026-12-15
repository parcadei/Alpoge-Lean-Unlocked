module
public import P.IntermediateFieldHypothesis_M26425
public import P.SchemeGeometricCriterion_M06747

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry

section

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

private theorem regular_ring_affine_chart (b : Fin 2)
    (e : Γ(base_scheme_1, standard_chart b) ≃+* Polynomial ℚ) :
    IsRegularRing Γ(base_scheme_1, (affine_chart b).1) :=
  IsRegularRing.of_ringEquiv e.symm

private theorem regular_local_stalk_of_regular_affine (U : base_scheme_1.affineOpens)
    [IsRegularRing Γ(base_scheme_1, U.1)] (y : base_scheme_1) (hy : y ∈ U.1) :
    IsRegularLocalRing (base_scheme_1.presheaf.stalk y) := by
  let p := (U.2.primeIdealOf ⟨y, hy⟩).asIdeal
  let := base_scheme_1.presheaf.algebra_section_stalk (⟨y, hy⟩ : U.1)
  have := U.2.isLocalization_stalk ⟨y, hy⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (base_scheme_1.presheaf.stalk (⟨y, hy⟩ : U.1))).toRingEquiv

theorem geometric_polynomial_field_criterion : number_field_adjoin_condition := by
  intro h y
  obtain hy | hy := scheme_geometric_criterion y
  · obtain ⟨e, -⟩ := h 0
    have := regular_ring_affine_chart 0 e
    exact regular_local_stalk_of_regular_affine (affine_chart 0) y hy
  · obtain ⟨e, -⟩ := h 1
    have := regular_ring_affine_chart 1 e
    exact regular_local_stalk_of_regular_affine (affine_chart 1) y hy

end

end w_arith.V.SchemeSetting_1
