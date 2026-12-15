module
public import P.VariableMemDegreeOne_M99097

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem irrelevant_not_le_bot :
    ¬HomogeneousIdeal.irrelevant binary_polynomial_spaces ≤ ⊥ := by
  intro h
  have hX : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ HomogeneousIdeal.irrelevant binary_polynomial_spaces := by
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_ne binary_polynomial_spaces (variable_mem_degree_one 0) one_ne_zero]
  have hbot : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ (⊥ : HomogeneousIdeal binary_polynomial_spaces).toIdeal :=
    h hX
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hbot
  exact X_ne_zero 0 hbot

private noncomputable def binary_projective_point : ProjectiveSpectrum binary_polynomial_spaces where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le := irrelevant_not_le_bot

private theorem closure_generic_point_eq_univ :
    closure ({binary_projective_point} : Set (ProjectiveSpectrum binary_polynomial_spaces)) = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  rw [← ProjectiveSpectrum.le_iff_mem_closure, ← ProjectiveSpectrum.as_ideal_le_as_ideal]
  exact bot_le

private theorem base_scheme_irreducible : IrreducibleSpace base_scheme_1 := by
  rw [irreducibleSpace_def]
  have h := (isIrreducible_singleton (x := binary_projective_point)).closure
  rw [closure_generic_point_eq_univ] at h
  exact h

private theorem base_scheme_stalk_reduced (x : base_scheme_1) :
    _root_.IsReduced (base_scheme_1.presheaf.stalk x) := by
  have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  have : _root_.IsReduced
      (HomogeneousLocalization.AtPrime binary_polynomial_spaces x.asHomogeneousIdeal.toIdeal) :=
    isReduced_of_injective (algebraMap _ (Localization.AtPrime x.asHomogeneousIdeal.toIdeal))
      (HomogeneousLocalization.val_injective _)
  exact isReduced_of_injective (Proj.stalkIso binary_polynomial_spaces x).hom.hom
    (Proj.stalkIso binary_polynomial_spaces x).commRingCatIsoToRingEquiv.injective

theorem integral_integer_property : scheme_condition_8 := by
  have := base_scheme_irreducible
  have : AlgebraicGeometry.IsReduced base_scheme_1 :=
    @isReduced_of_isReduced_stalk _ base_scheme_stalk_reduced
  exact isIntegral_of_irreducibleSpace_of_isReduced base_scheme_1

end w_arith.V.SchemeSetting_1
