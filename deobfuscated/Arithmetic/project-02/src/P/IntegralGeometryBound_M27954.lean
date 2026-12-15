module
public import P.VariableMemDegreeOne_M99097

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private def integral_geometry_space : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

private noncomputable instance : Field integral_geometry_space :=
  inferInstanceAs (Field (FractionRing _))

private noncomputable instance : Algebra (MvPolynomial (Fin 2) ℚ) integral_geometry_space :=
  inferInstanceAs (Algebra _ (FractionRing _))

private instance : IsFractionRing (MvPolynomial (Fin 2) ℚ) integral_geometry_space :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

private instance : CharZero integral_geometry_space :=
  charZero_of_injective_algebraMap
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) integral_geometry_space)

private instance : IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) integral_geometry_space :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ integral_geometry_space), ← RingHom.comp_apply, eq_ratCast]

private instance : Algebra.FormallyEtale (MvPolynomial (Fin 2) ℚ) integral_geometry_space :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

private theorem coordinate_ratio_ne_zero :
    KaehlerDifferential.D ℚ integral_geometry_space
      (algebraMap (MvPolynomial (Fin 2) ℚ) integral_geometry_space (X 1) /
        algebraMap (MvPolynomial (Fin 2) ℚ) integral_geometry_space (X 0)) ≠ 0 := by
  set S := MvPolynomial (Fin 2) ℚ
  set L := integral_geometry_space
  let b := (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ S L).basis
    (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2))
  have hb : ∀ i, b i = KaehlerDifferential.D ℚ L (algebraMap S L (X i)) := fun i => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
  have h0 : algebraMap S L (X 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective S L)]
    exact X_ne_zero 0
  intro hD
  have h1 : algebraMap S L (X 1) =
      (algebraMap S L (X 1) / algebraMap S L (X 0)) * algebraMap S L (X 0) :=
    (div_mul_cancel₀ _ h0).symm
  have key : b 1 = (algebraMap S L (X 1) / algebraMap S L (X 0)) • b 0 := by
    rw [hb 1, hb 0, h1, Derivation.leibniz, ← h1, hD, smul_zero, add_zero]
  have := congr_arg (fun v => b.repr v 1) key
  simp at this

private theorem degree_one_coordinate_identity :
    ∃ ψ : HomogeneousLocalization.Away binary_polynomial_spaces (X 0) →+* integral_geometry_space,
      Function.Injective ψ ∧
      ψ (HomogeneousLocalization.Away.mk binary_polynomial_spaces (variable_mem_degree_one 0) 1 (X 1)
          (by simpa using variable_mem_degree_one 1)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) integral_geometry_space (X 1) /
          algebraMap (MvPolynomial (Fin 2) ℚ) integral_geometry_space (X 0) := by
  set S := MvPolynomial (Fin 2) ℚ
  set L := integral_geometry_space
  have hinj : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have h0 : algebraMap S L (X 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    exact X_ne_zero 0
  have hunit : ∀ s : Submonoid.powers (X 0 : S), IsUnit (algebraMap S L s) := by
    rintro ⟨_, n, rfl⟩
    rw [isUnit_iff_ne_zero, map_pow]
    exact pow_ne_zero _ h0
  let φ : Localization.Away (X 0 : S) →+* L :=
    IsLocalization.lift (S := Localization.Away (X 0 : S)) hunit
  have hφ : Function.Injective φ := by
    refine (IsLocalization.lift_injective_iff (M := Submonoid.powers (X 0 : S))
      (S := Localization.Away (X 0 : S)) (hg := hunit)).mpr fun x y => ?_
    constructor
    · intro h
      rw [← IsLocalization.lift_eq (S := Localization.Away (X 0 : S)) hunit x, h,
        IsLocalization.lift_eq (S := Localization.Away (X 0 : S)) hunit y]
    · intro h
      rw [hinj h]
  refine ⟨φ.comp (algebraMap (HomogeneousLocalization.Away binary_polynomial_spaces (X 0))
    (Localization.Away (X 0 : S))), fun a c h => HomogeneousLocalization.val_injective _ (hφ h), ?_⟩
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp only [pow_one]
  rw [mul_div_cancel₀ _ h0]

private theorem rational_function_eq_coordinate_ratio [IsIntegral base_scheme_1]
    [Nonempty (standard_chart 0)] :
    ∃ ι : base_scheme_1.functionField →+* integral_geometry_space,
      ι generic_rational_function =
        algebraMap (MvPolynomial (Fin 2) ℚ) integral_geometry_space (X 1) /
          algebraMap (MvPolynomial (Fin 2) ℚ) integral_geometry_space (X 0) := by
  obtain ⟨ψ, hψ, h_loc_792⟩ := degree_one_coordinate_identity
  have hU : IsAffineOpen (standard_chart 0) :=
    Proj.isAffineOpen_basicOpen binary_polynomial_spaces (X 0) (variable_mem_degree_one 0) one_pos
  let _ := functionField_isFractionRing_of_isAffineOpen base_scheme_1 (standard_chart 0) hU
  let e := (Proj.basicOpenIsoAway binary_polynomial_spaces (X 0) (variable_mem_degree_one 0)
    one_pos).commRingCatIsoToRingEquiv
  refine ⟨IsFractionRing.lift (A := Γ(base_scheme_1, standard_chart 0))
    (g := ψ.comp e.symm.toRingHom) (hψ.comp e.symm.injective), ?_⟩
  rw [← h_loc_792]
  change IsFractionRing.lift _ (algebraMap Γ(base_scheme_1, standard_chart 0)
    base_scheme_1.functionField (e (HomogeneousLocalization.Away.mk binary_polynomial_spaces
      (variable_mem_degree_one 0) 1 (X 1) (by simpa using variable_mem_degree_one 1)))) = _
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  exact congr_arg ψ (e.symm_apply_apply _)

theorem integral_geometry_bound : generic_kaehler_differential_ne_zero := by
  intro _ _
  let := function_field_rat_algebra
  obtain ⟨ι, hι⟩ := rational_function_eq_coordinate_ratio
  let : Algebra base_scheme_1.functionField integral_geometry_space := ι.toAlgebra
  have : IsScalarTower ℚ base_scheme_1.functionField integral_geometry_space :=
    IsScalarTower.of_algebraMap_eq fun q => DFunLike.congr_fun (RingHom.ext_rat _
      ((algebraMap base_scheme_1.functionField integral_geometry_space).comp
        (algebraMap ℚ base_scheme_1.functionField))) q
  intro hD
  apply coordinate_ratio_ne_zero
  rw [← hι]
  have := KaehlerDifferential.map_D ℚ ℚ base_scheme_1.functionField integral_geometry_space
    generic_rational_function
  rw [hD, map_zero] at this
  exact this.symm

end w_arith.V.SchemeSetting_1
