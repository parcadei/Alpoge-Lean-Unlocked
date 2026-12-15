module
public import P.IntermediateFieldHypothesis_M26425

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

section

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

private noncomputable def dehomogenize_chart (i j : Fin 2) : Away binary_polynomial_spaces (X i) :=
  Away.mk binary_polynomial_spaces (variable_mem_degree_one i) 1 (X j) (by simpa using variable_mem_degree_one j)

private noncomputable def chart_rat_hom (i : Fin 2) : ℚ →+* Away binary_polynomial_spaces (X i) :=
  (algebraMap (binary_polynomial_spaces 0) (Away binary_polynomial_spaces (X i))).comp (algebraMap ℚ (binary_polynomial_spaces 0))

private noncomputable def affine_chart_map (i : Fin 2) : Polynomial ℚ →+* Away binary_polynomial_spaces (X i) :=
  Polynomial.eval₂RingHom (chart_rat_hom i) (dehomogenize_chart i (i + 1))

private noncomputable def atlas_endomorphism (i : Fin 2) : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C fun k ↦ if k = i then 1 else Polynomial.X

private noncomputable def away_to_polynomial (i : Fin 2) :
    Localization.Away (X i : MvPolynomial (Fin 2) ℚ) →+* Polynomial ℚ :=
  IsLocalization.Away.lift (X i) (g := atlas_endomorphism i) (by simp [atlas_endomorphism])

private lemma polynomial_chart_left_inverse (i : Fin 2) (p : Polynomial ℚ) :
    away_to_polynomial i (algebraMap _ _ (affine_chart_map i p)) = p := by
  have key : (away_to_polynomial i).comp ((algebraMap (Away binary_polynomial_spaces (X i))
      (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))).comp (affine_chart_map i)) =
      RingHom.id _ := by
    refine Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_
    have h := IsLocalization.mk'_spec (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))
      (X (i + 1)) (⟨X i ^ 1, 1, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ))
    have h2 := congrArg (away_to_polynomial i) h
    simp only [map_mul, away_to_polynomial, IsLocalization.Away.lift_eq] at h2
    simp only [RingHom.coe_comp, Function.comp_apply, affine_chart_map, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, HomogeneousLocalization.algebraMap_apply, dehomogenize_chart, Away.val_mk,
      Localization.mk_eq_mk', RingHom.id_apply, away_to_polynomial]
    fin_cases i <;> simpa [atlas_endomorphism] using h2
  exact RingHom.congr_fun key p

private lemma polynomial_chart_injective (i : Fin 2) : Function.Injective (affine_chart_map i) :=
  Function.LeftInverse.injective (g := fun y ↦ away_to_polynomial i (algebraMap _ _ y))
    (polynomial_chart_left_inverse i)

private lemma degree_zero_eq_constant (r : binary_polynomial_spaces 0) :
    r = algebraMap ℚ (binary_polynomial_spaces 0) ((r : MvPolynomial (Fin 2) ℚ).coeff 0) := by
  apply Subtype.ext
  have h : (r : MvPolynomial (Fin 2) ℚ).totalDegree = 0 :=
    (totalDegree_zero_iff_isHomogeneous _).2 r.2
  rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
  exact totalDegree_eq_zero_iff_eq_C.1 h

private lemma adjoin_binary_variables_eq_top :
    Algebra.adjoin (binary_polynomial_spaces 0) (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℚ)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p ↦ ?_
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (C c : MvPolynomial (Fin 2) ℚ) ∈ binary_polynomial_spaces 0 := isHomogeneous_C _ c
    exact Subalgebra.algebraMap_mem _ (⟨C c, hc⟩ : binary_polynomial_spaces 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p n hp => exact mul_mem hp (Algebra.subset_adjoin ⟨n, rfl⟩)

private lemma binary_monomial_membership (i j : Fin 2) (hij : i ≠ j) (a : ℕ) (definable_formula_forall_of_reindex : Fin 2 → ℕ)
    (hai : ∑ k, definable_formula_forall_of_reindex k • 1 = a • 1) (hmem : (∏ k, X k ^ definable_formula_forall_of_reindex k : MvPolynomial (Fin 2) ℚ) ∈
      binary_polynomial_spaces (a • 1)) :
    Away.mk binary_polynomial_spaces (variable_mem_degree_one i) a (∏ k, X k ^ definable_formula_forall_of_reindex k) hmem =
      dehomogenize_chart i j ^ definable_formula_forall_of_reindex j := by
  apply val_injective
  simp only [Fin.sum_univ_two, smul_eq_mul, mul_one] at hai
  rw [val_pow, dehomogenize_chart, Away.val_mk, Away.val_mk, Localization.mk_pow,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Fin.prod_univ_two, OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, pow_one]
  subst hai
  fin_cases i <;> fin_cases j <;> simp_all <;> ring

private lemma polynomial_chart_surjective (i : Fin 2) : Function.Surjective (affine_chart_map i) := by
  intro x
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have htop := Away.adjoin_mk_prod_pow_eq_top (variable_mem_degree_one i) (Fin 2) X
    adjoin_binary_variables_eq_top (fun _ ↦ 1) variable_mem_degree_one
  have hx : x ∈ Algebra.adjoin (binary_polynomial_spaces 0) _ := htop ▸ Algebra.mem_top
  change x ∈ (affine_chart_map i).range
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, definable_formula_forall_of_reindex, hai, _, rfl⟩ := hy
    rw [binary_monomial_membership i (i + 1) hij a definable_formula_forall_of_reindex hai]
    exact ⟨Polynomial.X ^ definable_formula_forall_of_reindex (i + 1), by simp [affine_chart_map]⟩
  | algebraMap r =>
    rw [degree_zero_eq_constant r]
    exact ⟨Polynomial.C ((r : MvPolynomial (Fin 2) ℚ).coeff 0), by simp [affine_chart_map, chart_rat_hom]⟩
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz => exact mul_mem hy hz

private noncomputable def binary_chart_polynomial_equiv (i : Fin 2) : Polynomial ℚ ≃+* Away binary_polynomial_spaces (X i) :=
  RingEquiv.ofBijective (affine_chart_map i) ⟨polynomial_chart_injective i, polynomial_chart_surjective i⟩

private noncomputable def localization_to_function_field (i : Fin 2) :
    Away binary_polynomial_spaces (X i) →+* base_scheme_1.functionField :=
  haveI := scheme_polynomial_criterion_1 i
  (base_scheme_1.germToFunctionField (standard_chart i)).hom.comp
    (Proj.awayToSection binary_polynomial_spaces (X i)).hom

private lemma generic_function_eq_chart_ratio : generic_rational_function = localization_to_function_field 0 (dehomogenize_chart 0 1) := rfl

private lemma from_spec_mem_affine_open {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma nontrivial_away_binary_polynomial {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) :
    Nontrivial (Away binary_polynomial_spaces f) := by
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [val_zero, val_one] at h'
  exact zero_ne_one h'

private lemma nonempty_basic_open_product : Nonempty (Proj.basicOpen binary_polynomial_spaces (X 0 * X 1)) := by
  have hf := SetLike.mul_mem_graded (variable_mem_degree_one 0) (variable_mem_degree_one 1)
  have := nontrivial_away_binary_polynomial (mul_ne_zero (X_ne_zero (R := ℚ) (0 : Fin 2)) (X_ne_zero 1))
  have hU := Proj.isAffineOpen_basicOpen binary_polynomial_spaces _ hf (by norm_num)
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away binary_polynomial_spaces (X 0 * X 1))) := inferInstance
  exact ⟨⟨_, from_spec_mem_affine_open hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway binary_polynomial_spaces _ hf (by norm_num)).inv.hom q)⟩⟩

private lemma away_coordinate_overlap (i : Fin 2)
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ binary_polynomial_spaces 1) (hx : X 0 * X 1 = X i * g)
    (a : Away binary_polynomial_spaces (X i)) :
    haveI := nonempty_basic_open_product
    localization_to_function_field i a = base_scheme_1.germToFunctionField (Proj.basicOpen binary_polynomial_spaces (X 0 * X 1))
      (Proj.awayToSection binary_polynomial_spaces (X 0 * X 1) (awayMap binary_polynomial_spaces hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection binary_polynomial_spaces hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [localization_to_function_field, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma away_map_chart_coordinate :
    awayMap binary_polynomial_spaces (variable_mem_degree_one 1) (x := X 0 * X 1) rfl (dehomogenize_chart 0 1) *
      awayMap binary_polynomial_spaces (variable_mem_degree_one 0) (x := X 0 * X 1) (mul_comm _ _)
        (dehomogenize_chart 1 0) = 1 := by
  apply val_injective
  rw [val_mul, dehomogenize_chart, dehomogenize_chart, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma generic_rational_function_inv : generic_rational_function⁻¹ = localization_to_function_field 1 (dehomogenize_chart 1 0) := by
  have := nonempty_basic_open_product
  rw [generic_function_eq_chart_ratio]
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [away_coordinate_overlap 0 (variable_mem_degree_one 1) rfl,
    away_coordinate_overlap 1 (variable_mem_degree_one 0) (mul_comm _ _), ← map_mul, ← map_mul,
    away_map_chart_coordinate, map_one, map_one]

private lemma chart_eq_coordinate_ratio (b : Fin 2) :
    localization_to_function_field b (dehomogenize_chart b (b + 1)) = function_field_coordinates (b + 1) / function_field_coordinates b := by
  fin_cases b
  · change localization_to_function_field 0 (dehomogenize_chart 0 1) = function_field_coordinates 1 / function_field_coordinates 0
    simp [function_field_coordinates, generic_function_eq_chart_ratio]
  · change localization_to_function_field 1 (dehomogenize_chart 1 0) = function_field_coordinates 0 / function_field_coordinates 1
    simp [function_field_coordinates, ← generic_rational_function_inv]

theorem scheme_polynomial_criterion : intermediate_field_hypothesis_4 := by
  intro b
  have := scheme_polynomial_criterion_1 b
  let iso := Proj.basicOpenIsoAway binary_polynomial_spaces (X b) (variable_mem_degree_one b) one_pos
  refine ⟨iso.commRingCatIsoToRingEquiv.symm.trans (binary_chart_polynomial_equiv b).symm, fun x hx ↦ ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := base_scheme_1) hx, ← chart_eq_coordinate_ratio]
  simp only [RingEquiv.symm_trans_apply, RingEquiv.symm_symm, binary_chart_polynomial_equiv,
    RingEquiv.ofBijective_apply, affine_chart_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  rfl

end

end w_arith.V.SchemeSetting_1
