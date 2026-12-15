module
public import P.IntermediateFieldHypothesis_M26425

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero
attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable abbrev rational_bivariate_polynomial_1 : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)

private lemma cubic_mem_binary_space : rational_bivariate_polynomial_1 ∈ binary_polynomial_spaces (3 • 1) := by
  have h0 := variable_mem_degree_one 0
  have h1 := variable_mem_degree_one 1
  have := SetLike.mul_mem_graded (SetLike.mul_mem_graded h0 h1) (Submodule.sub_mem _ h1 h0)
  simpa using this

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

private lemma basic_open_nonempty {f : MvPolynomial (Fin 2) ℚ} {m : ℕ} (hf : f ∈ binary_polynomial_spaces m)
    (hm : 0 < m) (eq_zero_of_rat_mul_integral : f ≠ 0) : Nonempty (Proj.basicOpen binary_polynomial_spaces f) := by
  have := nontrivial_away_binary_polynomial eq_zero_of_rat_mul_integral
  have hU := Proj.isAffineOpen_basicOpen binary_polynomial_spaces f hf hm
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away binary_polynomial_spaces f)) := inferInstance
  exact ⟨⟨_, from_spec_mem_affine_open hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway binary_polynomial_spaces f hf hm).inv.hom q)⟩⟩

private noncomputable def localization_to_function_field (i : Fin 2) :
    Away binary_polynomial_spaces (MvPolynomial.X i) →+* base_scheme_1.functionField :=
  haveI : Nonempty (standard_chart i) := scheme_polynomial_criterion_1 i
  (base_scheme_1.germToFunctionField (standard_chart i)).hom.comp
    (Proj.awayToSection binary_polynomial_spaces (MvPolynomial.X i)).hom

private noncomputable def dehomogenize_chart (i j : Fin 2) : Away binary_polynomial_spaces (MvPolynomial.X i) :=
  Away.mk binary_polynomial_spaces (variable_mem_degree_one i) 1 (MvPolynomial.X j)
    (by simpa using variable_mem_degree_one j)

private noncomputable def localized_binary_coordinate (i : Fin 2) : Away binary_polynomial_spaces (MvPolynomial.X i) :=
  Away.mk binary_polynomial_spaces (variable_mem_degree_one i) 3 rational_bivariate_polynomial_1 cubic_mem_binary_space

private lemma generic_function_eq_chart_ratio : generic_rational_function = localization_to_function_field 0 (dehomogenize_chart 0 1) := rfl

private lemma dehomogenize_self (i : Fin 2) : dehomogenize_chart i i = 1 := by
  apply val_injective
  rw [dehomogenize_chart, Away.val_mk, val_one, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp⟩

private lemma dehomogenized_cubic_identity (i : Fin 2) :
    localized_binary_coordinate i + dehomogenize_chart i 0 * dehomogenize_chart i 1 * dehomogenize_chart i 0 =
      dehomogenize_chart i 0 * dehomogenize_chart i 1 * dehomogenize_chart i 1 := by
  apply val_injective
  simp only [val_add, val_mul, localized_binary_coordinate, dehomogenize_chart, Away.val_mk, Localization.mk_mul,
    Localization.add_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma nonempty_basic_open_product :
    Nonempty (Proj.basicOpen binary_polynomial_spaces (MvPolynomial.X 0 * MvPolynomial.X 1)) :=
  basic_open_nonempty (SetLike.mul_mem_graded (variable_mem_degree_one 0) (variable_mem_degree_one 1))
    (by norm_num) (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))

private lemma away_coordinate_overlap (i : Fin 2) {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ binary_polynomial_spaces 1)
    (hx : MvPolynomial.X 0 * MvPolynomial.X 1 = MvPolynomial.X i * g)
    (a : Away binary_polynomial_spaces (MvPolynomial.X i)) :
    haveI := nonempty_basic_open_product
    localization_to_function_field i a = base_scheme_1.germToFunctionField
      (Proj.basicOpen binary_polynomial_spaces (MvPolynomial.X 0 * MvPolynomial.X 1))
      (Proj.awayToSection binary_polynomial_spaces (MvPolynomial.X 0 * MvPolynomial.X 1)
        (awayMap binary_polynomial_spaces hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection binary_polynomial_spaces hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [localization_to_function_field, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma away_map_chart_coordinate :
    awayMap binary_polynomial_spaces (variable_mem_degree_one 1) (x := MvPolynomial.X 0 * MvPolynomial.X 1) rfl
        (dehomogenize_chart 0 1) *
      awayMap binary_polynomial_spaces (variable_mem_degree_one 0) (x := MvPolynomial.X 0 * MvPolynomial.X 1)
        (mul_comm _ _) (dehomogenize_chart 1 0) = 1 := by
  apply val_injective
  rw [val_mul, dehomogenize_chart, dehomogenize_chart, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma chart_ratios_mul_eq_one :
    localization_to_function_field 0 (dehomogenize_chart 0 1) * localization_to_function_field 1 (dehomogenize_chart 1 0) = 1 := by
  have := nonempty_basic_open_product
  rw [away_coordinate_overlap 0 (variable_mem_degree_one 1) rfl,
    away_coordinate_overlap 1 (variable_mem_degree_one 0) (mul_comm _ _), ← map_mul, ← map_mul,
    away_map_chart_coordinate, map_one, map_one]

private lemma generic_rational_function_inv : generic_rational_function⁻¹ = localization_to_function_field 1 (dehomogenize_chart 1 0) := by
  rw [generic_function_eq_chart_ratio]
  exact (eq_inv_of_mul_eq_one_right chart_ratios_mul_eq_one).symm

private lemma binary_determinant_eval (f : Fin 2 → base_scheme_1.functionField) :
    @MvPolynomial.aeval ℚ base_scheme_1.functionField (Fin 2) _ _ function_field_rat_algebra f
        (rational_integral_polynomial.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  let _ : Algebra ℚ base_scheme_1.functionField := function_field_rat_algebra
  simp [rational_integral_polynomial]

private lemma generic_coordinate_zero :
    @Eq base_scheme_1.functionField (rational_binary_coordinate 0) (generic_rational_function * (generic_rational_function - 1)) := by
  refine (binary_determinant_eval
    (fun i ↦ function_field_coordinates i / function_field_coordinates 0)).trans ?_
  simp [function_field_coordinates]

private lemma generic_inverse_product :
    @Eq base_scheme_1.functionField (rational_binary_coordinate 1) (generic_rational_function⁻¹ * (1 - generic_rational_function⁻¹)) := by
  have ht : (generic_rational_function : base_scheme_1.functionField) ≠ 0 := scheme_integrality
  refine (binary_determinant_eval
    (fun i ↦ function_field_coordinates i / function_field_coordinates 1)).trans ?_
  simp [function_field_coordinates, div_self ht]

private lemma localization_coordinate_zero :
    localization_to_function_field 0 (localized_binary_coordinate 0) = rational_binary_coordinate 0 := by
  refine Eq.trans ?_ generic_coordinate_zero.symm
  have h := congrArg (localization_to_function_field 0) (dehomogenized_cubic_identity 0)
  simp only [map_add, map_mul, dehomogenize_self, map_one, ← generic_function_eq_chart_ratio] at h
  rw [eq_sub_of_add_eq h]
  ring

private lemma localization_coordinate_one :
    localization_to_function_field 1 (localized_binary_coordinate 1) = rational_binary_coordinate 1 := by
  refine Eq.trans ?_ generic_inverse_product.symm
  have h := congrArg (localization_to_function_field 1) (dehomogenized_cubic_identity 1)
  simp only [map_add, map_mul, dehomogenize_self, map_one, ← generic_rational_function_inv] at h
  rw [eq_sub_of_add_eq h]
  ring

private lemma localization_coordinate (b : Fin 2) :
    localization_to_function_field b (localized_binary_coordinate b) = rational_binary_coordinate b := by
  fin_cases b
  exacts [localization_coordinate_zero, localization_coordinate_one]

private lemma algebra_map_away_eq_germ (i : Fin 2) (x : base_scheme_1)
    (hx : x ∈ standard_chart i) (a : Away binary_polynomial_spaces (MvPolynomial.X i)) :
    algebraMap (base_scheme_1.presheaf.stalk x) base_scheme_1.functionField
      (base_scheme_1.presheaf.germ (standard_chart i) x hx
        (Proj.awayToSection binary_polynomial_spaces (MvPolynomial.X i) a)) = localization_to_function_field i a := by
  have : Nonempty (standard_chart i) := scheme_polynomial_criterion_1 i
  exact Scheme.algebraMap_germ_eq_germToFunctionField (X := base_scheme_1) hx _

private def base_projective_point (x : base_scheme_1) : ProjectiveSpectrum binary_polynomial_spaces := x

private instance projective_ideal_is_prime (x : ProjectiveSpectrum binary_polynomial_spaces) :
    x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

private lemma germ_away_mk (i : Fin 2) (x : base_scheme_1) (hx : x ∈ standard_chart i) {n : ℕ}
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ binary_polynomial_spaces (n • 1)) :
    IsUnit (base_scheme_1.presheaf.germ (standard_chart i) x hx
      (Proj.awayToSection binary_polynomial_spaces (MvPolynomial.X i)
        (Away.mk binary_polynomial_spaces (variable_mem_degree_one i) n g hg))) ↔
      g ∉ (base_projective_point x).asHomogeneousIdeal := by
  have hxi : MvPolynomial.X i ∈ (base_projective_point x).asHomogeneousIdeal.toIdeal.primeCompl := hx
  have hs : Proj.stalkIso' binary_polynomial_spaces (base_projective_point x)
      (base_scheme_1.presheaf.germ (standard_chart i) x hx
        (Proj.awayToSection binary_polynomial_spaces (MvPolynomial.X i)
          (Away.mk binary_polynomial_spaces (variable_mem_degree_one i) n g hg))) =
      mapId binary_polynomial_spaces (Submonoid.powers_le.mpr hxi)
        (Away.mk binary_polynomial_spaces (variable_mem_degree_one i) n g hg) :=
    Proj.stalkIso'_germ binary_polynomial_spaces _ (base_projective_point x) hx _
  have h2 : (mapId binary_polynomial_spaces (Submonoid.powers_le.mpr hxi)
        (Away.mk binary_polynomial_spaces (variable_mem_degree_one i) n g hg)).val =
      IsLocalization.mk' (Localization.AtPrime (base_projective_point x).asHomogeneousIdeal.toIdeal) g
        (⟨MvPolynomial.X i ^ n, Submonoid.pow_mem _ hxi n⟩ :
          (base_projective_point x).asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [← Localization.mk_eq_mk']
    rfl
  have wed_100 : IsUnit (mapId binary_polynomial_spaces (Submonoid.powers_le.mpr hxi)
        (Away.mk binary_polynomial_spaces (variable_mem_degree_one i) n g hg)) ↔
      g ∉ (base_projective_point x).asHomogeneousIdeal := by
    rw [← isUnit_iff_isUnit_val, h2, IsLocalization.AtPrime.isUnit_mk'_iff]
    exact Iff.rfl
  refine (MulEquiv.isUnit_map (Proj.stalkIso' binary_polynomial_spaces (base_projective_point x))).symm.trans ?_
  convert wed_100 using 2

private lemma mem_projective_locus_iff (x : base_scheme_1) :
    x ∈ (exists_cartier_divisor_data : Set base_scheme_1) ↔ rational_bivariate_polynomial_1 ∈ (base_projective_point x).asHomogeneousIdeal :=
  (ProjectiveSpectrum.mem_zeroLocus binary_polynomial_spaces (base_projective_point x) {rational_bivariate_polynomial_1}).trans
    Set.singleton_subset_iff

private lemma germ_to_function_field (b : Fin 2) (h : Γ(base_scheme_1, standard_chart b))
    (h_loc_1568 : (Ideal.span {h}).IsRadical)
    (com_102 : ∀ (x : base_scheme_1) (hx : x ∈ standard_chart b),
      algebraMap _ base_scheme_1.functionField
          (base_scheme_1.presheaf.germ (standard_chart b) x hx h) =
        rational_binary_coordinate b) :
    (affine_chart b).2.fromSpec ⁻¹' (exists_cartier_divisor_data : Set base_scheme_1) =
        PrimeSpectrum.zeroLocus {h} ∧
      (Ideal.span {h}).IsRadical ∧
      ∀ (x : base_scheme_1) (hx : x ∈ standard_chart b),
        algebraMap _ base_scheme_1.functionField
            (base_scheme_1.presheaf.germ (standard_chart b) x hx h) =
          rational_binary_coordinate b := by
  refine ⟨?_, h_loc_1568, com_102⟩
  ext q
  have hU : IsAffineOpen (standard_chart b) := (affine_chart b).2
  have hx : hU.fromSpec q ∈ standard_chart b := from_spec_mem_affine_open hU q
  have h_loc_18476 : base_scheme_1.presheaf.germ (standard_chart b) _ hx h =
      base_scheme_1.presheaf.germ (standard_chart b) _ hx
        (Proj.awayToSection binary_polynomial_spaces (MvPolynomial.X b) (localized_binary_coordinate b)) := by
    apply IsFractionRing.injective (base_scheme_1.presheaf.stalk _) base_scheme_1.functionField
    rw [com_102, algebra_map_away_eq_germ]
    exact (localization_coordinate b).symm
  have hb : hU.fromSpec q ∈ base_scheme_1.basicOpen h ↔ h ∉ q.asIdeal := by
    have e := congrArg (fun V : (Spec Γ(base_scheme_1, standard_chart b)).Opens ↦ q ∈ V)
      (hU.fromSpec_preimage_basicOpen h)
    exact (iff_of_eq e).trans (PrimeSpectrum.mem_basicOpen _ _)
  have hA := (germ_away_mk b _ hx cubic_mem_binary_space).not_left.symm
  have hG := (iff_of_eq (congrArg (fun z ↦ ¬ IsUnit z) h_loc_18476)).symm
  have hT : hU.fromSpec q ∈ (exists_cartier_divisor_data : Set base_scheme_1) ↔ h ∈ q.asIdeal :=
    (mem_projective_locus_iff _).trans (hA.trans (hG.trans
      ((Scheme.mem_basicOpen _ _ _ hx).not.symm.trans (hb.not.trans not_not))))
  exact hT.trans ((PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff).symm

private lemma span_mul_sub_one_radical :
    (Ideal.span {(Polynomial.X * (Polynomial.X - 1) : Polynomial ℚ)}).IsRadical := by
  refine isRadical_iff_span_singleton.mp (Polynomial.Separable.squarefree ?_).isRadical
  refine Polynomial.separable_X.mul (by simpa using Polynomial.separable_X_sub_C (x := (1 : ℚ)))
    ?_
  simpa using Polynomial.isCoprime_X_sub_C_of_isUnit_sub (R := ℚ) (a := 0) (b := 1)
    (isUnit_iff_ne_zero.mpr (by norm_num))

private lemma radical_span_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {p : S}
    (hp : (Ideal.span {p}).IsRadical) : (Ideal.span {e.symm p}).IsRadical := by
  have h1 := Ideal.IsRadical.comap (f := e) hp
  rwa [← Ideal.map_symm, Ideal.map_span, Set.image_singleton] at h1

theorem integer_ring_extension_criterion : tower_intermediate_field_condition := by
  intro exists_mvpolynomial_of_bivariate
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := exists_mvpolynomial_of_bivariate 0
    refine ⟨e.symm (Polynomial.X * (Polynomial.X - 1)), germ_to_function_field 0 _
      (radical_span_equiv e span_mul_sub_one_radical) fun x hx ↦ ?_⟩
    refine Eq.trans ?_ generic_coordinate_zero.symm
    have hX := he x hx
    simp only [map_mul, map_sub, map_one, hX]
    simp [function_field_coordinates]
  · obtain ⟨e, he⟩ := exists_mvpolynomial_of_bivariate 1
    refine ⟨e.symm (Polynomial.X * (1 - Polynomial.X)), germ_to_function_field 1 _
      (radical_span_equiv e ?_) fun x hx ↦ ?_⟩
    · rw [show (Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ) =
          -(Polynomial.X * (Polynomial.X - 1)) by ring, Ideal.span_singleton_neg]
      exact span_mul_sub_one_radical
    refine Eq.trans ?_ generic_inverse_product.symm
    have hX := he x hx
    simp only [map_mul, map_sub, map_one, hX]
    simp [function_field_coordinates]

end w_arith.V.SchemeSetting_1
