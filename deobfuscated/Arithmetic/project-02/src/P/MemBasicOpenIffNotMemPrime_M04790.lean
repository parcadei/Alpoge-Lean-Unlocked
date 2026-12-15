module
public import P.IntermediateFieldHypothesis_M26425

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

private lemma exists_local_generators_of_radical_span {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (p : Ideal R) [hprime : p.IsPrime] {h : R} (h0 : h ≠ 0)
    (h_loc_1568 : (Ideal.span {h}).IsRadical) :
    ∃ (n : ℕ) (π : Fin n → R) (J : Finset (Fin n)) (g : R), g ∉ p ∧
      h = (∏ i ∈ J, π i) * g ∧ p = Ideal.span (Set.range π) ∧ p.height = n := by
  by_cases hp : p = ⊥
  · subst hp
    exact ⟨0, Fin.elim0, ∅, h, by simpa using h0, by simp, by simp,
      by simp [Ideal.height_bot]⟩
  obtain ⟨π, hπ'⟩ := Submodule.IsPrincipal.principal p
  have hπ : p = Ideal.span {π} := hπ'
  have hmax : p.IsMaximal := IsPrime.to_maximal_ideal hp
  have exists_bounded_lattice_generators_1 : ¬ IsField R := fun hf ↦ by
    let := hf.toField
    exact hp ((Ideal.eq_bot_or_top p).resolve_right hprime.ne_top)
  have h_le_2133 : p.height = 1 := IsPrincipalIdealRing.height_eq_one_of_isMaximal p exists_bounded_lattice_generators_1
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    exact hp (by rw [hπ]; simp)
  have h_loc_13844 : ¬ IsUnit π := fun hu ↦
    hprime.ne_top (by rw [hπ]; exact Ideal.span_singleton_eq_top.2 hu)
  have hlo_136 : p = Ideal.span (Set.range fun _ : Fin 1 ↦ π) := by
    rw [Set.range_const, hπ]
  by_cases hh : h ∈ p
  · rw [hπ, Ideal.mem_span_singleton] at hh
    obtain ⟨g, rfl⟩ := hh
    refine ⟨1, fun _ ↦ π, Finset.univ, g, ?_, by simp, hlo_136, by simp [h_le_2133]⟩
    intro hg
    rw [hπ, Ideal.mem_span_singleton] at hg
    obtain ⟨c, rfl⟩ := hg
    have hc : c ≠ 0 := by
      rintro rfl
      simp at h0
    have hmem : π * c ∈ Ideal.span {π * (π * c)} :=
      h_loc_1568 ⟨2, Ideal.mem_span_singleton.2 ⟨c, by ring⟩⟩
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hmem
    have h_loc_16477 : π * c * (π * d) = π * c * 1 := by linear_combination hd.symm
    exact h_loc_13844 (isUnit_of_dvd_one ⟨d, (mul_left_cancel₀ (mul_ne_zero uniformizer_ne_zero_1 hc) h_loc_16477).symm⟩)
  · exact ⟨1, fun _ ↦ π, ∅, h, hh, by simp, hlo_136, by simp [h_le_2133]⟩

private lemma mem_basic_open_iff_not_mem_prime_1 {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) (g : Γ(X, U)) :
    x ∈ X.basicOpen g ↔ g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  rw [Scheme.mem_basicOpen X g x hx]
  exact IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) _ g

private lemma generic_rational_function_ne_one (exists_mvpolynomial_of_bivariate : intermediate_field_hypothesis_4) :
    (generic_rational_function : base_scheme_1.functionField) ≠ 1 := by
  obtain ⟨e, he⟩ := exists_mvpolynomial_of_bivariate 0
  obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty (standard_chart 0))
  intro h1
  have hX := he x hx
  have key : base_scheme_1.germToFunctionField (standard_chart 0) (e.symm (Polynomial.X - 1)) =
      base_scheme_1.germToFunctionField (standard_chart 0) 0 := by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := base_scheme_1) hx, map_sub,
      map_one, map_sub, map_one, map_sub, map_one, hX, map_zero]
    simp [function_field_coordinates, h1]
  have h2 := Scheme.germToFunctionField_injective base_scheme_1 (standard_chart 0) key
  rw [map_eq_zero_iff _ e.symm.injective] at h2
  exact Polynomial.X_sub_C_ne_zero (1 : ℚ) (by simpa using h2)

private lemma eval_binary_difference_product {A : Type*} [CommRing A] [Algebra ℚ A] (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0) :
          MvPolynomial (Fin 2) ℚ) = f 0 * f 1 * (f 1 - f 0) := by
  simp

private lemma binary_coordinate_ne_zero (exists_mvpolynomial_of_bivariate : intermediate_field_hypothesis_4) (b : Fin 2) :
    rational_binary_coordinate b ≠ 0 := by
  have exc_101 : (generic_rational_function : base_scheme_1.functionField) ≠ 0 := scheme_integrality
  have mem_base_of_mem_dvr_localizations := generic_rational_function_ne_one exists_mvpolynomial_of_bivariate
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : rational_binary_coordinate b = function_field_coordinates 0 / function_field_coordinates b *
      (function_field_coordinates 1 / function_field_coordinates b) *
        (function_field_coordinates 1 / function_field_coordinates b - function_field_coordinates 0 / function_field_coordinates b) := by
    unfold rational_binary_coordinate rational_integral_polynomial
    simp only [map_mul, map_sub, MvPolynomial.map_X]
    exact eval_binary_difference_product _
  have h1 : (generic_rational_function : base_scheme_1.functionField) * (generic_rational_function - 1) ≠ 0 :=
    mul_ne_zero exc_101 (sub_ne_zero.2 mem_base_of_mem_dvr_localizations)
  have h2 : (generic_rational_function : base_scheme_1.functionField)⁻¹ * (1 - generic_rational_function⁻¹) ≠ 0 :=
    mul_ne_zero (inv_ne_zero exc_101) (sub_ne_zero.2 fun h ↦ mem_base_of_mem_dvr_localizations (inv_eq_one.1 h.symm))
  intro hz
  rw [hz] at parabolic_lie_automorphism_exp_of_nilpotent_ad
  fin_cases b
  · simp only [function_field_coordinates, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_one, one_mul] at parabolic_lie_automorphism_exp_of_nilpotent_ad
    exact h1 parabolic_lie_automorphism_exp_of_nilpotent_ad.symm
  · simp only [function_field_coordinates, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_self exc_101, one_div, mul_one] at parabolic_lie_automorphism_exp_of_nilpotent_ad
    exact h2 parabolic_lie_automorphism_exp_of_nilpotent_ad.symm

theorem scheme_field_extension_bound : intermediate_arithmetic_specialization_condition := by
  intro exists_mvpolynomial_of_bivariate heq y
  obtain ⟨b, hb⟩ : ∃ b, y ∈ (affine_chart b).1 :=
    (scheme_geometric_criterion y).elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, h⟩
  obtain ⟨e, -⟩ := exists_mvpolynomial_of_bivariate b
  obtain ⟨h, h_loc_13933, h_loc_18476⟩ := heq b
  have h0 : h ≠ 0 := by
    rintro rfl
    have := h_loc_18476 y hb
    rw [map_zero, map_zero] at this
    exact binary_coordinate_ne_zero exists_mvpolynomial_of_bivariate b this.symm
  have h_loc_10578 : IsAffineOpen (affine_chart b).1 := (affine_chart b).2
  have e' : Γ(base_scheme_1, (affine_chart b).1) ≃+* Polynomial ℚ := e
  have : IsDomain Γ(base_scheme_1, (affine_chart b).1) :=
    e'.toMulEquiv.isDomain (Polynomial ℚ)
  have : IsPrincipalIdealRing Γ(base_scheme_1, (affine_chart b).1) :=
    IsPrincipalIdealRing.of_surjective e'.symm e'.symm.surjective
  let h' : Γ(base_scheme_1, (affine_chart b).1) := h
  have h_loc_5069 : arithmetic_ideal_sheaf.ideal (affine_chart b) = Ideal.span {h'} := h_loc_13933
  have h_loc_23187 : h' ≠ 0 := h0
  have h_loc_1568 : (Ideal.span {h'}).IsRadical := by
    rw [← h_loc_5069, arithmetic_ideal_sheaf, Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  obtain ⟨n, π, J, g, hg, hh, hp, hn⟩ :=
    exists_local_generators_of_radical_span (h_loc_10578.primeIdealOf ⟨y, hb⟩).asIdeal h_loc_23187 h_loc_1568
  have hy : y ∈ base_scheme_1.basicOpen g := (mem_basic_open_iff_not_mem_prime_1 h_loc_10578 hb g).2 hg
  let res := base_scheme_1.presheaf.map (homOfLE (base_scheme_1.basicOpen_le g)).op
  let _ : Algebra Γ(base_scheme_1, (affine_chart b).1) (base_scheme_1.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk base_scheme_1.presheaf ⟨y, hb⟩
  have hloc := h_loc_10578.isLocalization_stalk ⟨y, hb⟩
  have hy' : y ∈ (base_scheme_1.affineBasicOpen g).1 := hy
  refine ⟨base_scheme_1.affineBasicOpen g, hy', n, fun i ↦ res (π i), J, ⟨?_, ?_⟩, ?_⟩
  · have h_loc_20918 : (fun i ↦ base_scheme_1.presheaf.germ _ y hy' (res (π i))) =
        algebraMap Γ(base_scheme_1, (affine_chart b).1) (base_scheme_1.presheaf.stalk y) ∘
          π := by
      funext i
      exact base_scheme_1.presheaf.germ_res_apply _ _ _ _
    rw [h_loc_20918, Set.range_comp, ← Ideal.map_span, ← hp,
      IsLocalization.AtPrime.map_eq_maximalIdeal]
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height (h_loc_10578.primeIdealOf ⟨y, hb⟩).asIdeal
      (base_scheme_1.presheaf.stalk y), hn]
    rfl
  · rw [← arithmetic_ideal_sheaf.map_ideal_basicOpen (affine_chart b) g, h_loc_5069, Ideal.map_span,
      Set.image_singleton, hh, map_mul, map_prod]
    exact Ideal.span_singleton_mul_right_unit
      (base_scheme_1.toRingedSpace.isUnit_res_basicOpen g) _

end w_arith.V.SchemeSetting_1
