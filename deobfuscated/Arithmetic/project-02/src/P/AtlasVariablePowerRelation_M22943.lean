module
public import P.VariableMemDegreeOne_M99097

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev chart_index_type (i : Fin 2) : Type :=
  Away binary_polynomial_spaces (X i : MvPolynomial (Fin 2) ℚ)

private abbrev chart_coordinate_type (i : Fin 2) : Type :=
  Localization (Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ))

private noncomputable abbrev parameter_chart_morphism (i : Fin 2) : ℚ →+* chart_index_type i :=
  (algebraMap (binary_polynomial_spaces 0) (chart_index_type i)).comp (algebraMap ℚ (binary_polynomial_spaces 0))

private noncomputable def dehomogenize_chart (i j : Fin 2) : chart_index_type i :=
  Away.mk binary_polynomial_spaces (variable_mem_degree_one i) 1 (X j) (by simpa using variable_mem_degree_one j)

private noncomputable def witt_auxiliary_polynomial_1 (i j : Fin 2) : MvPolynomial (Fin 1) ℚ →+* chart_index_type i :=
  eval₂Hom (parameter_chart_morphism i) fun _ ↦ dehomogenize_chart i j

private noncomputable def quotient_evaluation_at_solution (i : Fin 2) :
    MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 1) ℚ :=
  eval₂Hom C fun k ↦ if k = i then 1 else X 0

private noncomputable def chart_specialization (i : Fin 2) :
    chart_coordinate_type i →+* MvPolynomial (Fin 1) ℚ :=
  IsLocalization.Away.lift (X i) (g := quotient_evaluation_at_solution i) (by simp [quotient_evaluation_at_solution])

private lemma chart_map_algebra_map (i : Fin 2) (a : MvPolynomial (Fin 2) ℚ) :
    chart_specialization i (algebraMap _ (chart_coordinate_type i) a) = quotient_evaluation_at_solution i a :=
  IsLocalization.Away.lift_eq _ _ _

private lemma chart_map_rat_val (i : Fin 2) (c : ℚ) :
    (parameter_chart_morphism i c).val = algebraMap (MvPolynomial (Fin 2) ℚ) (chart_coordinate_type i) (C c) := by
  rfl

private lemma chart_variable_relation (i j : Fin 2) :
    (dehomogenize_chart i j).val * algebraMap (MvPolynomial (Fin 2) ℚ) (chart_coordinate_type i) (X i) =
      algebraMap (MvPolynomial (Fin 2) ℚ) (chart_coordinate_type i) (X j) := by
  rw [dehomogenize_chart, Away.val_mk, Localization.mk_eq_mk']
  convert IsLocalization.mk'_spec (chart_coordinate_type i) (X j : MvPolynomial (Fin 2) ℚ) _
    using 3
  simp

private lemma atlas_variable_power_relation {i j : Fin 2} (hij : j ≠ i) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    monomial m c = C c * X i ^ m i * X j ^ m j := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp; ring)

private lemma degree_eq_degree_erase_add {i j : Fin 2} (hij : j ≠ i) {n : ℕ} {m : Fin 2 →₀ ℕ}
    (h : m 0 + m 1 = n) : m i + m j = n := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at h ⊢; omega)

private lemma chart_comp_auxiliary_eq_id {i j : Fin 2} (hij : j ≠ i) :
    ((chart_specialization i).comp (algebraMap (chart_index_type i) (chart_coordinate_type i))).comp (witt_auxiliary_polynomial_1 i j) =
      RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact RingHom.congr_fun (Subsingleton.elim (α := ℚ →+* MvPolynomial (Fin 1) ℚ)
      ((((chart_specialization i).comp (algebraMap _ _)).comp (witt_auxiliary_polynomial_1 i j)).comp C)
      ((RingHom.id _).comp C)) c
  · intro k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have h := congr(chart_specialization i $(chart_variable_relation i j))
    rw [map_mul, chart_map_algebra_map, chart_map_algebra_map] at h
    simpa [witt_auxiliary_polynomial_1, quotient_evaluation_at_solution, hij] using h

private lemma auxiliary_polynomial_surjective {i j : Fin 2} (hij : j ≠ i) :
    Function.Surjective (witt_auxiliary_polynomial_1 i j) := by
  intro x
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective binary_polynomial_spaces (variable_mem_degree_one i) x
  refine ⟨∑ m ∈ a.support, C (a.coeff m) * X 0 ^ m j, val_injective _ ?_⟩
  have hunit : IsUnit (algebraMap (MvPolynomial (Fin 2) ℚ) (chart_coordinate_type i) (X i ^ n)) :=
    IsLocalization.map_units (chart_coordinate_type i) (⟨X i ^ n, n, rfl⟩ : Submonoid.powers _)
  rw [← hunit.mul_left_inj]
  have uniform_intermediate_valuation_condition_1 : (Away.mk binary_polynomial_spaces (variable_mem_degree_one i) n a ha).val *
      algebraMap (MvPolynomial (Fin 2) ℚ) (chart_coordinate_type i) (X i ^ n) =
        algebraMap _ _ a := by
    rw [Away.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  rw [uniform_intermediate_valuation_condition_1, ← HomogeneousLocalization.algebraMap_apply]
  conv_rhs => rw [← a.support_sum_monomial_coeff]
  rw [map_sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have exists_weighted_homogeneous_monic_relation : m i + m j = n := by
    refine degree_eq_degree_erase_add hij ?_
    have := ha (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [atlas_variable_power_relation hij, ← exists_weighted_homogeneous_monic_relation, pow_add]
  simp only [map_mul, map_pow, witt_auxiliary_polynomial_1, eval₂Hom_C, eval₂Hom_X',
    HomogeneousLocalization.algebraMap_apply, chart_map_rat_val]
  rw [← chart_variable_relation i j]
  ring

private lemma chart_standard_smooth (i : Fin 2) :
    (parameter_chart_morphism i).IsStandardSmoothOfRelativeDimension 1 := by
  let := (parameter_chart_morphism i).toAlgebra
  have hij : i.rev ≠ i := by fin_cases i <;> decide
  have hinj : Function.Injective (witt_auxiliary_polynomial_1 i i.rev) := by
    intro a b h
    have ha := RingHom.congr_fun (chart_comp_auxiliary_eq_id hij) a
    have hb := RingHom.congr_fun (chart_comp_auxiliary_eq_id hij) b
    simp only [RingHom.comp_apply, RingHom.id_apply] at ha hb
    rw [← ha, ← hb, h]
  let e : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] chart_index_type i :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (witt_auxiliary_polynomial_1 i i.rev)
      ⟨hinj, auxiliary_polynomial_surjective hij⟩) fun c ↦ by
        change witt_auxiliary_polynomial_1 i i.rev (C c) = parameter_chart_morphism i c
        rw [witt_auxiliary_polynomial_1, eval₂Hom_C]
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) e

private lemma iSup_standard_chart_eq_top : ⨆ i, standard_chart i = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  intro x hx
  have h0 : x.coeff 0 = 0 := by
    have h : homogeneousComponent 0 x = 0 := by
      have h' := (HomogeneousIdeal.mem_irrelevant_iff binary_polynomial_spaces x).mp hx
      rw [GradedRing.proj_apply] at h'
      rw [← decomposition.decompose'_apply]
      exact h'
    rwa [homogeneousComponent_zero, C_eq_zero] at h
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp hm) h0
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hm0
  exact ⟨k, Set.mem_univ _, hk⟩

theorem scheme_chart_principle : structure_morphism_smooth_relative_dim_one := by
  unfold structure_morphism_smooth_relative_dim_one rational_structure_map
  have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{0} 1) := hloc.1
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension.{0} 1) _
    iSup_standard_chart_eq_top]
  intro i
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension.{0} 1)
    (Proj.basicOpenIsoSpec binary_polynomial_spaces (X i) (variable_mem_degree_one i) one_pos).inv,
    ← Category.assoc, ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι, Proj.awayι_toSpecZero,
    ← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{0} 1)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (chart_standard_smooth i)

end w_arith.V.SchemeSetting_1
