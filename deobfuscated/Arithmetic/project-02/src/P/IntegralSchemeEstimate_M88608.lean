module
public import P.VariableMemDegreeOne_M99097

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma from_spec_mem_affine_open {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma local_relation_iff_clear_denominator {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (p : PrimeSpectrum Γ(X, U)) (y : X.functionField) :
    formal_series_relation (hU.fromSpec p) y ↔
      ∃ s ∉ p.asIdeal, X.germToFunctionField U s * y ∈ Set.range (X.germToFunctionField U) := by
  have hx : hU.fromSpec p ∈ U := from_spec_mem_affine_open hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  have hcomp : ∀ f : Γ(X, U), algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) f) = X.germToFunctionField U f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
    refine ⟨s, s.2, a, ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s)
    rw [map_mul, hcomp, hcomp] at h
    rw [mul_comm, h]
  · rintro ⟨s, hs, a, ha⟩
    let s' : p.asIdeal.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' (X.presheaf.stalk (hU.fromSpec p)) a s', ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s')
    rw [map_mul, hcomp, hcomp] at h
    have hs0 : X.germToFunctionField U s ≠ 0 := by
      intro h0
      apply hs
      rw [(Scheme.germToFunctionField_injective X U).eq_iff' (map_zero _)] at h0
      rw [h0]
      exact p.asIdeal.zero_mem
    apply mul_right_cancel₀ hs0
    rw [h, ha, mul_comm]

private lemma mem_germ_range_iff {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (y : X.functionField) :
    y ∈ Set.range (X.germToFunctionField U) ↔ ∀ x ∈ U, formal_series_relation x y := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    exact ⟨X.presheaf.germ U x hx f, Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f⟩
  · intro hy
    let I : Ideal Γ(X, U) :=
      { carrier := {a | X.germToFunctionField U a * y ∈ Set.range (X.germToFunctionField U)}
        add_mem' := by
          rintro a c ⟨a', ha⟩ ⟨c', hc⟩
          exact ⟨a' + c', by simp only [map_add, ha, hc, add_mul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨a', ha⟩
          exact ⟨c * a', by simp only [smul_eq_mul, map_mul, ha, mul_assoc]⟩ }
    have hI : I = ⊤ := by
      by_contra eva_108
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I eva_108
      obtain ⟨s, hs, hsy⟩ := (local_relation_iff_clear_denominator hU ⟨m, hm.isPrime⟩ y).1
        (hy _ (from_spec_mem_affine_open hU _))
      exact hs (hIm hsy)
    obtain ⟨c, hc⟩ : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨c, by simpa using hc⟩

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

private lemma standard_chart_nonempty_1 (i : Fin 2) : Nonempty (standard_chart i) :=
  basic_open_nonempty (variable_mem_degree_one i) one_pos (X_ne_zero i)

private noncomputable def localization_to_function_field [IsIntegral base_scheme_1] (i : Fin 2) :
    Away binary_polynomial_spaces (X i) →+* base_scheme_1.functionField :=
  haveI := standard_chart_nonempty_1 i
  (base_scheme_1.germToFunctionField (standard_chart i)).hom.comp
    (Proj.awayToSection binary_polynomial_spaces (X i)).hom

private noncomputable def dehomogenize_chart (i j : Fin 2) : Away binary_polynomial_spaces (X i) :=
  Away.mk binary_polynomial_spaces (variable_mem_degree_one i) 1 (X j) (by simpa using variable_mem_degree_one j)

private lemma integral_chart_function_field [IsIntegral base_scheme_1] (i : Fin 2) :
    haveI := standard_chart_nonempty_1 i
    Set.range (base_scheme_1.germToFunctionField (standard_chart i)) = Set.range (localization_to_function_field i) := by
  have := standard_chart_nonempty_1 i
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨(Proj.basicOpenIsoAway binary_polynomial_spaces (X i) (variable_mem_degree_one i) one_pos).inv s, ?_⟩
    simp only [localization_to_function_field, RingHom.coe_comp, Function.comp_apply]
    congr 1
    exact (Proj.basicOpenIsoAway binary_polynomial_spaces (X i) (variable_mem_degree_one i) one_pos).inv_hom_id_apply s
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩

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

private lemma localization_mem_adjoin_chart_coordinate [IsIntegral base_scheme_1] (i j : Fin 2) (hij : i ≠ j)
    (x : Away binary_polynomial_spaces (X i)) :
    localization_to_function_field i x ∈ @Algebra.adjoin ℚ _ _ _ function_field_rat_algebra {localization_to_function_field i (dehomogenize_chart i j)} := by
  let := function_field_rat_algebra
  have htop := Away.adjoin_mk_prod_pow_eq_top (variable_mem_degree_one i) (Fin 2) X
    adjoin_binary_variables_eq_top (fun _ ↦ 1) variable_mem_degree_one
  have hx : x ∈ Algebra.adjoin (binary_polynomial_spaces 0) _ := htop ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, definable_formula_forall_of_reindex, hai, _, rfl⟩ := hy
    rw [binary_monomial_membership i j hij a definable_formula_forall_of_reindex hai, map_pow]
    exact pow_mem (Algebra.self_mem_adjoin_singleton ℚ _) _
  | algebraMap r =>
    rw [degree_zero_eq_constant r]
    have h := eq_ratCast ((localization_to_function_field i).comp ((algebraMap (binary_polynomial_spaces 0)
      (Away binary_polynomial_spaces (X i))).comp (algebraMap ℚ (binary_polynomial_spaces 0))))
      ((r : MvPolynomial (Fin 2) ℚ).coeff 0)
    simp only [RingHom.coe_comp, Function.comp_apply] at h
    rw [h, ← eq_ratCast (algebraMap ℚ base_scheme_1.functionField)]
    exact Subalgebra.algebraMap_mem _ _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

private lemma chart_function_field_generated [IsIntegral base_scheme_1] (i j : Fin 2) (hij : i ≠ j)
    (y : base_scheme_1.functionField) :
    (∀ x ∈ standard_chart i, formal_series_relation x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ function_field_rat_algebra {localization_to_function_field i (dehomogenize_chart i j)} := by
  let := function_field_rat_algebra
  have := standard_chart_nonempty_1 i
  rw [← mem_germ_range_iff
    (Proj.isAffineOpen_basicOpen binary_polynomial_spaces (X i) (variable_mem_degree_one i) one_pos),
    integral_chart_function_field]
  constructor
  · rintro ⟨x, rfl⟩
    exact localization_mem_adjoin_chart_coordinate i j hij x
  · intro hy
    let T : Subalgebra ℚ base_scheme_1.functionField :=
      { (localization_to_function_field i).range with
        algebraMap_mem' := fun q ↦ by
          refine ⟨algebraMap (binary_polynomial_spaces 0) (Away binary_polynomial_spaces (X i))
            (algebraMap ℚ (binary_polynomial_spaces 0) q), ?_⟩
          have h := eq_ratCast ((localization_to_function_field i).comp ((algebraMap (binary_polynomial_spaces 0)
            (Away binary_polynomial_spaces (X i))).comp (algebraMap ℚ (binary_polynomial_spaces 0)))) q
          simp only [RingHom.coe_comp, Function.comp_apply] at h
          rw [h, eq_ratCast] }
    have hle : Algebra.adjoin ℚ {localization_to_function_field i (dehomogenize_chart i j)} ≤ T :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨dehomogenize_chart i j, rfl⟩)
    exact hle hy

private lemma generic_function_eq_chart_ratio [IsIntegral base_scheme_1] [Nonempty (standard_chart 0)] :
    generic_rational_function = localization_to_function_field 0 (dehomogenize_chart 0 1) := rfl

private lemma nonempty_basic_open_product : Nonempty (Proj.basicOpen binary_polynomial_spaces (X 0 * X 1)) :=
  basic_open_nonempty (SetLike.mul_mem_graded (variable_mem_degree_one 0) (variable_mem_degree_one 1))
    (by norm_num) (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))

private lemma away_coordinate_overlap [IsIntegral base_scheme_1] (i : Fin 2)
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

private lemma generic_rational_function_inv [IsIntegral base_scheme_1] [Nonempty (standard_chart 0)] :
    generic_rational_function⁻¹ = localization_to_function_field 1 (dehomogenize_chart 1 0) := by
  have := nonempty_basic_open_product
  rw [generic_function_eq_chart_ratio]
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [away_coordinate_overlap 0 (variable_mem_degree_one 1) rfl,
    away_coordinate_overlap 1 (variable_mem_degree_one 0) (mul_comm _ _), ← map_mul, ← map_mul,
    away_map_chart_coordinate, map_one, map_one]

theorem integral_scheme_estimate : scheme_point_condition := by
  intro _ _ y
  rw [generic_rational_function_inv, generic_function_eq_chart_ratio]
  exact ⟨chart_function_field_generated 0 1 (by decide) y, chart_function_field_generated 1 0 (by decide) y⟩

end w_arith.V.SchemeSetting_1
