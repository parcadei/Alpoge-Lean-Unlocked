module
public import P.SchemeGeometricCriterion_M06747

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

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

private lemma standard_chart_nonempty_1 (i : Fin 2) : Nonempty (standard_chart i) :=
  basic_open_nonempty (variable_mem_degree_one i) one_pos (X_ne_zero i)

private noncomputable def localization_to_function_field [IsIntegral base_scheme_1] (i : Fin 2) :
    Away binary_polynomial_spaces (X i) →+* base_scheme_1.functionField :=
  haveI := standard_chart_nonempty_1 i
  (base_scheme_1.germToFunctionField (standard_chart i)).hom.comp
    (Proj.awayToSection binary_polynomial_spaces (X i)).hom

private noncomputable def dehomogenize_chart (i j : Fin 2) : Away binary_polynomial_spaces (X i) :=
  Away.mk binary_polynomial_spaces (variable_mem_degree_one i) 1 (X j) (by simpa using variable_mem_degree_one j)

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

private instance projective_ideal_is_prime (x : base_scheme_1) : x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

private lemma localized_chart_coordinate_eq (i j : Fin 2) (x : base_scheme_1) (hx : x ∈ standard_chart i) :
    Proj.stalkIso' binary_polynomial_spaces x (base_scheme_1.presheaf.germ (standard_chart i) x hx
      (Proj.awayToSection binary_polynomial_spaces (X i) (dehomogenize_chart i j))) =
      mapId binary_polynomial_spaces (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (dehomogenize_chart i j) :=
  Proj.stalkIso'_germ binary_polynomial_spaces _ x hx _

private lemma variable_not_mem_of_chart_unit (i j : Fin 2) (x : base_scheme_1) (hx : x ∈ standard_chart i)
    (h : IsUnit (base_scheme_1.presheaf.germ (standard_chart i) x hx
      (Proj.awayToSection binary_polynomial_spaces (X i) (dehomogenize_chart i j)))) :
    X j ∉ x.asHomogeneousIdeal := by
  have h1 : IsUnit (mapId binary_polynomial_spaces (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (dehomogenize_chart i j)) := by
    convert h.map (Proj.stalkIso' binary_polynomial_spaces x) using 1
    exact (localized_chart_coordinate_eq i j x hx).symm
  replace h1 :=
    (isUnit_iff_isUnit_val (𝒜 := binary_polynomial_spaces) (𝔭 := x.asHomogeneousIdeal.toIdeal) _).2 h1
  have h2 : (mapId binary_polynomial_spaces (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (dehomogenize_chart i j)).val =
      IsLocalization.mk' (Localization.AtPrime x.asHomogeneousIdeal.toIdeal) (X j)
        (⟨X i ^ 1, by simpa using hx⟩ : x.asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [← Localization.mk_eq_mk']
    rfl
  rw [h2, IsLocalization.AtPrime.isUnit_mk'_iff] at h1
  exact h1

private lemma chart_ratios_mul_eq_one [IsIntegral base_scheme_1] :
    localization_to_function_field 0 (dehomogenize_chart 0 1) * localization_to_function_field 1 (dehomogenize_chart 1 0) = 1 := by
  have := nonempty_basic_open_product
  rw [away_coordinate_overlap 0 (variable_mem_degree_one 1) rfl,
    away_coordinate_overlap 1 (variable_mem_degree_one 0) (mul_comm _ _), ← map_mul, ← map_mul,
    away_map_chart_coordinate, map_one, map_one]

private lemma generic_rational_function_inv [IsIntegral base_scheme_1] [Nonempty (standard_chart 0)] :
    generic_rational_function⁻¹ = localization_to_function_field 1 (dehomogenize_chart 1 0) := by
  rw [generic_function_eq_chart_ratio]
  exact (eq_inv_of_mul_eq_one_right chart_ratios_mul_eq_one).symm

theorem integrality_criterion : scheme_chart_condition_2 := by
  intro _ _ x
  have hreg : ∀ (i j : Fin 2) (hx : x ∈ standard_chart i),
      algebraMap (base_scheme_1.presheaf.stalk x) base_scheme_1.functionField
        (base_scheme_1.presheaf.germ (standard_chart i) x hx
          (Proj.awayToSection binary_polynomial_spaces (X i) (dehomogenize_chart i j))) =
        localization_to_function_field i (dehomogenize_chart i j) := by
    intro i j hx
    have := standard_chart_nonempty_1 i
    exact Scheme.algebraMap_germ_eq_germToFunctionField (X := base_scheme_1) hx _
  have key : ∀ (i j : Fin 2) (hx : x ∈ standard_chart i) (a : base_scheme_1.presheaf.stalk x),
      algebraMap (base_scheme_1.presheaf.stalk x) base_scheme_1.functionField a *
        localization_to_function_field i (dehomogenize_chart i j) = 1 → X j ∉ x.asHomogeneousIdeal := by
    intro i j hx a ha
    apply variable_not_mem_of_chart_unit i j x hx
    refine isUnit_iff_exists_inv.2 ⟨a, ?_⟩
    apply IsFractionRing.injective (base_scheme_1.presheaf.stalk x) base_scheme_1.functionField
    rw [map_mul, hreg, map_one, mul_comm, ha]
  rw [generic_rational_function_inv, generic_function_eq_chart_ratio]
  refine ⟨⟨fun hx => ⟨_, hreg 0 1 hx⟩, ?_⟩, ⟨fun hx => ⟨_, hreg 1 0 hx⟩, ?_⟩⟩
  · rintro ⟨a, ha⟩
    by_contra hx0
    have hx1 := (scheme_geometric_criterion x).resolve_left hx0
    exact hx0 (key 1 0 hx1 a (by rw [ha]; exact chart_ratios_mul_eq_one))
  · rintro ⟨a, ha⟩
    by_contra hx1
    have hx0 := (scheme_geometric_criterion x).resolve_right hx1
    exact hx1 (key 0 1 hx0 a (by rw [ha, mul_comm]; exact chart_ratios_mul_eq_one))

end w_arith.V.SchemeSetting_1
