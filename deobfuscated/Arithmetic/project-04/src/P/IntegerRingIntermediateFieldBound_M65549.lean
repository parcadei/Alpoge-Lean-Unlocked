module
public import P.IntermediateFieldHypothesis_M26425
public import P.IntegralityCriterion_M09070
public import P.SchemeGeometricCriterion_M06747
public import P.SchemeIntegrality_M34960
public import P.IntegralGeometryBound_M27954

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry ProperIntegralSchemeData

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

private lemma exterior_singleton_smul {k K : Type} [Field k] [Field K] [Algebra k K] (c : K)
    (v : Ω[K⁄k]) :
    c • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => v) =
      exteriorPower.ιMulti K 1 (fun _ : Fin 1 => c • v) := by
  apply (exteriorPower.oneEquiv K Ω[K⁄k]).injective
  rw [map_smul, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti]

private lemma exterior_power_singleton_differential {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (mem_base_of_mem_dvr_localizations : t - 1 ≠ 0) :
    (t * (t - 1)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t * (t - 1))⁻¹ • KaehlerDifferential.D k K t) =
      (1 : K) • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) := by
  rw [exterior_singleton_smul, exterior_singleton_smul, smul_smul, mul_inv_cancel₀ (mul_ne_zero ht mem_base_of_mem_dvr_localizations)]

private lemma smul_cancel_sub_one_differential {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (mem_base_of_mem_dvr_localizations : t - 1 ≠ 0) :
    (t * (t - 1)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t - 1)⁻¹ • KaehlerDifferential.D k K t) =
      t • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) := by
  rw [exterior_singleton_smul, exterior_singleton_smul, smul_smul, mul_assoc, mul_inv_cancel₀ mem_base_of_mem_dvr_localizations, mul_one]

private lemma inv_smul_product_differential {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (mem_base_of_mem_dvr_localizations : t - 1 ≠ 0) :
    (t⁻¹ * (1 - t⁻¹)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t * (t - 1))⁻¹ • KaehlerDifferential.D k K t) =
      (-t⁻¹) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  rw [exterior_singleton_smul, exterior_singleton_smul, Derivation.leibniz_inv, smul_smul, smul_smul]
  congr 2
  funext
  congr 1
  field_simp

private lemma neg_smul_shifted_differential {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (mem_base_of_mem_dvr_localizations : t - 1 ≠ 0) :
    (t⁻¹ * (1 - t⁻¹)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t - 1)⁻¹ • KaehlerDifferential.D k K t) =
      (-1 : K) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  rw [exterior_singleton_smul, exterior_singleton_smul, Derivation.leibniz_inv, smul_smul, smul_smul]
  congr 2
  funext
  congr 1
  field_simp

private lemma base_element_sub_one_ne_zero : base_field_element - 1 ≠ 0 := by
  intro h
  have h1 : base_field_element = 1 := sub_eq_zero.mp h
  apply integral_geometry_bound
  change KaehlerDifferential.D ℚ rational_proper_integral_scheme.K base_field_element = 0
  rw [h1]
  exact Derivation.map_one_eq_zero _

private lemma binary_determinant_eval {A : Type} [CommRing A] [Algebra ℚ A] (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (rational_integral_polynomial.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  simp [rational_integral_polynomial]

private lemma generic_coordinate_zero :
    rational_binary_coordinate 0 = base_field_element * (base_field_element - 1) := by
  refine (binary_determinant_eval (A := rational_proper_integral_scheme.K)
    (fun i => function_field_coordinates i / function_field_coordinates 0)).trans ?_
  change (1 : rational_proper_integral_scheme.K) / 1 * (base_field_element / 1) * (base_field_element / 1 - 1 / 1) = _
  ring

private lemma generic_inverse_product :
    rational_binary_coordinate 1 = base_field_element⁻¹ * (1 - base_field_element⁻¹) := by
  have ht : base_field_element ≠ 0 := scheme_integrality
  refine (binary_determinant_eval (A := rational_proper_integral_scheme.K)
    (fun i => function_field_coordinates i / function_field_coordinates 1)).trans ?_
  change (1 : rational_proper_integral_scheme.K) / base_field_element * (base_field_element / base_field_element) *
    (base_field_element / base_field_element - 1 / base_field_element) = _
  rw [div_self ht, one_div, mul_one]

theorem integer_ring_intermediate_field_bound : tower_intermediate_field_embedding_condition := by
  intro heq i x
  have ht : base_field_element ≠ 0 := scheme_integrality
  have mem_base_of_mem_dvr_localizations : base_field_element - 1 ≠ 0 := base_element_sub_one_ne_zero
  rcases scheme_geometric_criterion x with hx | hx
  · obtain ⟨h, hI, hg⟩ := heq 0
    obtain ⟨s, hs⟩ : formal_series_relation (X := base_scheme_1) x generic_rational_function :=
      (integrality_criterion x).1.1 hx
    have hs' : algebraMap (rational_proper_integral_scheme.X.presheaf.stalk x) rational_proper_integral_scheme.K s =
        base_field_element := hs
    refine ⟨0, hx, affine_chart 0, hx, h, hI, ?_⟩
    have hg' : algebraMap (rational_proper_integral_scheme.X.presheaf.stalk x) rational_proper_integral_scheme.K
        (rational_proper_integral_scheme.X.presheaf.germ (affine_chart 0).1 x hx h) =
        base_field_element * (base_field_element - 1) := (hg x hx).trans generic_coordinate_zero
    rw [hg', pow_zero, mul_one]
    fin_cases i
    · refine ⟨1, fun _ => 1, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, map_one, hs']
      exact exterior_power_singleton_differential (k := ℚ) base_field_element ht mem_base_of_mem_dvr_localizations
    · refine ⟨1, fun _ => s, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, hs']
      exact smul_cancel_sub_one_differential (k := ℚ) base_field_element mem_base_of_mem_dvr_localizations
  · obtain ⟨h, hI, hg⟩ := heq 1
    obtain ⟨s, hs⟩ : formal_series_relation (X := base_scheme_1) x generic_rational_function⁻¹ :=
      (integrality_criterion x).2.1 hx
    have hs' : algebraMap (rational_proper_integral_scheme.X.presheaf.stalk x) rational_proper_integral_scheme.K s =
        base_field_element⁻¹ := hs
    refine ⟨1, hx, affine_chart 1, hx, h, hI, ?_⟩
    have hg' : algebraMap (rational_proper_integral_scheme.X.presheaf.stalk x) rational_proper_integral_scheme.K
        (rational_proper_integral_scheme.X.presheaf.germ (affine_chart 1).1 x hx h) =
        base_field_element⁻¹ * (1 - base_field_element⁻¹) := (hg x hx).trans generic_inverse_product
    rw [hg', pow_zero, mul_one]
    have hns : algebraMap (rational_proper_integral_scheme.X.presheaf.stalk x) rational_proper_integral_scheme.K (-s) =
        -base_field_element⁻¹ :=
      ((algebraMap (rational_proper_integral_scheme.X.presheaf.stalk x) rational_proper_integral_scheme.K).map_neg
        s).trans (congrArg Neg.neg hs')
    fin_cases i
    · refine ⟨1, fun _ => -s, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, hns, hs']
      exact inv_smul_product_differential (k := ℚ) base_field_element ht mem_base_of_mem_dvr_localizations
    · refine ⟨1, fun _ => -1, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, map_neg, map_one, hs']
      exact neg_smul_shifted_differential (k := ℚ) base_field_element ht mem_base_of_mem_dvr_localizations

end w_arith.V.SchemeSetting_1
