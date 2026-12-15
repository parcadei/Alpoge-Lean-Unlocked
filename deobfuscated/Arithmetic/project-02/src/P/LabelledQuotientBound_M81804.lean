module
public import P.PowerWindowEndpointBound_M32131
public import P.FgAdjoinAndIsTranscendenceBasis_M20980

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField Polynomial has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace ApproximateRootTranslations

variable {g d c : ℕ} {X : ApproximateRootTranslations g d} {J : ℝ} {e : Fin (dimension_degree_bound g d) → X.K}
  {la : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

private theorem dimension_degree_le_iterate (hG : Num_100 G) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) :
    dimension_degree_bound g d ≤ G^[i + 4] b := by
  have h₁ : d + 1 ≤ G^[i + 3] b := hG.up (hG.step_succ_le_step hd) (by omega)
  have h₇ : 7 * (g - 1) ≤ G^[i + 3] b :=
    hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i) (by norm_num)) (hG.functional_sub_le_of_replacement (hG.up hgb (by omega)))
  show (d + 1) * (7 * (g - 1)) ≤ G^[i + 4] b
  exact hG.mat_101 h₁ h₇

variable (hG : Num_100 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.BoundedSectionGenerators J e)
  (hE : X.labelled_polynomial_condition e la E)
include hG hg hgb hd hc he hE

theorem labelled_polynomial_condition.monomial_ratio_size_bound (a : Fin (dimension_degree_bound g d)) :
    algebraic_approximation_bound X.F J (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (G^[i + 70] b)
      (e a / monomial_triple e la 0) := by
  have hs0 : monomial_triple e la 0 ≠ 0 := hE.local_factor_congruence.1
  have h_lt_1240 : e a ∈ X.exists_etale_factorization_1 4 := he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨A, valuation_test_element, h_loc_14065, hA⟩ := hE.exists_separable_polynomial_relation hg h_lt_1240
  have h_le_3987 : bivariate_total_degree_le_1 (8 * g - 8) E := hE.of_forall_coeff_eval hg
  have form_nonneg_of_mem : 8 * g - 8 ≠ 0 := by omega
  have h_loc_9582 : 8 * g ≤ G^[i + 3] b := hG.mat_101 (hG.exists_uniform_auxiliary_threshold (by norm_num)) (hG.up hgb (by omega))
  have hn : 8 * g - 8 ≤ G^[i + 3] b := hG.functional_sub_le_of_replacement h_loc_9582
  have h_le_7434 : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size E ≤ G^[i + 30] b := labelled_polynomial_condition.power_window_endpoint_bound hG hg hgb hd hc he hE
  have hD : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size (derivative E) ≤ G^[i + 30 + 4] b :=
    (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG h_le_7434
  have complex_function_pairing : finite_family_approximation_condition X.F J e (8 * g - 8 - 1) (G^[i + 34 + 10] b)
      (polynomial_map_of_coefficients (8 * g - 8 - 1) (derivative E) (monomial_triple e la 0) (monomial_triple e la 1) (monomial_triple e la 2)) :=
    monomial_substitution_size_bound (i := i + 34) hG (hG.up hc (by omega)) (hG.up ((Nat.sub_le _ _).trans hn) (by omega)) hD
  have height_bound_prod : finite_family_approximation_condition X.F J e (8 * g - 8) (G^[i + 44] b)
      (polynomial_map_of_coefficients (8 * g - 8) A (monomial_triple e la 0) (monomial_triple e la 1) (monomial_triple e la 2)) := by
    have hm := (finite_family_approximation_condition.exists_marked_curve_family (F := X.F) (J := J) (e := e) (n := 0) a).mul complex_function_pairing
    rw [zero_add, show 1 + (8 * g - 8 - 1) = 8 * g - 8 by omega] at hm
    convert hm using 1
    simp only [triple_invariant, ternary_expression] at hA
    rw [h_loc_14065.subset_polynomial_expansion hs0, h_le_3987.derivative_coeff_bound.subset_polynomial_expansion hs0, ← hA, ← pow_sub_one_mul form_nonneg_of_mem]
    field_simp
  have hAs : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size A ≤ G^[i + 44 + 20] b :=
    labelled_polynomial_condition.monomial_weight_filtration (i := i + 44) hG hg (hG.up hgb (by omega)) (hG.up hd (by omega))
      (hG.up hc (by omega)) he hE valuation_test_element h_loc_14065 height_bound_prod
  exact ⟨A, derivative E, hG.up hAs (by omega), hG.up hD (by omega), hE.local_factor_congruence.2.1, hA⟩

theorem labelled_polynomial_condition.labelled_quotient_bound {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (l l' : Fin (dimension_degree_bound g d) → Fin (c' + 1)) :
    algebraic_approximation_bound X.F J (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (G^[i + 74] b)
      (labelled_family_value e l / labelled_family_value e l') := by
  have hs0 : monomial_triple e la 0 ≠ 0 := hE.local_factor_congruence.1
  have hcard : (Finset.univ : Finset (Fin (dimension_degree_bound g d))).card ≤ G^[i + 71] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up (dimension_degree_le_iterate hG hgb hd) (by omega)
  have hw : ∀ l'' : Fin (dimension_degree_bound g d) → Fin (c' + 1),
      algebraic_approximation_bound X.F J (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (G^[i + 71 + 1] b)
        (labelled_family_value e l'' / monomial_triple e la 0) := by
    intro l''
    have hsum : labelled_family_value e l'' / monomial_triple e la 0 = ∑ a, ((l'' a : ℕ) : X.K) * (e a / monomial_triple e la 0) := by
      simp only [labelled_family_value, Finset.sum_div, mul_div_assoc]
    rw [hsum]
    refine algebraic_approximation_bound.pol_100 hG hcard fun a _ => ?_
    have hl : ((l'' a : ℕ)) ≤ G^[i + 70] b :=
      hG.up ((Nat.lt_succ_iff.mp (l'' a).isLt).trans hc') (by omega)
    exact algebraic_approximation_bound.mul hG (algebraic_approximation_bound.natCast hl)
      (labelled_polynomial_condition.monomial_ratio_size_bound hG hg hgb hd hc he hE a)
  rw [← div_div_div_cancel_right₀ hs0 (labelled_family_value e l) (labelled_family_value e l')]
  exact algebraic_approximation_bound.up hG (algebraic_approximation_bound.hol_100 hG (hw l) (hw l')) (by omega)

theorem labelled_polynomial_condition.monomial_triple_invariant_bound {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c' + 1)) :
    algebraic_approximation_bound X.F J (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (G^[i + 74] b)
      (triple_invariant (monomial_triple e la')) :=
  labelled_polynomial_condition.labelled_quotient_bound hG hg hgb hd hc he hE hc' (la' 1) (la' 0)

theorem labelled_polynomial_condition.ternary_monomial_approximation {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c' + 1)) :
    algebraic_approximation_bound X.F J (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (G^[i + 74] b)
      (ternary_expression (monomial_triple e la')) :=
  labelled_polynomial_condition.labelled_quotient_bound hG hg hgb hd hc he hE hc' (la' 2) (la' 0)

end ApproximateRootTranslations

end w_arith.scalar_extension_condition_1
