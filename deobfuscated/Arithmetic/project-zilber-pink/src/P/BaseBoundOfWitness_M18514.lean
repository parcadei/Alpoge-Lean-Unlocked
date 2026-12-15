import P.RankedIdealPropertyOfPairedCore_M84120
import P.HomogeneousSystemOfIntegralExtension_M92866
import P.AdmissibleFormsCriterion_M99076
import P.PrimeBoundOfPolynomialCondition_M26330
import P.DifferentialGeneratingSystem_M06210

set_option autoImplicit false
set_option exponentiation.threshold 999
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4
open finite_scale_index finite_scale_index.RankedValueSpace finite_scale_index.PadicLieComparison PolynomialMethods.Y CoreConstructions
@[reducible] def base_bound_of_witness (R₀ : ℕ) : LocalScaleSystem where
  F x := ack 6 (x + R₀)
  mono _ _ h := ack_mono_right 6 (Nat.add_le_add_right h _)
  le x := ack_mono_right 6 (x.le_add_right _)
  differential_valuations_of_series_eval a := ⟨(PolynomialMethods.C.FiniteMatrixPresentation · a), IntegralPolynomialExtensions_1.finite_matrix_presentation_mono⟩
  has_deriv_at_linear_exp_action D := .reindex_bounded_family fun R => polynomial_differentiation_condition_1.has_valuation_pullback_bounds D → ∃ c ≤ R, number_field_prime_map D c
  lc S D := .reindex_bounded_family (GeneratedFunctionAlgebra S D)
  mul_mem_both _ _ _ := fun ⟨_, l, h⟩ => ⟨let ⟨_, _, h, _⟩ := h.env; h.2.1.trans l, dependent_map_iff h.dou_100 l⟩
variable {R₀ R : ℕ}
theorem fin_100 (j : ℕ) (h : R₀ ≤ R) : A j R₀ ≤ A j R := (ack_mono_right 6 : Monotone (ack 6)).iterate j h
theorem top {P : ℕ → Prop} (h : ∃ c ≤ R₀, P c) : letI := base_bound_of_witness R₀; determinant_product_equations .top (arithmetic_function_family_of_intertwining 1) WeightedIrreducibilityBounds P :=
  letI := base_bound_of_witness R₀
  let ⟨c, a, b⟩ := h
  .intro c (b := ⟨fun R _ => (a.trans ((R₀.le_add_left R).trans (lt_ack_right 6 _).le)).trans (valuation_bound_mono_3 (j := 1) (by decide) le_rfl)⟩) b
theorem bounded_polynomial_field_transfer (o : PairedCoreHypotheses) (a : NumberFieldPolynomials_5.coordinate_set_bound R₀) : @IrreducibleChartCriterion (base_bound_of_witness R₀) :=
  letI := base_bound_of_witness R₀
  { env := fun S D s => by
      obtain ⟨⟨g, c, ζ⟩, u, h⟩ := (determinant_equations_of_special_linear (S := (CompatibleTorsionAction S D).eve_100 (WeightedIrreducibilityBounds D)) (k := arithmetic_function_family_of_intertwining 1) (F := fun x => (WeightedIrreducibilityBounds x.1).eve_100 ((WeightedIrreducibilityBounds x.2.1).eve_100 (WeightedIrreducibilityBounds x.2.2)))
        (P := fun x : LocalSubgroupData D (S.C D) × ℕ × ℂ => IsAlgebraic ℚ x.2.2 ∧ ∀ (p : ℕ) [Fact p.Prime] (v : multivariate_polynomial_analytic_hypothesis.Pad_200 p), x.2.1 < p → IntegralValuations_3.val_166 v →
          v.σ x.2.2 = x.2.2 → ∃ e : RationalMatrixAlgebraConditions D (S.C D) p, e.v = v ∧ e.toLocalSubgroupData = x.1) 0 (let ⟨g, c, ζ, h⟩ := ranked_prime_of_even_theta o S D s; ⟨(g, c, ζ), h⟩)
        fun R _ ⟨⟨R', l, i⟩, _⟩ => let ⟨g, ζ, u, v, w⟩ := i.env; let u := IntegralPolynomialExtensions_1.integral_residue_family_mono u l
          ⟨(g, R', ζ), ⟨⟨u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1, fun a => u.2.2.2.2.2.2 _ a.2⟩, l, dependent_map_iff v l⟩, IntegralPolynomialExtensions_1.dependent_range_iff_algebraic v, w⟩).ex
      exact .intro g (b := ⟨fun R s => (u.le R s).1⟩) (.intro c (b := ⟨fun R s => (u.le R s).2.1⟩) (.intro ζ (b := ⟨fun R s => (u.le R s).2.2⟩) h))
    analytic_bound_of_arithmetic_data := fun S D c => exi_101 0 (theta_absolute_value_bound o S D c) fun _ _ ⟨⟨_, l, i⟩, _⟩ => (i.associated_valuation c).1.imp fun _ h => ⟨h.1.trans l, h.2⟩
    successor_field_condition := fun D c => exi_101 0 (polynomial_row_field_of_paired_core o D c) fun _ _ ⟨_, _, l, i⟩ => (i c).imp fun _ h => ⟨h.1.trans l, h.2⟩
    ch := top a.2.1
    hd := top a.2.2
    augmented_inverse_family := fun D C s K N g d J f => exi_101 7 (padic_comparison_of_paired_core o D C s K N g d J f) fun R b ⟨c, t, u, v, w⟩ =>
      ⟨_, le_rfl, augmented_inverse_family (ValuedFieldExtension.homogeneous_system_of_integral_extension PolynomialMethods.K.box_parametrization_principle.polynomial_methods_valuation_extension_principle) D C s K N g R f b c t d J u v w⟩
    gen := fun {D C} s {K N} g f ζ z => determinant_product_of_degree 5 (auxiliary_matrix_minor.gen (analytic_continuation_of_paired o) g z) fun R b ⟨c, t, u, v⟩ =>
      let ⟨n, l, h⟩ := ValuedFieldExtension.gen PolynomialMethods.K.box_parametrization_principle.affineHeight_1 (ValuedFieldExtension.homogeneous_system_of_integral_extension PolynomialMethods.K.box_parametrization_principle.polynomial_methods_valuation_extension_principle) D C s K N g R f b c t ζ u v; ⟨n, NumberFieldPolynomials_5.polynomial_sum_range_bound l, _, le_rfl, h⟩
    hb := fun S D s t => exi_101 30 (bounded_representation_of_paired_core o S D s t) fun _ _ ⟨⟨R, l, i⟩, _⟩ => (admissible_forms_criterion (siegel_condition_of_paired_core o) (analytic_ball_condition_of_paired_core o) (paired_core_special_linear o)
      (valued_polynomial_of_paired_core_1 o) (finite_scale_of_paired_core o) (padic_lie_valuation_comparison o) (valuation_extension_of_paired_core_5 o) S D R s t i).imp fun _ h => ⟨h.1.trans (fin_100 _ l), h.2⟩
    cn := IntegralPolynomial_2.polynomial_valuation_extension_3
    permuted_coordinate_valuation_gap := IntegralPolynomial_2.natural_bound_of_arithmetic_variety (analytic_polynomial_bound_of_paired_core_1 o) (minpoly_condition_of_paired_core o) (scale_condition_of_paired_core o) (IntegralPolynomial_2.arithmetic_variety_of_minpoly (rational_minpoly_of_paired_core o))
    ce := IntegralPolynomial_2.prime_bound_of_polynomial_condition (analytic_polynomial_bound_of_paired_core_1 o) (minpoly_condition_of_paired_core o) }
theorem iterate_le_succ_level {h : ℕ} (b : ContainsSpecialLinear_1 R) (e : h ≤ 99 := by decide) : letI := base_bound_of_witness R; complex_scalar_tuple_condition (arithmetic_function_family_of_intertwining h) R ≤ ack 8 R := by
  letI := base_bound_of_witness R
  have t : ∀ x, 2 ^ (x + 2) ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add, pow_add]; omega
  have a : ∀ k, complex_scalar_tuple_condition k R ≤ A (2 * k) R := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k i =>
      have := le_expanded_bound_of_level_le k R
      have := @Nat.lt_two_pow_self (complex_scalar_tuple_condition k R)
      rw [complex_scalar_tuple_condition, Function.iterate_succ_apply', mul_add, NumberFieldPolynomials_5.iterate_bound_succ, NumberFieldPolynomials_5.iterate_bound_succ]
      exact ack_mono_right 6 (le_trans (by rw [pow_add]; unfold complex_scalar_tuple_condition at *; omega) ((t _).trans (ack_le_ack (by decide) i)))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((by decide : 1 ≤ 65536).trans b)
  have c : arithmetic_function_family_of_intertwining h ≤ 2 ^ (r - 1) := ((Nat.pow_le_pow_left (show Nat.pow 10 100 ≤ 2 ^ 400 by decide) h).trans_eq (pow_mul 2 400 h).symm).trans
    (Nat.pow_le_pow_right two_pos (by unfold ContainsSpecialLinear_1 at b; omega))
  have d := @Nat.lt_two_pow_self r
  have f : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right two_pos (r.sub_le 1)
  rw [ack_succ_succ 7]
  exact (a _).trans ((J.iterate_ack_le_succ_1 6 _ _).trans (ack_mono_right 7 (le_trans (by rw [pow_add]; omega) ((t r).trans (ack_mono_left r (by decide))))))
theorem exit : uniformization_uniqueness_and_boundary_condition := fun w S D R r₀ _ s i r2 l => by
  letI := base_bound_of_witness R
  have o : PairedCoreHypotheses := ⟨w.valuation_subring_coordinate_criterion, w.ch⟩
  haveI := bounded_polynomial_field_transfer o i.abs
  have x : ((CompatibleTorsionAction S D).eve_100 ((WeightedIrreducibilityBounds D).eve_100 (WeightedIrreducibilityBounds r₀))).p R :=
    ⟨⟨R, le_rfl, i⟩, ⟨⟨R, le_rfl, let ⟨_, _, h, _⟩ := i.env; h.1⟩, R, le_rfl, fun c => (i.associated_valuation c).2.1⟩, l⟩
  refine ⟨?_, fun t => ?_⟩
  · obtain ⟨c, h⟩ := (prime_algebra_of_theta_relations o S D s r₀ r2).padic_complex_valuation_partial_deriv
    obtain ⟨c', a, h⟩ := h.differential_elimination_bound x
    obtain ⟨ζ, b, h⟩ := h.differential_elimination_bound x
    exact ⟨c, c', a.trans (iterate_le_succ_level i.abs.1), ζ, dependent_map_iff b (iterate_le_succ_level i.abs.1), h⟩
  · obtain ⟨c, h⟩ := (intermediate_field_of_theta_relations o S (field_extension_of_paired_core o) D s t r₀ r2).padic_complex_valuation_partial_deriv
    obtain ⟨c', a, h⟩ := h.differential_elimination_bound x
    exact ⟨c, c', a.trans (iterate_le_succ_level i.abs.1), h⟩
end PolynomialMethods.ArithmeticPolynomial_4
