import P.RadicalModuleHypotheses_M20782
import P.ExplicitBounds_M91209

noncomputable section

open MvPolynomial Metric w_arith w_arith.V.SchemeSetting_1 w_arith.Hyperbolic_1

namespace ProjectiveVarieties_1

def valuation_growth_condition_1 (a b : ℕ) : Prop := ∀ (N n d M s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (x : Fin M → K) (g : Fin s → MvPolynomial (Fin M) k) (I : Ideal (MvPolynomial (Fin N) K)), x ≠ 0 →
  (∀ l, (g l).IsHomogeneous e) → IntegralProjectiveFamily n d a b I → linear_form_gluing_mod_ideal I →
  (∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → Log_1.OffBoundary_1 g e x O → GoodReduction_1 n d a b O I) →
    (∃ (h : GL (Fin N) (AlgebraicClosure K)) (G : Set (MvPolynomial (Fin N) (AlgebraicClosure K))),
      (∀ f ∈ G, ∀ α, IsAlgebraic k (f.coeff α)) ∧
        ∀ f, f ∈ move h (I.map (map (algebraMap K (AlgebraicClosure K)))) ↔ IsSaturated_1 (Ideal.span G) f) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios_1 k p m (fun i => dyadic_derivation_condition.exists_joint_modular_model k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), (∀ c : k, algebraMap k K c ∈ O) → Log_1.IsLogOn_1 g e x O (dyadic_derivation_condition.exists_joint_modular_model k m τ (f i))

def analytic_valuation_condition : Prop := ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (p : ℕ)
  (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) (U : Set (Space_1 p)) (Φ : Space_1 p → A →ₐ[k] ℂ) (g : Space_1 p → ℂ)
  (V : Space_1 p → Matrix (Fin p) (Fin p) ℂ), 0 < p → derivation_weight_bound δ W → IsOpen U →
  (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) → AnalyticOnNhd ℂ g U →
  (∀ y ∈ U, g y ≠ 0 ∧ (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (drop_nonpos_of_zero_direction j) = ∑ i, V y j i * Φ y (δ i a)) →
    analytic_weight_condition_2 U (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) ∧
      ∀ y ∈ U, ∃ r > 0, ∃ c > 0, weight_domain_condition (ball y r) c fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)

structure AtlasReductionPrinciple : Prop where
  log_continuity_1 : matrix_analyticity_hypothesis → analytic_valuation_condition
  finite_valuation_condition_15 : dominating_transcendence_basis → bombieri_lang_condition_7 → SmoothHypersurfaces_1.explicit_finite_place_condition → analytic_valuation_condition → SmoothHypersurfaces_1.rooted_direction_relation → SmoothHypersurfaces_1.number_field_polynomial_criterion → translated_threshold_valuation_condition
  prime_ideal_of_polynomial_conditions : binary_growth_bound_condition → differential_measure_predicate → analytic_bound_condition
  projective_valuation_zero : RadicalModuleHypotheses → number_field_valuation_bound_1 → bounded_sum_intermediate_field_condition → uniform_iterated_derivative_bound → projective_ideal_eq_bot_or_cone_presentation → chart_compatibility_of_local_smoothness → PointSubgroupData → SmoothHypersurfaces_1.EquivariantDomainMap →
    ∀ a b, 0 < a → rational_matrix_bound a b → valuation_growth_condition_1 a b

theorem valuation_reduction_of_local_conditions {a b : ℕ} (ha : 0 < a) (hm : rational_matrix_bound a b) (f : SmoothHypersurfaces_1.DedekindValuationImplications) (y : SmoothHypersurfaces_1.AtlasReductionPrinciple) (z : SmoothHypersurfaces_1.ExplicitBounds_1)
    (function_subring_on : differential_measure_predicate) (padic_series_coeff : SmoothHypersurfaces_1.centralizes_rational_vector.analytic_differentiability_condition) (l : RadicalIdealConditions) (m : DedekindValuationImplications) (t : RadicalDerivationHypotheses) (x : AtlasReductionPrinciple) :
    (shafarevich_finiteness_3 a b ∧ Szpiro_1 a b) ∧ valuation_growth_condition_1 a b :=
  have weierstrass_invariants_and_torsion_mem := y.reg z.evaluation f.smooth_hypersurface_condition_1
  have ev := y.matrix_submodule_structure z.local_trivialization_of_constant_fibers z.analytic_measure_law z.continuous_polynomial_condition_33 z.polynomial_condition_8 f.smooth_hypersurface_condition_1
  have be := y.below z.base_condition_25 z.initial_condition_6 (y.exists_bounded_rational_representation z.auxiliary_condition_26)
  have transcendence_basis_specialization_step : SmoothHypersurfaces_1.ValuationExtensionAxioms := ⟨y.hypersurface_valuation_condition_4 z.compactness, y.hypersurface_valuation_condition_2 z.intermediate_field_polynomial_law,
    y.number_field_valuation_condition_18 z.bombieri_lang_condition_holds_3 weierstrass_invariants_and_torsion_mem y.field_valuation_condition_10, y.chart_submodule_1 z.scheme_criterion_1 f.smooth_hypersurface_condition_1,
    y.finite_valuation_condition_15 z.dominating_transcendence_basis_holds z.auxiliary_condition_2 ev (y.log_continuity_1 z.analytic_matrix_condition_11) be y.bounded_forms⟩
  have ope_100 := x.finite_valuation_condition_15 z.dominating_transcendence_basis_holds z.auxiliary_condition_2 ev (x.log_continuity_1 z.analytic_matrix_condition_11) be y.bounded_forms
  have mul_idempotent_both := x.prime_ideal_of_polynomial_conditions z.continuous_polynomial_condition_33 function_subring_on
  have k := radical_module_of_ideal_and_valuation_conditions f l m
  have mem_level_three_of_related := k.toRadicalIdealCriteria
  have mm := t.ideal_condition_5 mem_level_three_of_related
  have cl := t.closure k.field
  have fl := t.field_valuation_condition k mm cl
  have st := t.trace_span_of_paired_scalars k fl (t.integral_valuation_condition_7 k (t.sep mem_level_three_of_related t.matrix_linear_independence_4 mm (t.ratio mem_level_three_of_related t.matrix_linear_independence_4 (t.constant mem_level_three_of_related))
    (t.ideal_valuation_of_independence mem_level_three_of_related t.matrix_linear_independence_4 t.derive (t.aeval_aeval_eq_zero_or_pow_mul_unit mem_level_three_of_related) (t.ideal_valuation_condition_2 t.matrix_linear_independence_4))) cl fl) (t.special_linear_element_1 k.matrix_action_on_polynomial)
    (t.witt_transform_of_linear_independent k.matrix_action_on_polynomial) (t.exists_semisimple_nilpotent_decomposition k.matrix_action_on_polynomial)
  ⟨shafarevich_finiteness_of_radical_derivation ha hm f transcendence_basis_specialization_step padic_series_coeff ope_100 mul_idempotent_both l m t,
    x.projective_valuation_zero k (m.finite_field_condition_2 k (m.field_valuation_condition_22 k) (m.field_ring_condition_4 k)) fl (t.field_valuation_condition_17 k st (t.submodule_valuation_of_radical k (m.polynomial_continuity_7 k)))
      (t.integral_ideal_condition_8 k st) (analytic_differential_of_ideal_conditions f mul_idempotent_both l m) (point_subgroup_of_valuation_conditions f transcendence_basis_specialization_step padic_series_coeff ope_100 l m) weierstrass_invariants_and_torsion_mem a b ha hm⟩

end ProjectiveVarieties_1
