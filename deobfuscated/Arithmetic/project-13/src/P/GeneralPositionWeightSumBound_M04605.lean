import P.ConjugateTorusForms_M84160

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition w_arith.E.ConstantFamily_1
open Fin_101 int_102
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : LocalMatrixApproximation dep)

private theorem general_position_weight_sum_bound {t : PolynomialElimination_2.RelationTerm dep → ℕ} {C₀ : ℝ} (h : S.GeneralPosition_1 t C₀)
    {Y : ℝ → S.Ω.Sub Unit} (x : PolynomialElimination_2.RelationTerm dep → witt_vector_ring S.p) (T : Finset ι)
    (homogeneous_component_mem_move : ∀ d (c : ℝ), c ≤ ∑ β ∈ exists_field_extension_of_integral dep T, (S.P.A + S.P.Δ - 3 - prime_power_bound_condition.bounded_complexity_of_uniform_implication S.p (transform_germ_unique dep) S.exists_continuous_polynomial_divided_difference d β) →
      (S.m.a.G.fg_adjoin_and_is_transcendence_basis {d}).transform_submodule (complex_coordinate_components S.m.a.T x) ≤ S.m.lift (Y c))
    {θ : ℝ} {a : PolynomialElimination_2.Mat_100 dep}
    (ha : PolynomialElimination_2.weighted_span_value S.p (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a ≤
      θ - 3 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) {J : S.m.N.toint_102.admissible_endomorphisms}
    (blo_104 : J ∈ PolynomialElimination_2.local_sq_error_cutoff_estimate S.p (preserves_product_and_polynomial S.p) (dep := PolynomialElimination_2.relation_term_degree dep) S.m.a.T
      fun w => ∀ β, w β ≤ 2 * S.p ^ (S.exists_continuous_polynomial_divided_difference + β.1.2)) :
    (S.one_le_valuation_of_integral_ratios t).transform_submodule (PolynomialElimination_2.val (dep := PolynomialElimination_2.relation_term_degree dep) S.m.a.T x * J *
        S.h.ϱ (MvPolynomial.monomial a 1)) ≤ S.m.lift (Y ((exists_field_extension_of_integral dep T).card * S.P.A - θ)) := by
  rw [Sub.transform_submodule_mul, Sub.transform_submodule_mul]
  refine (Sub.transform_submodule_mono _ ((Sub.transform_submodule_mono J (S.weighted_span_value_congr a t)).trans (S.mem_local_error_cutoff blo_104 _))).trans ?_
  refine S.m.a.G.transform_le_of_singletons ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine homogeneous_component_mem_move _ _ ?_
  have theta_addition_condition_of_plane_curve : ∀ β ∈ exists_field_extension_of_integral dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.bounded_complexity_of_uniform_implication (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.exists_continuous_polynomial_divided_difference + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (PolynomialMeasure_5.finite_place_prime_pos S) _)).2 (by exact_mod_cast hw β)
    linarith [PolynomialMeasure_5.weighted_complexity_add S d w β, (PolynomialMeasure_5.uniform_complexity_bounds h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum theta_addition_condition_of_plane_curve)
  rw [← hs, PolynomialMeasure_5.relation_value_eq_sum] at ha
  simp only [← PolynomialMeasure_5.coefficient_valuation_eq, PolynomialMeasure_5.sum_indicator_mul_eq_sum] at ha
  have card : ((exists_field_extension_of_integral dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.eight_le_delta]) (by linarith [S.eight_le_delta])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

private theorem filtration_bound_of_theta_translation {t : PolynomialElimination_2.RelationTerm dep → ℕ} {C₀ : ℝ} (h : S.GeneralPosition_1 t C₀)
    {Y : ℝ → S.Ω.Sub Unit} {x : PolynomialElimination_2.RelationTerm dep → witt_vector_ring S.p} {e : PolynomialElimination_2.Pol_101 (padic_matrix_set_transform S.p) dep}
    (T : Finset ι) (θ : ℝ) (trace_bound_of_entry_bounds : ThetaTranslationLaw S.exists_continuous_polynomial_divided_difference S.m.a.T S.h.ϱ e x)
    (homogeneous_component_mem_move : ∀ d (c : ℝ), c ≤ ∑ β ∈ exists_field_extension_of_integral dep T, (S.P.A + S.P.Δ - 3 - prime_power_bound_condition.bounded_complexity_of_uniform_implication S.p (transform_germ_unique dep) S.exists_continuous_polynomial_divided_difference d β) →
      (S.m.a.G.fg_adjoin_and_is_transcendence_basis {d}).transform_submodule (complex_coordinate_components S.m.a.T x) ≤ S.m.lift (Y c)) :
    (PolynomialElimination_2.weighted_filtration S.p dep (preserves_product_and_polynomial S.p) (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T)
        (θ - 3 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ)).map (LinearMap.mulLeft (preserves_product_and_polynomial S.p) e) ≤
      PolynomialMeasure_5.lie_comparison_of_sequence_inclusion S t (S.m.lift (S.X.M S.P ⊓ Y ((exists_field_extension_of_integral dep T).card * S.P.A - θ) ⊔ S.X.Pol_101 S.P)) := by
  refine Submodule.map_le_iff_le_comap.2 (PolynomialMeasure_5.restrict_support_le_of_monomials_mem fun a ha => ?_)
  obtain ⟨J, blo_104, err⟩ := trace_bound_of_entry_bounds
  have main := (general_position_weight_sum_bound S h x T homogeneous_component_mem_move ha blo_104).trans (PolynomialMeasure_5.lift_le_lift_sup _)
  have small := (PolynomialMeasure_5.valuation_derivation_change_le err ((S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.X.M S.P ⊓ Y ((exists_field_extension_of_integral dep T).card * S.P.A - θ) ⊔ S.X.Pol_101 S.P))
  rw [← Sub.transform_submodule_mul] at small
  have total := (Sub.transform_add_le_sup _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

private theorem weighted_subobject_of_length_comparison {t : PolynomialElimination_2.RelationTerm dep → ℕ} {C₀ : ℝ} (h : S.GeneralPosition_1 t C₀) {y : ι → witt_vector_ring S.p}
    {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : WittFiltrationLengthComparison S y T Y) (θ : ℝ) :
    S.subobject_of_weighted_submodule t (PolynomialElimination_2.exists_bounded_integral_polynomial S.p dep (padic_matrix_set_transform S.p) S.P.N (PolynomialElimination_2.weight_filtration_submodule dep (padic_matrix_set_transform S.p) y (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T)
        (θ - 3 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ))) ≤
      S.exists_compact_nonvanishing_control_1 t (S.X.M S.P ⊓ Y ((exists_field_extension_of_integral dep T).card * S.P.A - θ) ⊔ S.X.Pol_101 S.P) := by
  obtain ⟨x, e, finite_set_estimate_10, tr, mv⟩ := hY.move
  rw [← finite_set_estimate_10.2 _ S.dimension_le_prime]
  refine exists_multiplier_of_le_of_subset.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.integral_ratio_gradient_estimate h φ le_sup_right (filtration_bound_of_theta_translation S h T θ tr mv hφ)

private theorem weight_filtration_image_mono {y : ι → witt_vector_ring S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : WittFiltrationLengthComparison S y T Y)
    {θ θ' : ℝ} (hθ : θ ≤ θ') :
    PolynomialElimination_2.exists_bounded_integral_polynomial S.p dep (padic_matrix_set_transform S.p) S.P.N (PolynomialElimination_2.weight_filtration_submodule dep (padic_matrix_set_transform S.p) y (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ) ≤
      PolynomialElimination_2.exists_bounded_integral_polynomial S.p dep (padic_matrix_set_transform S.p) S.P.N (PolynomialElimination_2.weight_filtration_submodule dep (padic_matrix_set_transform S.p) y (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ') := by
  obtain ⟨x, e, finite_set_estimate_10, -⟩ := hY.move
  rw [← finite_set_estimate_10.2 _ S.dimension_le_prime, ← finite_set_estimate_10.2 _ S.dimension_le_prime]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans hθ))

private theorem finrank_weight_filtration_image (y : ι → witt_vector_ring S.p) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (preserves_product_and_polynomial S.p) (PolynomialElimination_2.exists_bounded_integral_polynomial S.p dep (padic_matrix_set_transform S.p) S.P.N
        (PolynomialElimination_2.weight_filtration_submodule dep (padic_matrix_set_transform S.p) y (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ)) : ℝ) =
      PolynomialMeasure_5.lie_102 S (fun β => exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T) β) θ := by
  rw [PolynomialElimination_2.weighted_span_cardinality_bound, PolynomialMeasure_5.lie_102]
  simp only [PolynomialMeasure_5.coefficient_valuation_eq]
  exact congrArg (fun s : Set (PolynomialElimination_2.Mat_100 dep) => (s.ncard : ℝ))
    (Set.ext fun a => (PolynomialMeasure_5.mem_homogeneous_system_iff S _ θ a).symm)

private theorem filtration_length_difference_le {y : ι → witt_vector_ring S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : WittFiltrationLengthComparison S y T Y)
    (θ : ℝ) : eta_100 (S.X.M S.P ⊓ Y ((exists_field_extension_of_integral dep T).card * S.P.A - θ) ⊔ S.X.Pol_101 S.P) - eta_100 (S.X.Pol_101 S.P) ≤
      (admissible_polynomial_family_estimate (transform_germ_unique dep) S.κ).real (S.P.arithmetic_families_of_functions (EquivariantDomainMap (fun β => exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T) β)
        (θ + Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) S.P.N)) := by
  rw [hY.len]
  exact PolynomialMeasure_5.equivariant_family_estimate S.X S.P (by linarith [S.eight_le_delta]) _ _ θ

theorem polynomial_measure_estimate_4 : witt_product_bound_of_measure_comparison := by
  intro h_arg_2244 h_arg_8276 boolean_fiber_count ι _ _ dep C₀ S hε t h y T Y θ hT hY
  have hτ := PolynomialMeasure_5.differential_height_eliminant hT
  have wide : (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * 1 ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ with h_loc_10794
  set Z := S.X.M S.P ⊓ Y ((exists_field_extension_of_integral dep T).card * S.P.A - θ) ⊔ S.X.Pol_101 S.P with int_109
  set b := fun c : ℝ => PolynomialElimination_2.exists_bounded_integral_polynomial S.p dep (padic_matrix_set_transform S.p) S.P.N
    (PolynomialElimination_2.weight_filtration_submodule dep (padic_matrix_set_transform S.p) y (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) c) with hb
  have below : S.subobject_of_weighted_submodule t (b θ') ≤ S.exists_compact_nonvanishing_control_1 t Z := weighted_subobject_of_length_comparison S h hY θ
  have h_le_5795 : S.subobject_of_weighted_submodule t (b θ') ≤ S.subobject_of_weighted_submodule t (b θ) :=
    PolynomialMeasure_5.weighted_subobject_mono S t (weight_filtration_image_mono S hY (show θ' ≤ θ by linarith))
  have exi_200 := Con_101.symm_rel_triangle (S.exists_compact_nonvanishing_control_1 t Z) (S.subobject_of_weighted_submodule t (b θ')) (S.subobject_of_weighted_submodule t (b θ))
  rw [Con_101.controlled_product_with_indicator_comm _ (S.subobject_of_weighted_submodule t (b θ')), Con_101.relative_value_eq_sub_of_le below, Con_101.relative_value_eq_sub_of_le h_le_5795] at exi_200
  simp only [val_eq_ratio_multiplier, PolynomialMeasure_5.valuation_multiplier_product, hb, finrank_weight_filtration_image] at exi_200
  have len := (abs_le.1 (h_arg_2244 dep C₀ S hε t h Z le_sup_right (sup_le inf_le_left S.polynomial_atlas_le))).2
  have thr_101 := filtration_length_difference_le S hY θ
  have flat := (abs_le.1 (PolynomialMeasure_5.measure_error_le S (fun β => exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T) β)
    (θ + Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ))).2
  have cut := (PolynomialMeasure_5.linear_forms_mono S _ (c := θ + Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (h_arg_8276 dep S _ θ' hτ)
  have low := PolynomialMeasure_5.linear_forms_le_of_general_position h hτ θ'
  have high := boolean_fiber_count dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : pairing_growth_constant (o097893 dep) C₀ * S.P.ε * S.X.analytic_at_of_local_condition S.P = real_growth_constant (o097893 dep) C₀ * S.P.ε * S.X.analytic_at_of_local_condition S.P +
      20 * (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * S.P.ε * S.X.analytic_at_of_local_condition S.P + fueter_polya_bound (o097893 dep) * S.P.ε * S.X.analytic_at_of_local_condition S.P +
      fueter_polya_threshold (o097893 dep) C₀ * S.P.ε * S.X.analytic_at_of_local_condition S.P + 2 * (2 * |C₀| * S.P.ε * S.X.analytic_at_of_local_condition S.P) := by
    simp only [pairing_growth_constant, w_arith.E.ConstantFamily_1.o097893]; ring
  show _ ≤ pairing_growth_constant (o097893 dep) C₀ * S.P.ε * S.X.analytic_at_of_local_condition S.P
  rw [split]
  linarith

end w_arith.AllDegreesForm_1
