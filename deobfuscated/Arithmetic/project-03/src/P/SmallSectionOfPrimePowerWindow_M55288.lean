module
public import P.TripleInvariantDerivativeRatio_M33882
public import P.ExistsBoundedRelationGenerators_M35351
public import P.CoordinateTransitionCompatible_M63635

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField Polynomial has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

private theorem iterated_genus_bounds {G : ℕ → ℕ} (hG : Num_100 G) {g k i b : ℕ} (hgb : g ≤ G^[i] b) (hk : k ≤ G^[i] b) :
    8 * g - 8 ≤ G^[i + 5] b ∧ k * (8 * g - 8) ≤ G^[i + 5] b ∧ k * (8 * g - 8) ^ 2 ≤ G^[i + 5] b ∧
      (k * (8 * g - 8) ^ 2 + 1) * (8 * g - 8) ≤ G^[i + 7] b := by
  have h_loc_9582 : 8 * g ≤ G^[i + 3] b := hG.mat_101 (hG.exists_uniform_auxiliary_threshold (by norm_num)) (hG.up hgb (by omega))
  have h_loc_20698 : 8 * g - 8 ≤ G^[i + 3] b := hG.functional_sub_le_of_replacement h_loc_9582
  have h_le_515 : k * (8 * g - 8) ≤ G^[i + 4] b := hG.mat_101 (hG.up hk (by omega)) h_loc_20698
  have hsq : (8 * g - 8) ^ 2 ≤ G^[i + 4] b := hG.pow_le_span_bounded_monomials h_loc_20698 (hG.exists_uniform_auxiliary_threshold (i := i + 1) (by norm_num))
  have analytic_bound_of_normalizer_reduction : k * (8 * g - 8) ^ 2 ≤ G^[i + 5] b := hG.mat_101 (hG.up hk (by omega)) hsq
  have h1 : k * (8 * g - 8) ^ 2 + 1 ≤ G^[i + 6] b := hG.step_succ_le_step analytic_bound_of_normalizer_reduction
  exact ⟨hG.up h_loc_20698 (by omega), hG.up h_le_515 (by omega), analytic_bound_of_normalizer_reduction, hG.mat_101 h1 (hG.up h_loc_20698 (by omega))⟩

private theorem approximation_bound_derivative {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K]
    {J : ℝ} {x y u v : K} {G : ℕ → ℕ} (hG : Num_100 G) {m b D n : ℕ}
    (hu : algebraic_approximation_bound F J x y (G^[m] b) u) (wed_100 : algebraic_approximation_bound F J x y (G^[m] b) v)
    (hD : D ≤ G^[m] b) (hn : n ≤ G^[m] b) (t : Fin (D + 1) × Fin n) :
    algebraic_approximation_bound F J x y (G^[m + 2] b) (indexed_power_term D n u v t) := by
  unfold indexed_power_term
  split_ifs
  · exact algebraic_approximation_bound.mul hG (algebraic_approximation_bound.pow hG hu ((Nat.lt_succ_iff.1 t.1.isLt).trans hD))
      (algebraic_approximation_bound.pow hG wed_100 (t.2.isLt.le.trans hn))
  · exact algebraic_approximation_bound.exists_bounded_local_ideal_expansion

namespace ApproximateRootTranslations

variable {g d c : ℕ} {X : ApproximateRootTranslations g d} {J : ℝ} {e : Fin (dimension_degree_bound g d) → X.K}
  {la : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

theorem SmallSectionCondition.small_section_of_prime_power_window (hG : Num_100 G) {ι : Type*} [Fintype ι] {k : ℕ} {t : ι → X.F} {f : ι → X.K}
    (hι : Nat.card ι ≤ G^[i] b) (ht : ∀ a, (field_weight_filtration X.F J).size (t a) ≤ G^[i] b)
    (hf : ∀ a, X.SmallSectionCondition J e la k (G^[i] b) (f a)) :
    X.SmallSectionCondition J e la k (G^[i + 2] b) (∑ a, t a • f a) := by
  refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hf a).mem, ?_⟩
  rw [Finset.sum_div]
  simp only [smul_div_assoc]
  exact algebraic_approximation_bound.small_section_of_prime_power_window hG hι ht fun a => (hf a).small

variable (hG : Num_100 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.BoundedSectionGenerators J e)
  (hE : X.labelled_polynomial_condition e la E)
include hG hg hgb hd hc he hE

theorem labelled_polynomial_condition.iterated_monomial_triple_bound {la' : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c + 1)} {E' : X.F[X][Y]}
    (hle_121 : X.labelled_polynomial_condition e la' E') {k : ℕ} (hk : k ≤ G^[i] b) (t : doubled_finite_grid g k) :
    algebraic_approximation_bound X.F J (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (G^[i + 106] b)
      (indexed_polynomial_pair_value e la la' E E' k t) := by
  obtain ⟨h_loc_9582, h_le_515, analytic_bound_of_normalizer_reduction, -⟩ := iterated_genus_bounds hG hgb hk
  rcases t with t | t
  · have hx : algebraic_approximation_bound X.F J (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (G^[i + 5] b)
        (triple_invariant (monomial_triple e la)) := algebraic_approximation_bound.left hG (i := i + 4)
    have hy : algebraic_approximation_bound X.F J (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (G^[i + 5] b)
        (ternary_expression (monomial_triple e la)) := algebraic_approximation_bound.right hG (i := i + 4)
    have hm := approximation_bound_derivative hG hx hy analytic_bound_of_normalizer_reduction h_loc_9582 t
    have hP : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size (derivative E) ≤ G^[i + 34] b :=
      (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG (labelled_polynomial_condition.power_window_endpoint_bound hG hg hgb hd hc he hE)
    have hq : algebraic_approximation_bound X.F J (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (G^[i + 34] b)
        (aevalAeval (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (derivative E)) := algebraic_approximation_bound.eval hP
    have hq' := algebraic_approximation_bound.pow hG hq (hG.up h_le_515 (by omega))
    have hm' : algebraic_approximation_bound X.F J (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (G^[i + 34 + 1] b)
        (indexed_power_term _ _ (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) t) :=
      hm.mono (hG.iterate_le_size_add_mul (by omega) le_rfl)
    have height_ratio_le := algebraic_approximation_bound.hol_100 hG hm' hq'
    simp only [indexed_polynomial_pair_value, Sum.elim_inl]
    exact height_ratio_le.mono (hG.iterate_le_size_add_mul (by omega) le_rfl)
  · have hx := labelled_polynomial_condition.monomial_triple_invariant_bound hG hg hgb hd hc he hE hc la'
    have hy := labelled_polynomial_condition.ternary_monomial_approximation hG hg hgb hd hc he hE hc la'
    have hm := approximation_bound_derivative hG hx hy (hG.up analytic_bound_of_normalizer_reduction (by omega)) (hG.up h_loc_9582 (by omega)) t
    have hr := labelled_polynomial_condition.triple_invariant_derivative_ratio hG hg hgb hd hc he hE hc la'
    have hr' := algebraic_approximation_bound.pow hG hr (hG.up hk (by omega))
    have hP : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size (derivative E') ≤ G^[i + 74] b :=
      hG.up ((field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG (labelled_polynomial_condition.power_window_endpoint_bound hG hg hgb hd hc he hle_121)) (by omega)
    have hq := algebraic_approximation_bound.approximation_bound_aeval_aeval hG hx hy hP
    have hq' := algebraic_approximation_bound.pow hG hq (hG.up h_le_515 (by omega))
    have hm' : algebraic_approximation_bound X.F J (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (G^[i + 100 + 1] b)
        (indexed_power_term _ _ (triple_invariant (monomial_triple e la')) (ternary_expression (monomial_triple e la')) t) :=
      hm.mono (hG.iterate_le_size_add_mul (by omega) le_rfl)
    have h_loc_16964 := algebraic_approximation_bound.mul hG hm' hr'
    have hq'' : algebraic_approximation_bound X.F J (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (G^[i + 101 + 1] b)
        ((Polynomial.aevalAeval (triple_invariant (monomial_triple e la')) (ternary_expression (monomial_triple e la')) (derivative E')) ^
          (k * (8 * g - 8))) := hq'.mono (hG.iterate_le_size_add_mul (by omega) le_rfl)
    have height_ratio_le := algebraic_approximation_bound.hol_100 hG h_loc_16964 hq''
    simp only [indexed_polynomial_pair_value, Sum.elim_inr]
    exact (algebraic_approximation_bound.exi_106 height_ratio_le).mono (hG.iterate_le_size_add_mul (by omega) le_rfl)

theorem labelled_polynomial_condition.exists_pluricanonical_section_family {la' : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c + 1)} {E' : X.F[X][Y]}
    (hle_121 : X.labelled_polynomial_condition e la' E') (hcov : X.field_coordinate_relations e la la' E E') {k : ℕ} (hk₂ : 2 ≤ k) (hk : k ≤ G^[i] b) :
    ∃ f : Fin ((2 * k - 1) * (g - 1)) → X.K, (∀ a, X.SmallSectionCondition J e la k (G^[i + 140] b) (f a)) ∧
      LinearIndependent X.F f ∧ Submodule.span X.F (Set.range f) = X.exists_etale_factorization_1 k := by
  obtain ⟨-, -, -, hcard⟩ := iterated_genus_bounds hG hgb hk
  have hf := fun t => labelled_polynomial_condition.iterated_monomial_triple_bound hG hg hgb hd hc he hE hle_121 hk t
  have h_mem_2178 : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size E ≤ G^[i + 106] b :=
    hG.up (labelled_polynomial_condition.power_window_endpoint_bound hG hg hgb hd hc he hE) (by omega)
  have h_loc_11165 : Nat.card (doubled_finite_grid g k) ≤ G^[i + 106] b := by
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact hG.up (hG.lev_100 hcard hcard) (by omega)
  obtain ⟨z, hz, hrel⟩ := PlaneFunctionFieldPresentation.exists_bounded_relation_generators hG hE.coordinate_data_of_field_condition h_mem_2178
    (u := indexed_polynomial_pair_value e la la' E E' k) h_loc_11165 hf
  have hα : Nat.card (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8)) ≤ G^[i + 106 + 22] b := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hG.up hcard (by omega)
  have hw : ∀ a, algebraic_approximation_bound X.F J (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (G^[i + 106 + 22 + 2] b)
      (∑ t, z a (Sum.inl t) • indexed_polynomial_pair_value e la la' E E' k (Sum.inl t)) := fun a =>
    algebraic_approximation_bound.small_section_of_prime_power_window hG hα (fun t => hz a (Sum.inl t))
      fun t => (hf (Sum.inl t)).mono (hG.iterate_le_size_add_mul (by omega) le_rfl)
  set u : doubled_finite_grid g k → X.K := fun a => (∑ t, z a (Sum.inl t) • indexed_polynomial_pair_value e la la' E E' k (Sum.inl t)) *
    rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la)) ^ k with hu
  have h_loc_9143 : Submodule.span X.F (Set.range u) = X.exists_etale_factorization_1 k := linear_relation_span_criterion hg hE hle_121 hcov (by omega) z hrel
  obtain ⟨lift_period_matrix, hli, commuting_matrix_polynomial_relation⟩ := exists_independent_subfamily_span_eq_1 u (r := (2 * k - 1) * (g - 1)) (by
    rw [h_loc_9143, ratio_space_dimension (hx := X.transcendental) (hn := hk₂) (hg := by rw [X.integral_basis_comparison]; exact hg),
      X.integral_basis_comparison])
  have hD : rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la)) ^ k ≠ 0 := pow_ne_zero _ hE.local_factor_congruence.2.2
  refine ⟨u ∘ lift_period_matrix, fun a => ⟨?_, ?_⟩, hli, commuting_matrix_polynomial_relation.trans h_loc_9143⟩
  · rw [← h_loc_9143, ← commuting_matrix_polynomial_relation]
    exact Submodule.subset_span ⟨a, rfl⟩
  · simp only [Function.comp_apply, hu, mul_div_cancel_right₀ _ hD]
    exact (hw (lift_period_matrix a)).mono (hG.iterate_le_size_add_mul (by omega) le_rfl)

end ApproximateRootTranslations

end w_arith.scalar_extension_condition_1
