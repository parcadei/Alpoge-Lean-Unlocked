import P.PairedRepresentationBounds_M00384
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
variable {g g' : ℕ}

theorem chart_valuation_estimate_map {a : HasComplexityBound g} (ha : a.projective_chart_valuation_estimate) {f : invariant_forms_submodule g → invariant_forms_submodule g'} (hf : AnalyticOnNhd ℂ f (weight_submonoid g))
    (hm : Set.MapsTo f (weight_submonoid g) (weight_submonoid g')) : (a.map f).projective_chart_valuation_estimate :=
  ⟨ha.1, hf.comp ha.2.1 ha.2.2, hm.comp ha.2.2⟩

theorem arithmetic_hypotheses_map_1 {k : ℕ} {a b : HasComplexityBound g} (h : ArithmeticHypotheses SplitLieQuotient k a b) {f : invariant_forms_submodule g → invariant_forms_submodule g'} (hf : AnalyticOnNhd ℂ f (weight_submonoid g))
    (hm : Set.MapsTo f (weight_submonoid g) (weight_submonoid g')) : ArithmeticHypotheses SplitLieQuotient k (a.map f) (b.map f) := by
  obtain ⟨x, rfl, rfl, hx⟩ := h
  refine ⟨fun i => (x i).map f, rfl, rfl, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx i hi
  exact ⟨chart_valuation_estimate_map h1 hf hm, chart_valuation_estimate_map h2 hf hm, h3, h4, fun t ht => congrArg f (h5 ht)⟩

theorem split_quotient_of_eq_on_ball_1 {a b : HasComplexityBound g} (ha : a.projective_chart_valuation_estimate) (hc : b.c = a.c) (hR : b.R = a.R) (h : Set.EqOn a.β b.β (ball a.c a.R)) :
    SplitLieQuotient a b := by
  have := ha.1
  refine ⟨ha, ⟨hR ▸ ha.1, ?_, ?_⟩, ?_, ?_, h.mono Set.inter_subset_left⟩
  · rw [hc, hR]
    exact ha.2.1.congr isOpen_ball h
  · rw [hc, hR]
    exact ha.2.2.congr h
  · rw [hc, hR, sub_self, norm_zero, min_self]
    positivity
  · rw [hc, hR, sub_self, sub_self, abs_zero, norm_zero]

theorem exi_103 : analytic_matrix_of_differential_hypotheses := by
  intro deriv_eq_sub_base_value tensor_valuation_bound specializes_of_normalized_monomials polynomial_differentiation valuation_aeval_eq_one_map g k a ha
  obtain ⟨C, -, hE⟩ := valuation_aeval_eq_one_map g
  have hs : ∀ b : HasComplexityBound g, b.projective_chart_valuation_estimate → sym (b.β b.c) ∈ exi_130 g := fun b hb => hb.2.2 (mem_ball_self hb.1)
  have two : ∀ b b' : HasComplexityBound g, SplitLieQuotient b b' → Eqv 2 (sym (b.β b.c)) (sym (b'.β b'.c)) := by
    rintro b b' ⟨h1, h2, h3, -, h5⟩
    have hR := h1.1
    have abv_100 : ‖b'.c - b.c‖ ≤ b.R / 10 := by
      rw [norm_sub_rev]
      exact h3.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h7 : b'.c ∈ ball b.c b.R := by
      rw [mem_ball, dist_eq_norm]
      linarith
    have h_loc_9582 := polynomial_differentiation g b h1 _ h7
    rw [h5 ⟨h7, mem_ball_self h2.1⟩] at h_loc_9582
    have h_loc_102 := norm_nonneg (b'.c - b.c)
    refine (((hE _ (hs b h1)).2.2.2 _ (hs b' h2)).2 _ ?_ h_loc_9582).2.1 2 ?_
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith
  refine ⟨fun b hb => ?_, fun b => split_quotient_of_eq_on_ball_1 ha, fun G _ ρ A m γ hA ⟨L, hL, h_loc_14464, hγ⟩ => ?_⟩
  · have key : b.projective_chart_valuation_estimate ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) := by
      obtain ⟨x, rfl, rfl, hx⟩ := hb
      induction k with
      | zero => exact ⟨ha, by simpa using (hE _ (hs _ ha)).2.2.1⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := ih fun i hi => hx i (by omega)
        have h3 := hx k (by omega)
        refine ⟨h3.2.1, ?_⟩
        rw [pow_succ]
        exact (((hE _ (hs _ ha)).2.2.2 _ (hs _ h1)).2 _ (one_le_pow₀ one_le_two) h2).2.2.1 2 _ zero_le_two
          (two _ _ h3)
    exact ⟨key.1, key.2, fun g' f hf hm => ⟨chart_valuation_estimate_map ha hf hm, arithmetic_hypotheses_map_1 hb hf hm⟩⟩
  have han : ∀ δ : GermExpressionBound g, AnalyticOnNhd ℂ (act_on_analytic_coordinates δ) (weight_submonoid g) := fun δ => ((tensor_valuation_bound g).2.2 δ).1
  have hmp : ∀ δ : GermExpressionBound g, Set.MapsTo (act_on_analytic_coordinates δ) (weight_submonoid g) (weight_submonoid g) := fun δ v wed_100 => ((deriv_eq_sub_base_value g).2.2.2 δ v wed_100).2.1
  have one : ∀ b b' : HasComplexityBound g, SplitLieQuotient b b' → ArithmeticHypotheses SplitLieQuotient 1 b b' := fun b b' => (specializes_of_normalized_monomials _ _ SplitLieQuotient (SplitLieQuotient (g := g)) 0 0 b b' b).2.2.2.1.1
  have cat : ∀ (i j : ℕ) (b b' b'' : HasComplexityBound g), ArithmeticHypotheses SplitLieQuotient i b b' → ArithmeticHypotheses SplitLieQuotient j b' b'' → ArithmeticHypotheses SplitLieQuotient (i + j) b b'' :=
    fun i j b b' b'' => (specializes_of_normalized_monomials _ _ SplitLieQuotient (SplitLieQuotient (g := g)) i j b b' b'').2.1
  have key : ArithmeticHypotheses SplitLieQuotient (L.length * (k + 1) + 1) a (a.map (act_on_analytic_coordinates (ρ L.prod))) := by
    clear hL hγ
    induction L with
    | nil =>
      simp only [List.length_nil, zero_mul, zero_add, List.prod_nil, map_one]
      exact one _ _ (split_quotient_of_eq_on_ball_1 ha rfl rfl fun t ht => ((deriv_eq_sub_base_value g).2.2.1 _ (ha.2.2 ht)).symm)
    | cons δ L ih =>
      have h1 := arithmetic_hypotheses_map_1 (ih fun x hx => h_loc_14464 x (List.mem_cons_of_mem _ hx)) (han (ρ δ)) (hmp _)
      have h2 : SplitLieQuotient ((a.map (act_on_analytic_coordinates (ρ L.prod))).map (act_on_analytic_coordinates (ρ δ))) (a.map (act_on_analytic_coordinates (ρ δ * ρ L.prod))) :=
        split_quotient_of_eq_on_ball_1 (chart_valuation_estimate_map (chart_valuation_estimate_map ha (han _) (hmp _)) (han _) (hmp _)) rfl rfl fun t ht =>
          (((deriv_eq_sub_base_value g).2.2.2 _ _ (ha.2.2 ht)).2.2.2 _).symm
      have h3 := cat _ _ _ _ _ (cat _ _ _ _ _ (hA δ (h_loc_14464 δ List.mem_cons_self)) h1) (one _ _ h2)
      rw [List.prod_cons, map_mul, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact (specializes_of_normalized_monomials _ _ SplitLieQuotient (SplitLieQuotient (g := g)) _ _ a _ a).1 (by gcongr)
    (split_quotient_of_eq_on_ball_1 (chart_valuation_estimate_map ha (han _) (hmp _)) rfl rfl fun _ _ => rfl) key

end SiegelGeometry.weighted_degree_sequence_condition
