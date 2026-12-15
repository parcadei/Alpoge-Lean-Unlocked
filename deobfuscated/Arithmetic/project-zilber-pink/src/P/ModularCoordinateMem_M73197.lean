import P.IsIntegralOfPrimeLocalTests_M63304
import P.ExistsVectorOfSmallRange_M20970
import P.ValuationExtensionCondition_M48103
import P.EventuallyNeOfInjectiveFderiv_M42011

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.J
open finite_scale_index ArithmeticMatrix.L PeriodDomainRepresentation SiegelGeometry.F Module Matrix Metric Filter Topology MvPolynomial
open SiegelGeometry (HomogeneousEliminationData DifferentiablePointGerm complex_family_growth WittCoordinateLift)
open is_admissible_matrix (ThresholdIndexedPath.mono ThresholdIndexedPath.eve_100 bounded_doubled_coordinates)
open is_admissible_matrix.N (analytic_at_cone_coordinates analytic_on_nhd_unit_eval mem_unit_ball_iff exi_100 differentiable_point_germ_restrict eventually_ne_of_injective_fderiv differentiable_germ_monomial_map closed_subset)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} {x : ℂ → B.P r} {l k : B.L r} {p z : B.P r}

theorem chart_injective_on_domain (x₀ : LieHeightHypotheses) (h : p ∈ B.X r) (h' : z ∈ B.X r) (e : smooth_transition_chain_rule p = smooth_transition_chain_rule z) : p = z := by
  have c := ((x₀.ch B.D).1 _ N.AnalyticPolynomialMaps.frame_residual).2
  have u := (x₀.aut B.D).2.2 _ N.AnalyticPolynomialMaps.frame_residual
  have e' : B.D.co B.D.y₀ p.2 = B.D.co B.D.y₀ z.2 := funext fun i => congrFun e (.inr i)
  exact Prod.ext (Matrix.ext fun i j => congrFun e (.inl (i, j)))
    ((u.2.2.2 _ _ ((x₀.aut B.D).1 _ (u.2.1 _ (c _ h'.2).1)) (c _ h'.2).2.1).1 _ (e' ▸ (c _ h.2).2.1))
theorem differentiable_germ_transition (h : PowerSeriesIntegralModel x) : DifferentiablePointGerm fun t => smooth_transition_chain_rule (x t) := Sum.rec h.1.1 h.2.1
theorem modular_coordinate_mem (h : PowerSeriesIntegralModel x) : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h.1.2 t m, h.2.2.1 t m⟩
theorem differentiable_theta_germ (h : PowerSeriesIntegralModel x) {κ : Type} [Fintype κ] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {𝒯} (b : B.D.Base M θ 𝒯) : DifferentiablePointGerm fun t => θ (x t).2 := fun i =>
  let ⟨_, u, v⟩ := (b.integral_of_derivation_valuation_bounds i).1
  (u.comp (differentiableOn_pi.2 h.2.1) fun t m => ⟨_, h.2.2.1 t m, rfl⟩).congr fun t m => v _ (h.2.2.1 t m)
theorem exists_local_witt_lift (x₀ : LieHeightHypotheses) (exi_119 : relation_witness_polynomial_condition) (h : PowerSeriesIntegralModel x) {P : B.P r → Prop} (hP : ∀ᶠ t in 𝓝 0, P (x t)) : ∃ x' : ℂ → B.P r, PowerSeriesIntegralModel x' ∧
    x 0 = x' 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, P (x' t)) ∧ (∀ n, complex_family_growth n (fun t => smooth_transition_chain_rule (x t)) → complex_family_growth n fun t => smooth_transition_chain_rule (x' t)) ∧
      ∀ l p, lie_subspace_compatible l p → (∀ t ∈ ball (0 : ℂ) 1, x' t ∈ analytic_sequence_of_auxiliary_hypotheses l p) → ∀ t ∈ ball (0 : ℂ) 1, x t ∈ analytic_sequence_of_auxiliary_hypotheses l p := by
  obtain ⟨ρ, r1, r2⟩ := exi_100 hP
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  refine ⟨fun t => x (ρ * t), ⟨⟨differentiable_point_germ_restrict h.1.1 fun t h => (r1 t h).2, fun t a => h.1.2 _ (r1 t a).2⟩, differentiable_point_germ_restrict h.2.1 fun t h => (r1 t h).2,
    fun t a => h.2.2.1 _ (r1 t a).2, ?_⟩, by simp, fun t a => (r1 t a).1,
    fun a b j => (b j).imp fun P c => ⟨c.1, fun t ht => c.2 _ (r1 t ht).2⟩, fun l p a b t m => ?_⟩
  · by_contra! a
    obtain ⟨t, t1, t2⟩ := h.2.2.2
    exact t2 (chart_injective_on_domain x₀ (modular_coordinate_mem h t t1) (modular_coordinate_mem h 0 z0) (funext fun i => (analytic_at_cone_coordinates (differentiable_germ_transition h) i).eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ => smooth_transition_chain_rule (x 0) i) analyticOnNhd_const (convex_ball _ _).isPreconnected z0
      ((r2 (x · = x 0) (by simpa using a)).mono fun s e => by simp only [e]) t1))
  · obtain ⟨_, rfl, e⟩ := exi_119 g r B Unit (ball 0 1) (fun w => x (w ())) {analytic_sequence_of_auxiliary_hypotheses l p} isOpen_ball
      ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos)) (analyticOnNhd_pi_iff.2 fun i => analytic_on_nhd_unit_eval (analytic_at_cone_coordinates (differentiable_germ_transition h) i))
      (Set.image_subset_iff.2 fun _ hw => modular_coordinate_mem h _ (mem_unit_ball_iff.1 hw)) (Set.countable_singleton _) (fun _ e => ⟨l, p, a, e⟩)
      ⟨0, mem_ball_self one_pos, ((continuous_apply ()).tendsto (0 : Unit → ℂ)).eventually
        (p := (x · ∈ ⋃₀ {analytic_sequence_of_auxiliary_hypotheses l p})) (by simpa using r2 (x · ∈ analytic_sequence_of_auxiliary_hypotheses l p) b)⟩
    exact e ⟨fun _ => t, mem_unit_ball_iff.2 m, rfl⟩
theorem growth_of_smooth_composition (a : EmbeddingWeightHypotheses) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (h : PowerSeriesIntegralModel x) (n : lie_subspace_compatible l (x 0)) (s : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ analytic_sequence_of_auxiliary_hypotheses l (x 0)) :
    complex_family_growth (0 + dyadic_quadratic_valuation_bound l (x 0)) fun t => smooth_transition_chain_rule (x t) := by
  obtain ⟨-, e, -, 𝒬, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_square_decomposition_of_quartic g r B l _ n
  rw [← e]
  exact N.tangent_comparison_of_differentiable_germs (S := {u | ∃ z ∈ analytic_sequence_of_auxiliary_hypotheses l (x 0), u = Sum.elim Empty.elim (smooth_transition_chain_rule z)}) a.G.f.siegel_polynomial_condition_1 (w := fun _ => Empty.elim) (·.elim)
    (differentiable_germ_transition h) (fun j => (j 0).elim) (fun t m => ⟨_, s t m, rfl⟩) fun Δ u => definable_formula_exists_arrays Δ fun P m => u _ (N.eval_polynomial_mem_section_ring N.inr_coordinates_polynomial P) (by
      rintro _ ⟨z, w, rfl⟩; exact bracket_quadratic_form_le P m z w)
theorem valuation_bound_antitone (l1 : analytic_regularity_hypothesis_3) (h : lie_subspace_compatible l p) (h' : lie_subspace_compatible k p) (s : analytic_sequence_of_auxiliary_hypotheses l p ⊆ analytic_sequence_of_auxiliary_hypotheses k p) : dyadic_quadratic_valuation_bound l p ≤ dyadic_quadratic_valuation_bound k p :=
  ((((((l1 g r B).2 l p).2 h).2.2.2 k h').2.2.2.1 s).trans_eq (by rw [inf_comm])).trans ((((l1 g r B).2 k p).2 h').2.2.2 l h).2.2.1
theorem auxiliary_sets_monotone (h : l ≤ k) : analytic_sequence_of_auxiliary_hypotheses l p ⊆ analytic_sequence_of_auxiliary_hypotheses k p := fun _ u => ⟨is_admissible_matrix.auxiliary_set_mono h.1 _ u.1, auxiliary_set_mono h.2 u.2⟩
theorem intersection_dimension_formula (a : EmbeddingWeightHypotheses) (auxiliary_polynomial_substitution_1 : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) (h : lie_subspace_compatible l p) : lie_subspace_compatible (bounded_doubled_coordinates g 𝔲 ⊔ l.1, l.2) p ∧
    dyadic_quadratic_valuation_bound (bounded_doubled_coordinates g 𝔲 ⊔ l.1, l.2) p + is_admissible_matrix.dyadic_quadratic_valuation_bound (bounded_doubled_coordinates g 𝔲 ⊓ l.1) p.1 = dyadic_quadratic_valuation_bound l p + is_admissible_matrix.dyadic_quadratic_valuation_bound (bounded_doubled_coordinates g 𝔲) p.1 := by
  have nu := (((a.l.module_condition_1 g r).2.2 _ h.1.1).2.2.2.2.2 𝔲 auxiliary_polynomial_substitution_1).2.1
  obtain ⟨m1, dot_product_singleton_words⟩ := ((a.l.analytic_continuity_2 g r _ _ nu).2.2.2.1 _ h.1).2.2.2.2 (is_admissible_matrix.N.le_normalizer_of_rational_blocks a.l 𝔲 h.1.2.1)
  have e : exi_101 (bounded_doubled_coordinates g 𝔲 ⊔ l.1) = exi_101 l.1 := le_antisymm ((annihilator_bound_mono_2 ((sup_le_sup_right (exists_orthogonal_matrix_splitting a nu.2.1).1 _).trans
    (lie_subspace_lift_bound a h.1.2.1).le)).trans (annihilator_le_subalgebra a)) (annihilator_bound_mono_2 le_sup_right)
  have ad_cube_apply_eq_ad_apply := (lie_subspace_compatible_lift a m1).2.1
  have number_field_polynomial_data_2 := (lie_subspace_compatible_lift a h.1).2.1
  refine ⟨⟨m1, h.2⟩, ?_⟩
  rw [twice_valuation_bound_eq_lift_add_finrank a h.1.2.1, twice_valuation_bound_eq_lift_add_finrank (l := (bounded_doubled_coordinates g 𝔲 ⊔ l.1, l.2)) a m1.2.1, show affine_lie_morphism_of_torsion_fixed (B := B) (bounded_doubled_coordinates g 𝔲 ⊔ l.1, l.2) = affine_lie_morphism_of_torsion_fixed l by
    simp only [affine_lie_morphism_of_torsion_fixed, det_rename_update_eq_update_row, e]]
  rw [e] at ad_cube_apply_eq_ad_apply
  dsimp only
  omega
theorem relation_preserved_by_tensor_right {κ κ' κ₂ : Type} {u : κ → ℂ} {v : κ' → ℂ} {w : κ₂ → ℂ} {i₀ j₀} (hu : u i₀ ≠ 0) (wed_100 : v j₀ ≠ 0) (h : is_admissible_matrix.coordinate_field_relation_1 ⊥ u w) :
    is_admissible_matrix.coordinate_field_relation_1 ⊥ (fun i : κ × κ' => u i.1 * v i.2) fun i : κ₂ × κ' => w i.1 * v i.2 := fun c₀ c => by
  have m : ∀ i j : κ × κ', u i.1 * v i.2 / (u j.1 * v j.2) ∈ is_admissible_matrix.exists_bounded_conjugate_fields ⊥ fun i : κ × κ' => u i.1 * v i.2 := fun i j =>
    (le_sup_right (a := (⊥ : Subfield ℂ))) (Subfield.subset_closure ⟨j, i, rfl⟩)
  have le : is_admissible_matrix.exists_bounded_conjugate_fields ⊥ u ≤ is_admissible_matrix.exists_bounded_conjugate_fields ⊥ fun i : κ × κ' => u i.1 * v i.2 := sup_le bot_le (Subfield.closure_le.2 fun _ ⟨i, j, e⟩ => by
    rw [e, ← mul_div_mul_right _ _ wed_100]; exact m (j, j₀) (i, j₀))
  rw [mul_div_mul_comm, ← mul_div_mul_left (v c.2) _ hu]
  exact ((h c₀.1 c.1).ringHom_of_comp_eq (Subfield.inclusion le) (RingHom.id ℂ) (RingHom.injective _) rfl).mul
    (isAlgebraic_algebraMap (⟨_, m (i₀, c.2) (i₀, c₀.2)⟩ : is_admissible_matrix.exists_bounded_conjugate_fields ⊥ _))

set_option maxHeartbeats 800000 in
theorem polynomial_estimate_of_arithmetic_compatibility (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (exi_119 : relation_witness_polynomial_condition) (local_congruence_of_intertwining : arithmetic_degree_compatibility) (as : indexed_infinite_place_condition_1) (al : arithmetic_polynomial_degree_condition_2) : arithmetic_degree_bound_at_level := fun g =>
    ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (a.b.analytic_number_field_condition g) (al g)) (ThresholdIndexedPath.eve_100 (as g) (local_congruence_of_intertwining g)))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, al⟩, as, local_congruence_of_intertwining⟩ r 𝔲 D h3 B κ _ θ h_arg_14064 hb V Z x₁ hV hx hO int_109 hr => by
  obtain ⟨c₀, hc⟩ := ((a.b.adm_100 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.eval_ne_zero_iff_eventually hO.1)
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (hb.model.ne _ (hx.2.2.1 0 (mem_ball_self one_pos)))
  obtain ⟨⟨_, m⟩, -⟩ := local_congruence_of_intertwining r 𝔲 D h3 B κ θ h_arg_14064 hb
  replace al := al r 𝔲 D h3 B κ θ h_arg_14064 hb
  have c1 := is_admissible_matrix.N.differentiable_coordinate_germ a.b hx.1 M
  obtain ⟨x, hT, e0, h1, h_loc_24669, h4⟩ := exists_local_witt_lift x₀ exi_119 hx (P := fun p => ((is_admissible_matrix.co M p.1 (none, c₀) ≠ 0 ∧ is_admissible_matrix.compare_compatible_matrix_images D.α (is_admissible_matrix.co M p.1) i₀ ≠ 0) ∧
    θ p.2 j₀ ≠ 0) ∧ (∀ i, is_admissible_matrix.compare_compatible_matrix_images Z.β (is_admissible_matrix.co M p.1) i ≠ 0 ∧ is_admissible_matrix.compare_compatible_matrix_images Z.β' (is_admissible_matrix.co M p.1) i ≠ 0) ∧ p ∈ V ∧ p.1 ∈ Z.Z)
    ((((eventually_ne_of_injective_fderiv c1 hc).and (eventually_ne_of_injective_fderiv (differentiable_germ_monomial_map c1 D.α) hi)).and (eventually_ne_of_injective_fderiv (differentiable_theta_germ hx hb) hj)).and
      ((eventually_all.2 fun i => (eventually_ne_of_injective_fderiv (differentiable_germ_monomial_map c1 Z.β) (hO.2 i).1).and (eventually_ne_of_injective_fderiv (differentiable_germ_monomial_map c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) int_109)))
  have n0 : ∀ t ∈ ball (0 : ℂ) 1, exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (x t) ((none, c₀), j₀) ≠ 0 ∧ exists_generators_with_coordinate_ratios D.θ θ (x t) (i₀, j₀) ≠ 0 := fun t h =>
    ⟨mul_ne_zero (h1 t h).1.1.1 (h1 t h).1.2, mul_ne_zero (h1 t h).1.1.2 (h1 t h).1.2⟩
  obtain ⟨l, a1, a2, a3⟩ := as h3 r B κ θ h_arg_14064 hb x _ hT fun t h => (n0 t h).1
  rw [e0] at hr ⊢
  have c2 := is_admissible_matrix.N.differentiable_coordinate_germ a.b hT.1 M
  have curve_point_vanishing_of_fiber_hypotheses : DifferentiablePointGerm fun t => exists_generators_with_coordinate_ratios D.θ θ (x t) := fun i => (differentiable_germ_monomial_map c2 D.α i.1).fun_mul (differentiable_theta_germ hT hb i.2)
  replace c2 : DifferentiablePointGerm fun t => exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (x t) := fun i => (c2 i.1).fun_mul (differentiable_theta_germ hT hb i.2)
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ := is_admissible_matrix.N.analytic_coordinate_germ_bound a.G m curve_point_vanishing_of_fiber_hypotheses fun t h => ⟨modular_coordinate_mem hT t h, (n0 t h).2⟩
  have integer_ring_criterion_of_saturation : DifferentiablePointGerm fun t => exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios D.θ θ) (i₀, j₀) (x t) := fun i => (curve_point_vanishing_of_fiber_hypotheses i).fun_div (curve_point_vanishing_of_fiber_hypotheses _) fun t h => (n0 t h).2
  have curve_point_bound_of_auxiliary_bounds : DifferentiablePointGerm fun t => exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) ((none, c₀), j₀) (x t) := fun i => (c2 i).fun_div (c2 _) fun t h => (n0 t h).1
  have h_le_6298 := (a.G.f.siegel_polynomial_condition_4 _ _ _ _ _ integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds invariant_period_coefficient).2 fun j => is_admissible_matrix.N.exists_polynomial_of_pointwise_algebraicity a.k integer_ring_criterion_of_saturation (f := fun t => exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) ((none, c₀), j₀) (x t) j)
    (fun _ => curve_point_bound_of_auxiliary_bounds j) fun t ht => is_admissible_matrix.N.algebraic_over_coordinate_ratios (x := exists_generators_with_coordinate_ratios D.θ θ (x t)) (n0 t ht).2 (relation_preserved_by_tensor_right (h1 t ht).1.1.2 (h1 t ht).1.2
      (((a.b.matrix_admissibility g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.1.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2) _ j)
  have iterate_two_pow_le_ack := a3 _ _ (growth_of_smooth_composition a exists_square_decomposition_of_quartic hT a1 a2) h_le_6298
  have le_one_sub_inv_mul := a3 _ _ (h_loc_24669 _ (hr l a1 (h4 _ _ a1 a2))) h_le_6298
  have L := (l1 g r B).2
  have nm := fun p h => ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1
  have derivative_transformed_section := fun p h => (al _ p (nm p h) le_sup_right).2
  have m0 := closed_subset tez_100.1 twm_100
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := intersection_dimension_formula a D.symm a1
  obtain ⟨polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := intersection_dimension_formula a D.symm (analytic_set_eq_inter a a1 (nm _ m0)).1
  have mixed_sum_le_cube := valuation_bound_antitone l1 polynomial_bound_by_sixth_power (analytic_set_eq_inter a n1 (nm _ m0)).1 (auxiliary_sets_monotone ⟨le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right), le_rfl⟩)
  have triple_mul_le_cube := is_admissible_matrix.dyadic_bound_mono (inf_le_inf_left (bounded_doubled_coordinates g 𝔲) (inf_le_left (a := l) (b := witt_lie_lift 𝔲 (x 0))).1) (x 0).1
  refine ⟨W, tez_100, twm_100, analytic_tensor_entry V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => ?_⟩
  obtain ⟨γ, u, δ, v, z, w, e⟩ := analytic_tensor_entry _ (al _ _ n1 le_sup_left).1.1 (fun t h => mem_orbit_closure_of_mem (auxiliary_sets_monotone (l := l) (k := (bounded_doubled_coordinates g 𝔲 ⊔ l.1, l.2)) ⟨le_sup_right, le_rfl⟩ (a2 t h))) hτ
  have continuity_condition_9 := ((((L _ _).2 n1).2.2.1 z w).2.2.2 𝔲 le_sup_left)
  have h_ne_zero_678 := (congruence_preserves_membership height_bound_of_valuation_bounds l1 D.symm (is_admissible_matrix.germ_computable_of_mem a.l u) (generated_le_of_subset x₀.lv _ h3 v) (((L _ _).2 n1).2.1 w)).2.2
  have h_le_1824 := derivative_transformed_section τ (closed_subset tez_100.1 hτ)
  have h_le_14 := derivative_transformed_section _ m0
  rw [← show τ = aeval_preserves_congruence γ δ z from e] at h_ne_zero_678
  simp only [map_aeval_eq_zero_of_ker_le]
  omega
end ArithmeticMatrix.J
