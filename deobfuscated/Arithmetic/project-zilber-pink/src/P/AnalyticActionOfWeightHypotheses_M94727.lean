import P.UniformMatrixEstimateOfArithmetic_M65202
import P.ExistsComputableThetaLevel_M80572

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticMatrix.exponential_coordinate_list
open Matrix Complex finite_scale_index Filter Topology PeriodDomainRepresentation ArithmeticMatrix.L
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open is_admissible_matrix (co exists_nonzero_twisted_power_sum is_semisimple_ad_of_commuting theta_coordinate_value_pow_four_transform)
open is_admissible_matrix.holds_for_admissible_forms (coordinate_locus coe_div_eq_coeff_div)
variable {n g r M : ℕ} {B : PeriodDomainRepresentation g} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {𝔲 : is_admissible_matrix.Sub r}
theorem _root_.AlgebraicPolynomials.analytic_action_of_weight_hypotheses {infinite_place_bounds_1 : ℕ} (lb : AlgebraicPolynomials.ArithmeticCompatibility infinite_place_bounds_1) (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (analytic_action_of_algebraic_data : AnalyticActionHypotheses) (d : form_zero_locus_characterization) (t : hypersurface_action_compatibility) (lc : analytic_polynomial_condition_11) (local_congruence_of_intertwining : AlgebraicPolynomials.arithmetic_degree_compatibility infinite_place_bounds_1) (period_lattice_transform : AlgebraicPolynomials.arithmetic_height_compatibility infinite_place_bounds_1) (al : AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 infinite_place_bounds_1) (mollify_support_and_fderiv : local_conjugate_weight_compatibility) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13)
    (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (exi_145 : intermediate_field_polynomial_condition_5) (fx : intermediate_field_valuation_condition_20) (im : polynomial_relation_condition_15) : AlgebraicPolynomials.archimedean_polynomial_condition infinite_place_bounds_1 := fun g => differentiable_function_integral_estimate.arithmetic_index_condition.mono (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (lb.good g) (local_congruence_of_intertwining g))
      (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (period_lattice_transform g) (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (al g) (AlgebraicPolynomials.uniform_matrix_estimate_of_arithmetic lb a d period_lattice_transform al g)))) fun M M0 ⟨⟨⟨c, h_arg_1246, g_of_lefschetz_and_symmetric_operators⟩, local_congruence_of_intertwining⟩, period_lattice_transform, al, a0⟩ r 𝔲 𝒟 lie_word_functional_list B κ _ θ h_arg_1630 b
        n D μ₀ e Γ h₀ gp W cl => by
  have combine_algebra_blocks := a.b.adm_100 g r M c h_arg_1246 g_of_lefschetz_and_symmetric_operators
  obtain ⟨-, local_congruence_of_intertwining⟩ := local_congruence_of_intertwining r 𝔲 𝒟 lie_word_functional_list B κ θ h_arg_1630 b
  obtain ⟨⟨𝒯, dyadic_quadratic_valuation_bound⟩, period_lattice_transform, -⟩ := period_lattice_transform r 𝔲 𝒟 lie_word_functional_list B κ θ h_arg_1630 b
  have top : exists_uniform_specialization_bounds D μ₀ ⊤ = prime_quotient_substitution_relations D μ₀ := Set.ext fun μ => and_iff_left (finite_scale_index.L.mem_rat_span_iff_forall_linear.2 fun _ => trivial)
  obtain ⟨ad, un, weighted_idempotent_presentation⟩ := (mollify_support_and_fderiv n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have galois_valuation_estimate : lie_subspace_compatible (e.root_system_element ⊤) (e.σ μ₀) := ⟨ad.1.exists_spanning_field_generators a.l, finite_scale_index.L.lie_compatible_of_small_range ad.2⟩
  obtain ⟨G, Φ, π, exists_congruent_lift_of_small_coordinates⟩ := exists_iterate_stable_prime_subset a y d t lc analytic_action_of_algebraic_data.deriv_eq_sub_base_value M0 lie_word_functional_list galois_valuation_estimate
  obtain ⟨⟨T₁, s₁, z₁⟩, -⟩ := (al r 𝔲 𝒟 lie_word_functional_list B κ θ h_arg_1630 b _ _ galois_valuation_estimate (un le_top)).1
  have sum_mul_map_sub_sum := (a0 r 𝔲 𝒟 lie_word_functional_list B κ θ h_arg_1630 b _ _ galois_valuation_estimate).1
  rw [weighted_idempotent_presentation, top] at exists_congruent_lift_of_small_coordinates z₁ sum_mul_map_sub_sum
  have X := fun μ m => exists_congruent_lift_of_small_coordinates.im.2 ⟨μ, m, rfl⟩
  have st := (((zero_free_polydisc_iff_ring_bifiltration n D μ₀ h₀ Γ gp.1).1 W).1 cl).2
  obtain ⟨T, s, w⟩ := cl
  have wd : W ⊆ prime_quotient_substitution_relations D μ₀ := fun μ m => (w.le m).1
  have p1 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, z ∈ mem_of_iterate_smul_relation M {x} → HomogeneousEliminationData (exists_generators_with_coordinate_ratios 𝒟.θ θ x) (exists_generators_with_coordinate_ratios 𝒟.θ θ z) := fun x m z m' i => (local_congruence_of_intertwining x m z m').2
    (orbit_locus_mono (W' := analytic_sequence_of_auxiliary_hypotheses _ x) (Set.singleton_subset_iff.2 ⟨is_admissible_matrix.mem_analytic_sequence_of_transform _ m.1, image_mem_iff_of_transform m, by simp⟩) i)
  have p2 : ∀ μ ∈ W, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, HomogeneousEliminationData (exists_generators_with_coordinate_ratios 𝒟.θ θ (e.σ μ)) (exists_generators_with_coordinate_ratios 𝒟.θ θ (e.σ μ')) → μ' ∈ W := fun μ m μ' m' i =>
    st.le ⟨μ, m, (gp.2.2 μ (wd m) μ' m').2.1 ((local_congruence_of_intertwining _ (X μ (wd m)) _ (X μ' m')).1 i)⟩
  let V := {z ∈ B.X r | ∃ μ ∈ W, HomogeneousEliminationData (exists_generators_with_coordinate_ratios 𝒟.θ θ (e.σ μ)) (exists_generators_with_coordinate_ratios 𝒟.θ θ z)}
  have projection_eq_of_bracket_eq_zero : ∀ z ∈ V, ∃ μ ∈ W, z ∈ mem_of_iterate_smul_relation M {e.σ μ} := fun z ⟨m, μ, i, j⟩ => by
    obtain ⟨γ, u, δ, v, _, ⟨μ', m', rfl⟩, k⟩ := z₁.ge ⟨m, fun f k => (is_admissible_matrix.vanishes_iff_of_homogeneous_elimination (s₁ k) j).2 ((z₁.le (mem_orbit_closure_of_mem ⟨μ, wd i, rfl⟩)).2 f k)⟩
    exact ⟨μ', p2 μ i μ' m' (homogeneous_elimination_trans_3 j (projective_equivalence_symm (p1 _ (X μ' m') z m ⟨γ, u, δ, v, _, rfl, k⟩))), γ, u, δ, v, _, rfl, k⟩
  suffices h : ∀ z ∈ B.X r, (∀ f ∈ {f ∈ exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (co M) θ) | ∀ z ∈ V, f z = 0}, f z = 0) → z ∈ V by
    obtain ⟨T', s', w'⟩ := ((period_lattice_transform ⊤).1 V).2 ⟨⟨_, fun _ m => m.1, Set.ext fun z => ⟨fun m => ⟨m.1, fun f i => i.2 z m⟩, fun m => h z m.1 m.2⟩⟩,
      fun x ⟨m, μ, i, j⟩ z k => ⟨mem_of_auxiliary_hypotheses k, μ, i, homogeneous_elimination_trans_3 j ((local_congruence_of_intertwining x m z (mem_of_auxiliary_hypotheses k)).2 (mem_orbit_closure_of_mem k))⟩⟩
    refine ⟨(· ∘ e.σ) '' T', Set.image_subset_iff.2 fun f m => ?_, Set.ext fun μ => ⟨fun m => ⟨wd m, Set.forall_mem_image.2
      (w'.le ⟨X μ (wd m), μ, m, 1, one_ne_zero, (one_smul _ _).symm⟩).2⟩, fun m => ?_⟩⟩
    · obtain ⟨k, P, i, -, rfl⟩ := s' m
      exact ⟨k, P, i, fun _ => trivial, rfl⟩
    · obtain ⟨-, μ', i, j⟩ := w'.ge ⟨X μ m.1, Set.forall_mem_image.1 m.2⟩
      exact p2 μ' i μ m.1 j
  intro z m h
  obtain ⟨T₀, s₀, z₀⟩ := sum_mul_map_sub_sum.1
  obtain ⟨γ, u, δ, v, _, ⟨p, m', rfl⟩, k⟩ := z₀.ge ⟨m, fun f i => h f ⟨s₀ i, fun z j => let ⟨μ, k, l⟩ := projection_eq_of_bracket_eq_zero z j
    (z₀.le (orbit_locus_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (wd k))) l)).2 f i⟩⟩
  replace k : z ∈ mem_of_iterate_smul_relation M {e.σ p} := ⟨γ, u, δ, v, _, rfl, k⟩
  refine ⟨m, p, w.ge ⟨m', fun F h_loc_19442 => ?_⟩, p1 _ (X p m') z m k⟩
  obtain ⟨j, S', f, f1, f2⟩ := s h_loc_19442
  obtain ⟨c₀, 𝒰, c0, chart_linear_comp_eq_transition, un⟩ := eventually_norm_sub_fderiv_le_second_variable a y analytic_action_of_algebraic_data M0 g_of_lefschetz_and_symmetric_operators b dyadic_quadratic_valuation_bound (X p m')
  obtain ⟨U, o⟩ := un _ G Φ π exists_congruent_lift_of_small_coordinates sum_mul_map_sub_sum
  obtain ⟨φ, g1, -, g2, lift_compatibility_of_intertwining⟩ := exists_scaled_comparison_maps a weighted_projectors_mul_inverse exi_145 fx im h₀ e gp le_rfl y.lv combine_algebra_blocks b (fun χ m => (f1 χ m).1) c₀
  replace g1 : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, e.σ μ ∈ coordinate_locus (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) 𝒰 → (φ (e.σ μ) = 0 ↔ F μ = 0) ∧ ∃ v ∈ U.Ω, Φ v = e.σ μ := fun μ m i =>
    let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
    let ⟨v, l', l''⟩ := exists_congruent_lift_of_small_coordinates.im.1.ge ⟨μ, m, rfl⟩
    ⟨(g1 μ _ l (Finset.prod_ne_zero_iff.1 i.2 _ c0)).trans (f2 μ _ l).symm, v, o.om.ge ⟨l', l''.symm.subst (motive := (· ∈ _)) i⟩, l''⟩
  replace g2 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ (Φ v') = φ (Φ v) := fun v m v' m' i => by
    obtain ⟨μ, l, e1⟩ := exists_congruent_lift_of_small_coordinates.im.1.le ⟨v, (o.om.le m).1, rfl⟩
    obtain ⟨μ', l', e2⟩ := exists_congruent_lift_of_small_coordinates.im.1.le ⟨v', (o.om.le m').1, rfl⟩
    obtain ⟨γ, u, s, s0, rfl⟩ := (gp.2.2 μ l μ' l').1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : s = 0 := S.eq_zero_of_dual_vanishes fun φ => (Submodule.mem_bot ℚ).1 (finite_scale_index.L.mem_rat_span_iff_forall_linear.1 s0 φ)
    rw [← e1, ← e2, finite_scale_index.L.ad_zero_2, add_zero, mul_one, g2 γ u μ l]
  obtain ⟨h1, v, m₁, e1⟩ := g1 p m' chart_linear_comp_eq_transition
  obtain ⟨P, zc⟩ := o.analytic_coordinates_of_injective_deriv ⟨v, m₁⟩
  obtain ⟨lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := lift_compatibility_of_intertwining _ G Φ π 𝒰 U subset_rfl exists_congruent_lift_of_small_coordinates c0 o
  obtain ⟨U', -, u1, mem_subfield_of_algebraic_sequence, P', -, triple_sub_one_mul_eq_zero⟩ := holds_after_finite_extension.P.exists_pullback_graph_subgroup a.G.f.siegel_differential_condition G _ U P U.Γ _ zc o.conn le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance)
    lift_compatibility_of_intertwining (fun γ u v m => g2 v m _ (U.der_100 γ u v m).1 (U.der_100 γ u v m).2.symm) level_subgroup_of_matrix_and_polynomial
  rw [u1, mem_subfield_of_algebraic_sequence] at triple_sub_one_mul_eq_zero
  obtain ⟨v', m₂, e2⟩ := (Set.ext_iff.1 triple_sub_one_mul_eq_zero fun o => Option.elim o 0 (U.x v)).1 <| MvPolynomial.mem_zeroLocus_iff.2 fun R i => by_contra fun c => by
    have ev : ∀ x, MvPolynomial.eval x (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R) =
        MvPolynomial.eval (fun o => Option.elim o 0 x) R := fun x => (is_admissible_matrix.eval_bind_2 _ _ _).trans (congrArg (MvPolynomial.eval · R)
          (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
    obtain ⟨f, l, l'⟩ := (is_admissible_matrix.holds_for_admissible_forms.analytic_differential_condition_holds_7 _ _ (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) 𝒰 c₀ c0).1
      (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R)
    simp only [ev] at l'
    refine (l' _ (X p m')).2 ⟨chart_linear_comp_eq_transition, by rw [← e1, ← show U.x v = coe_div_eq_coeff_div _ _ _ (Φ v) from congrFun o.x v]; exact c⟩
      ((is_admissible_matrix.vanishes_iff_of_homogeneous_elimination l (exists_homogeneous_elimination_1 y combine_algebra_blocks b (X p m') k).1).1 (h f ⟨l, fun z j => ?_⟩))
    obtain ⟨μ, j, j'⟩ := projection_eq_of_bracket_eq_zero z j
    refine (is_admissible_matrix.vanishes_iff_of_homogeneous_elimination l (exists_homogeneous_elimination_1 y combine_algebra_blocks b (X μ (wd j)) j').1).2 (by_contra fun c => ?_)
    obtain ⟨c, c'⟩ := (l' _ (X μ (wd j))).1 c
    obtain ⟨h2, v', m₂, e2⟩ := g1 μ (wd j) c
    exact c' (MvPolynomial.mem_zeroLocus_iff.1 ((Set.ext_iff.1 triple_sub_one_mul_eq_zero _).2 ⟨v', m₂, congrArg₂ (fun a b o => Option.elim o a b)
      ((congrArg φ e2).trans (h2.2 ((w.le j).2 F h_loc_19442))) ((congrFun o.x v').trans (congrArg _ e2))⟩) R i)
  exact h1.1 (((congrArg φ e1).symm.trans (g2 v' m₂ v m₁ (funext fun j => congrFun e2 (some j)))).trans (congrFun e2 none))
end ArithmeticMatrix.exponential_coordinate_list
end
