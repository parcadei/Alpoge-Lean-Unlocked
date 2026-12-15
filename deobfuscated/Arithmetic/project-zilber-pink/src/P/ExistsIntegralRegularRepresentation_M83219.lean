import P.ArithmeticCompatibilityOfThreeComparis_M65788
import P.HomogeneousVanishingBound_M94583
import P.ExistsComputableThetaLevel_M80572

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.Sc
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.ZeroFreePolydisc ArithmeticMatrix.exponential_coordinate_list Set Filter Topology PeriodDomainRepresentation
open is_admissible_matrix (co)
open is_admissible_matrix.holds_for_admissible_forms (coordinate_locus coe_div_eq_coeff_div)
theorem exists_equivalent_coefficient_quotient {A κ : Type} {θ : A → κ → ℂ} (c₀ : κ) (𝒰 : Finset κ) {T T' : A} (h : SiegelGeometry.HomogeneousEliminationData (θ T) (θ T')) :
    (∏ k ∈ 𝒰, θ T k ≠ 0 → ∏ k ∈ 𝒰, θ T' k ≠ 0) ∧ coe_div_eq_coeff_div θ c₀ 𝒰 T' = coe_div_eq_coeff_div θ c₀ 𝒰 T := by
  obtain ⟨s, s0, e⟩ := h
  have p : ∏ k ∈ 𝒰, θ T' k = s ^ 𝒰.card * ∏ k ∈ 𝒰, θ T k := by simp [e, Finset.prod_mul_distrib]
  refine ⟨fun u => p ▸ mul_ne_zero (pow_ne_zero _ s0) u, funext (Option.rec ?_ fun k => ?_)⟩
  · show θ T' c₀ ^ _ / _ = θ T c₀ ^ _ / _
    rw [p, e, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
  · show θ T' k / θ T' c₀ = θ T k / θ T c₀
    rw [e]; exact mul_div_mul_left _ _ s0
variable {n g r : ℕ} {B : PeriodDomainRepresentation g} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {𝔲 : is_admissible_matrix.Sub r} {A : Set (complex_coordinate_condition n ℂ)}
theorem form_of_restricted_form {Γ k χ} {f : DifferentialGeneratingSystem D μ₀ → ℂ} (h : IsForm_1 D.box_parametrization_bot μ₀ Γ k χ f) : IsForm_1 D μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem complex_of_rooted_direction_system (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (fx : intermediate_field_valuation_condition_20) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) (e : TaggedMatrixPreservation D μ₀ r B 𝔲) : BoundedCoefficientFamily D μ₀ :=
  ⟨(weighted_projectors_mul_inverse n D μ₀ h₀).1, fun μ m => ((weighted_projectors_mul_inverse n D μ₀ h₀).2.1 μ m).1, fun μ m => (fx n D μ₀ h₀ g r B 𝔲 e μ m).2.elim fun _ u => ⟨_, u.1⟩,
    fun μ F F' u => (fx n D μ₀ h₀ g r B 𝔲 e μ u.1).1 F F' u⟩
variable (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (analytic_action_of_algebraic_data : AnalyticActionHypotheses) (d : form_zero_locus_characterization) (t : hypersurface_action_compatibility) (lc : analytic_polynomial_condition_11) (period_lattice_transform : arithmetic_height_compatibility) (al : arithmetic_polynomial_degree_condition_2) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (gp : even_theta_relations_condition_5)
  (exi_145 : intermediate_field_polynomial_condition_5) (fx : intermediate_field_valuation_condition_20) (im : polynomial_relation_condition_15)
include a y analytic_action_of_algebraic_data d t lc period_lattice_transform al weighted_projectors_mul_inverse gp exi_145 fx im
theorem exists_integral_regular_representation (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) (e : TaggedMatrixPreservation D μ₀ r B 𝔲) {l x} (galois_valuation_estimate : lie_subspace_compatible l x) (s : A ⊆ prime_quotient_substitution_relations D μ₀) (eA : analytic_sequence_of_auxiliary_hypotheses l x = e.σ '' A) :
    ∃ (Γ : _) (G : holds_after_finite_extension.TranslatedThresholdFamily) (ν : holds_after_finite_extension.invariant_forms_submodule G → _), ArithmeticAnalyticParametrization D μ₀ Γ A (arithmetic_compatibility_of_three_comparisons D μ₀) ν := by
  obtain ⟨M₀, M0, h⟩ := is_admissible_matrix.ThresholdIndexedPath.eve_100 (is_admissible_matrix.ThresholdIndexedPath.eve_100 (a.b.analytic_number_field_condition g) (gp n D μ₀ h₀ g r B 𝔲 e))
    (is_admissible_matrix.ThresholdIndexedPath.eve_100 (period_lattice_transform g) (is_admissible_matrix.ThresholdIndexedPath.eve_100 (a.b.admissible_submodule_condition_1 g) (uniform_matrix_estimate_of_arithmetic a d period_lattice_transform al g)))
  obtain ⟨M, M0, lie_word_functional_list, analytic_index_list_1⟩ : ∃ M, 0 < M ∧ 3 ∣ M ∧ M₀ ∣ M := ⟨3 * M₀, by omega, dvd_mul_right _ _, dvd_mul_left _ _⟩
  obtain ⟨⟨⟨c, h_arg_1246, g_of_lefschetz_and_symmetric_operators⟩, Γ, gp⟩, period_lattice_transform, mu, a0⟩ := h M M0 analytic_index_list_1
  obtain ⟨𝒟⟩ := mu r 𝔲 e.auxiliary_polynomial_substitution_1.1
  obtain ⟨κ, θ, h_arg_1630, b⟩ := y.base B.D M M0 lie_word_functional_list
  have combine_algebra_blocks := a.b.adm_100 g r M c h_arg_1246 g_of_lefschetz_and_symmetric_operators
  obtain ⟨⟨𝒯, dyadic_quadratic_valuation_bound⟩, -⟩ := period_lattice_transform r 𝔲 𝒟 lie_word_functional_list B _ θ h_arg_1630 b
  obtain ⟨G, Φ, π, exists_congruent_lift_of_small_coordinates⟩ := exists_iterate_stable_prime_subset a y d t lc analytic_action_of_algebraic_data.deriv_eq_sub_base_value M0 lie_word_functional_list galois_valuation_estimate
  have sum_mul_map_sub_sum := (a0 r 𝔲 𝒟 lie_word_functional_list B _ θ h_arg_1630 b _ _ galois_valuation_estimate).1
  rw [eA] at exists_congruent_lift_of_small_coordinates sum_mul_map_sub_sum
  obtain ⟨ι, i⟩ : ∃ ι : B.P r → complex_coordinate_condition n ℂ, ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ι (e.σ μ) = μ :=
    let ⟨l, _, i⟩ := im n D μ₀ h₀ g r B 𝔲 e; ⟨fun z => l (is_admissible_matrix.transfer_invariant_valuation_predicate z.1, block_mem_lie_algebra_iff z.2), fun μ m => (i μ m).1.symm⟩
  have X : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  have n1 : ∀ v ∈ G.X, ι (Φ v) ∈ A ∧ e.σ (ι (Φ v)) = Φ v := fun v m => by
    obtain ⟨μ, u, w⟩ := exists_congruent_lift_of_small_coordinates.im.1.le ⟨v, m, rfl⟩
    rw [← w, i μ (s u)]; exact ⟨u, rfl⟩
  have def_101 := fun μ m μ' m' => (gp.2.2 μ m μ' m').1.trans equiv_iff_exists_matrix
  have c1 : ∀ M k, (fun μ => co M (e.σ μ).1 k) ∈ arithmetic_compatibility_of_three_comparisons D μ₀ := fun M k =>
    let ⟨_, f, u, v⟩ := matrix_index_condition.exists_lifted_coefficient_form weighted_projectors_mul_inverse h₀ e a y M k; ⟨f, holomorphic_form_mem u, v⟩
  have c2 : ∀ φ ∈ B.D.affine_pullback_mem, (fun μ => φ (e.σ μ).2) ∈ arithmetic_compatibility_of_three_comparisons D μ₀ := fun φ h =>
    let ⟨f, u, v⟩ := matrix_index_condition.exists_lifted_theta_form weighted_projectors_mul_inverse h₀ e a y h; ⟨f, holomorphic_form_mem u, v⟩
  have curve_point_vanishing_of_fiber_hypotheses : ∀ k, (fun μ => exists_generators_with_coordinate_ratios (co M) θ (e.σ μ) k) ∈ arithmetic_compatibility_of_three_comparisons D μ₀ := fun k => mul_mem (c1 M k.1) (c2 _ (b.integral_of_derivation_valuation_bounds k.2))
  refine ⟨Γ, G, fun v => ι (Φ v), gp.1, ⟨exists_congruent_lift_of_small_coordinates.maps_ball_of_dense_sphere, Subset.antisymm (image_subset_iff.2 fun v m => (n1 v m).1) fun p u =>
    let ⟨v, m, w⟩ := exists_congruent_lift_of_small_coordinates.im.1.ge ⟨p, u, rfl⟩; ⟨v, m, (congrArg ι w).trans (i p (s u))⟩, s⟩, fun F u v m => ?_, fun q m u => ?_, fun p u => ?_⟩
  · obtain ⟨L, f1, f2⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ (s (n1 v m).1)).2
    have ana_103 : AnalyticAt ℂ (fun w i j => MvPolynomial.eval (smooth_transition_chain_rule (Φ w)) (L i j)) v := analyticAt_pi_iff.2 fun _ =>
      analyticAt_pi_iff.2 fun _ => is_admissible_matrix.holds_for_admissible_forms.P.analytic_at_mv_polynomial_eval_of_coords (exists_congruent_lift_of_small_coordinates.ana_103 v m).1 _
    rw [(n1 v m).2] at f1
    refine analytic_at_lifted_basis u ana_103 (((G.op.eventually_mem m).and (full_rank_is_open ana_103.continuousAt f1.2.2)).mono fun w z => ⟨s (n1 w z.1).1, ?_, z.2⟩)
    have := f2 _ (s (n1 w z.1).1)
    rw [(n1 w z.1).2] at this
    exact this
  · obtain ⟨_, ⟨k, P, -, -, rfl⟩, f2, map_ring_bifiltration_exp_mul_exp⟩ := (differential_continuity_condition.ControlledDifferentialFactorization.saturation_of_divisor_data.1 sum_mul_map_sub_sum.1).2 _ (X q m) fun ⟨β, u1, δ, mem_subfield_of_algebraic_sequence, _, ⟨p, w, rfl⟩, z⟩ =>
      let ⟨γ, v, z⟩ := (def_101 p (s w) q m).1 ⟨β, u1, δ, mem_subfield_of_algebraic_sequence, _, rfl, z⟩; u ⟨γ, v, p, w, z⟩
    exact ⟨_, eval_mem_weight_filtration curve_point_vanishing_of_fiber_hypotheses P, f2, fun p' ⟨γ, v, p, w, z⟩ => map_ring_bifiltration_exp_mul_exp _ (orbit_locus_mono (singleton_subset_iff.2 (mem_image_of_mem _ w))
      ((def_101 p (s w) p' (z ▸ arithmetic_subgroup_preserves_orbit gp.1 v (s w))).2 ⟨γ, v, z⟩))⟩
  obtain ⟨c₀, 𝒰, c0, chart_linear_comp_eq_transition, un⟩ := eventually_norm_sub_fderiv_le_second_variable a y analytic_action_of_algebraic_data M0 g_of_lefschetz_and_symmetric_operators b dyadic_quadratic_valuation_bound (X p (s u))
  obtain ⟨U, o⟩ := un _ G Φ π exists_congruent_lift_of_small_coordinates sum_mul_map_sub_sum
  have integer_ring_criterion_of_saturation : (fun μ => ∏ k ∈ 𝒰, exists_generators_with_coordinate_ratios (co M) θ (e.σ μ) k) ∈ arithmetic_compatibility_of_three_comparisons D μ₀ := by
    have := prod_mem (S := arithmetic_compatibility_of_three_comparisons D μ₀) fun k (_ : k ∈ 𝒰) => curve_point_vanishing_of_fiber_hypotheses k
    rwa [Finset.prod_fn] at this
  obtain ⟨O, eva_101⟩ : ∃ O, O = {μ ∈ prime_quotient_substitution_relations D μ₀ | ∏ k ∈ 𝒰, exists_generators_with_coordinate_ratios (co M) θ (e.σ μ) k ≠ 0} := ⟨_, rfl⟩
  have curve_point_bound_of_auxiliary_bounds : ∀ μ ∈ O, exists_generators_with_coordinate_ratios (co M) θ (e.σ μ) c₀ ≠ 0 := fun μ m => Finset.prod_ne_zero_iff.1 (eva_101.le m).2 _ c0
  have power_growth_estimate_of_le_pow := fun v (m : v ∈ U.Ω) => n1 v (o.om.le m).1
  refine ⟨_, _, U, O, fun μ => coe_div_eq_coeff_div (exists_generators_with_coordinate_ratios (co M) θ) c₀ 𝒰 (e.σ μ), eva_101.ge ⟨s u, chart_linear_comp_eq_transition.2⟩, ⟨_, integer_ring_criterion_of_saturation, eva_101⟩, ⟨o.analytic_coordinates_of_injective_deriv, o.conn, o.om.trans
    (Set.ext fun v => and_congr_right fun m => ?_)⟩, ⟨fun v m => by rw [o.x, (power_growth_estimate_of_le_pow v m).2], Option.rec (local_family_congr_on (mul_mem (mem_local_family_of_mem (pow_mem (curve_point_vanishing_of_fiber_hypotheses c₀) 𝒰.card))
      (inv_mem_quotient_of_nonvanishing integer_ring_criterion_of_saturation fun μ m => (eva_101.le m).2)) fun _ _ => div_eq_mul_inv _ _) fun k => local_family_congr_on (mul_mem (mem_local_family_of_mem (curve_point_vanishing_of_fiber_hypotheses k)) (inv_mem_quotient_of_nonvanishing (curve_point_vanishing_of_fiber_hypotheses c₀) curve_point_bound_of_auxiliary_bounds))
        fun _ _ => div_eq_mul_inv _ _⟩, fun γ v μ m => ?_, fun v m v' m' z => (def_101 _ (s (power_growth_estimate_of_le_pow v m).1) _ (s (power_growth_estimate_of_le_pow v' m').1)).1 ?_,
          fun Λ le F ⟨k, S, f, f1, f2⟩ => ?_⟩
  · rw [eva_101, mem_preimage, mem_preimage, mem_sep_iff, (n1 v m).2]
    exact and_congr_left' (iff_of_true ((n1 v m).2 ▸ X _ (s (n1 v m).1)) (s (n1 v m).1))
  · have m' := arithmetic_subgroup_preserves_orbit gp.1 v (eva_101.le m).1
    have := exists_equivalent_coefficient_quotient c₀ 𝒰 (exists_homogeneous_elimination_1 y combine_algebra_blocks b (X μ (eva_101.le m).1) ((def_101 μ (eva_101.le m).1 _ m').2 ⟨γ, v, rfl⟩)).1
    exact ⟨eva_101.ge ⟨m', this.1 (eva_101.le m).2⟩, this.2⟩
  · rw [(power_growth_estimate_of_le_pow v m).2, (power_growth_estimate_of_le_pow v' m').2]; exact o.sep v m v' m' z
  have complex_of_rooted_direction_system := complex_of_rooted_direction_system weighted_projectors_mul_inverse fx h₀ e
  have map_ring_bifiltration_exp_mul_exp := fun χ m => form_of_restricted_form (D := D) (f1 χ m).1
  obtain ⟨φ, g1, ⟨q, N, i, j, σ, d1, d2⟩, g2, lift_compatibility_of_intertwining⟩ := exists_scaled_comparison_maps a weighted_projectors_mul_inverse exi_145 fx im h₀ e gp le y.lv combine_algebra_blocks b map_ring_bifiltration_exp_mul_exp c₀
  obtain ⟨ψ, p1, p2⟩ := exists_bounded_degree_map complex_of_rooted_direction_system (σ := σ) (q := q) d1 (fun μ F z => (d2 μ F z).1) map_ring_bifiltration_exp_mul_exp
  refine ⟨fun μ => φ (e.σ μ), local_family_congr_on (mul_mem (pow_mem (mem_local_family_of_mem p1) N) (mul_mem
    (pow_mem (inv_mem_quotient_of_nonvanishing (c1 M c₀.1) fun μ m => left_ne_zero_of_mul (curve_point_bound_of_auxiliary_bounds μ m)) i)
    (pow_mem (inv_mem_quotient_of_nonvanishing (c2 _ (b.integral_of_derivation_valuation_bounds c₀.2)) fun μ m => right_ne_zero_of_mul (curve_point_bound_of_auxiliary_bounds μ m)) j))) fun μ m => ?_, fun μ m => ?_, g2, fun β xl => ?_⟩
  · obtain ⟨F, z⟩ := complex_of_rooted_direction_system.ex μ (eva_101.le m).1
    exact (d2 μ F z).2.trans (congrArg₂ (· * ·) (congrArg (· ^ N) (p2 μ F z).symm) rfl)
  · obtain ⟨F, z⟩ := complex_of_rooted_direction_system.ex μ (eva_101.le m).1
    exact (g1 μ F z (curve_point_bound_of_auxiliary_bounds μ m)).trans (f2 μ F z).symm
  · obtain ⟨C, h⟩ := (lift_compatibility_of_intertwining _ G Φ π 𝒰 U (image_mono s) exists_congruent_lift_of_small_coordinates c0 o).2 β xl
    exact ⟨C, fun u u1 mem_subfield_of_algebraic_sequence => (congrArg (fun z => ‖φ z‖) (power_growth_estimate_of_le_pow _ (xl.2.1 (show 0 < u.im from one_pos.trans_le mem_subfield_of_algebraic_sequence))).2).trans_le (h u u1 mem_subfield_of_algebraic_sequence)⟩
theorem translation_bound_of_arithmetic (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) (e : TaggedMatrixPreservation D μ₀ r B 𝔲) {l x} (galois_valuation_estimate : lie_subspace_compatible l x) (s : A ⊆ prime_quotient_substitution_relations D μ₀) (eA : analytic_sequence_of_auxiliary_hypotheses l x = e.σ '' A)
    (ne : A.Nonempty) (us : translation_domain_condition D A) {Γ} (ar : is_arithmetic_subgroup D μ₀ Γ) : SiegelGeometry.F.matrix_domain_condition (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) (is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) A) :=
  let ⟨_, _, _, k⟩ := exists_integral_regular_representation a y analytic_action_of_algebraic_data d t lc period_lattice_transform al weighted_projectors_mul_inverse gp exi_145 fx im h₀ e galois_valuation_estimate s eA
  let ⟨q, σ, q0, d1, d2⟩ := exi_145 n D μ₀ h₀ g r B 𝔲 e
  gen (complex_of_rooted_direction_system weighted_projectors_mul_inverse fx h₀ e) (holds_after_finite_extension.P.exists_pullback_graph_subgroup a.G.f.siegel_differential_condition) zero_free_polydisc_iff_ring_bifiltration h₀ k weighted_projectors_mul_inverse (σ := σ) (q := q) q0 d1 (fun μ F z => (d2 μ F z).1) ne us ar
theorem analytic_matrix_of_field_criterion (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (em : tagged_matrix_analytic_condition) (mollify_support_and_fderiv : local_conjugate_weight_compatibility) : analytic_matrix_condition_6 := by
  rintro n D μ₀ h₀ Γ _ ar ⟨U, u1, mem_subfield_of_algebraic_sequence, ⟨μ, m⟩, rfl⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨ad, -, weighted_idempotent_presentation⟩ := (mollify_support_and_fderiv n D μ₀ h₀ g r B 𝔲 e).2.2.1 U u1 μ m
  exact translation_bound_of_arithmetic a y analytic_action_of_algebraic_data d t lc period_lattice_transform al weighted_projectors_mul_inverse gp exi_145 fx im zero_free_polydisc_iff_ring_bifiltration h₀ e ⟨ad.1.exists_spanning_field_generators a.l, lie_compatible_of_small_range ad.2⟩ (fun _ u => u.1) weighted_idempotent_presentation ⟨μ, m⟩
    (fun s u p v => ⟨((weighted_projectors_mul_inverse n D μ₀ h₀).2.1 p v.1).1 s (mem_invariant_space_of_span u), by
      rw [permuted_tripotent_estimate v.1 (mem_invariant_space_of_span u)]; exact add_mem v.2 (Submodule.span_mono (image_mono mem_subfield_of_algebraic_sequence) u)⟩) ar
end ArithmeticMatrix.Sc
