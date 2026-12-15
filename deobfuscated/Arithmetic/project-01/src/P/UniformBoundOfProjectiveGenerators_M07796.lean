import P.DropNonposOfZeroDirection_M64389
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.R
open Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates lift_paired_indices)
open SiegelGeometry.scalar_extension_condition_1 (IC mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion finite_place_sum ClosedProjectiveEmbedding)
variable {g M m n : ℕ}

theorem invariant_form_family_bound (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (scaled_det_eq_of_mem_span : signed_level_action_growth_bounds) {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (lv : Sig_100 g M 𝒯) {T : Finset (FiniteRelationWitnesses g M)} (hT : T ∈ 𝒯)
    (hc : T.card = 4 ^ g) {c₀ : FiniteRelationWitnesses g M} {β : ℂ → invariant_forms_submodule g} {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ᶠ t : ℝ in atTop, sym (β (t * I)) ∈ exi_130 g ∧ number_field_evaluation_estimate M (sym (β (t * I))) c₀ ≠ 0 ∧
      (∀ c, ‖tangent_minor_cross_identity M c₀ (sym (β (t * I))) c‖ ≤ B) ∧ ∃ x : ℂ, ‖x‖ ≤ B ∧ x * ∏ c ∈ T, tangent_minor_cross_identity M c₀ (sym (β (t * I))) c = 1) :
    plane_map_condition β := by
  obtain ⟨c, C, -, H⟩ := scaled_det_eq_of_mem_span g M 𝒯 lv
  have hp : 1 ≤ B ^ 4 ^ g * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hB
  refine ⟨C * (1 + Real.log (B ^ 4 ^ g * B)), (h.mono fun t ⟨h1, h2, h3, x, h4, h5⟩ => ?_).frequently⟩
  obtain ⟨γ, -, -, e⟩ := H _ h1 T hT _ (Real.log_nonneg hp) (by
    generalize sym (β (t * I)) = τ at *
    have a1 : ‖number_field_evaluation_estimate M τ‖ ≤ B * ‖number_field_evaluation_estimate M τ c₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => by
      have := h3 c
      rwa [tangent_minor_cross_identity, norm_div, div_le_iff₀ (norm_pos_iff.2 h2)] at this
    have a2 : ‖number_field_evaluation_estimate M τ c₀‖ ^ 4 ^ g ≤ B * ‖exists_bounded_eliminant_of_invariant_family M T τ‖ := by
      simp only [tangent_minor_cross_identity, Finset.prod_div_distrib, Finset.prod_const, hc] at h5
      rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ h2)] at h5
      rw [← norm_pow, ← h5, norm_mul]; exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_mul_le_iff₀ (by positivity), mul_assoc]
    refine (pow_le_pow_left₀ (norm_nonneg _) a1 _).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left a2 (by positivity))
  refine ⟨γ, fun i j => ?_⟩
  rw [lift_paired_indices, act_on_analytic_coordinates, sym_of_symmetric (number_field_prime_condition_16.valuation_estimate_action exists_square_decomposition_of_quartic γ h1).1.1]; exact e i j
theorem theta_family_limit_of_coordinate_limits (analytic_of_finite_condition : valuative_descent_condition) {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} {c' : ℝ} (AnalyticParametrization : Base g M c' 𝒯) {c₀ : FiniteRelationWitnesses g M}
    {β : ℂ → invariant_forms_submodule g} {b : invariant_forms_submodule g} (hb : TwoPointTestFunction β b) {x : ℝ → FiniteRelationWitnesses g M → ℂ} {a : FiniteRelationWitnesses g M → ℂ}
    (hx : ∀ c, Tendsto (fun t => x t c) atTop (𝓝 (a c)))
    (h : ∀ᶠ t : ℝ in atTop, number_field_evaluation_estimate M (sym (β (t * I))) c₀ ≠ 0 ∧ ∀ c, x t c = tangent_minor_cross_identity M c₀ (sym (β (t * I))) c) :
    number_field_evaluation_estimate M (sym b) c₀ ≠ 0 ∧ ∀ c, number_field_evaluation_estimate M (sym b) c = number_field_evaluation_estimate M (sym b) c₀ * a c := by
  have h1 : ∀ c, number_field_evaluation_estimate M (sym b) c = number_field_evaluation_estimate M (sym b) c₀ * a c := fun c =>
    tendsto_nhds_unique_of_eventuallyEq (rational_intertwiner_of_descent analytic_of_finite_condition hb _) ((rational_intertwiner_of_descent analytic_of_finite_condition hb _).mul (hx c)) (h.mono fun t ht => by
      change number_field_evaluation_estimate M _ c = number_field_evaluation_estimate M _ c₀ * x t c
      rw [ht.2, tangent_minor_cross_identity, mul_div_cancel₀ _ ht.1])
  refine ⟨fun h0 => ?_, h1⟩
  obtain ⟨T, hT, e⟩ := AnalyticParametrization.exists_bounded_eliminant_of_invariant_family _ hb.1
  obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [AnalyticParametrization.card T hT]; positivity)
  exact Finset.prod_ne_zero_iff.1 e i hi (by rw [h1, h0, zero_mul])
theorem exists_trace_span_element (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} {c' : ℝ} (AnalyticParametrization : Base g M c' 𝒯) {τ τ' : WittCoordinateLift g}
    (h : τ ∈ exi_130 g) (h' : τ' ∈ exi_130 g) (e : HomogeneousEliminationData (number_field_evaluation_estimate M τ) (number_field_evaluation_estimate M τ')) :
    ∃ κ ∈ trace_span_of_paired_scalars g M, congruent_at_prime (2 * M) κ.1 1 ∧ τ' = arithmeticAction_1 κ.1 τ := by
  obtain ⟨γ, hγ, e⟩ := AnalyticParametrization.sep _ h _ h' e
  rcases AnalyticParametrization.symplectic_phase_eq γ hγ with c | c
  · exact ⟨γ, hγ, c, e⟩
  let ε : GermExpressionBound g := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have q : exists_derivation_over_algebraic_extension ε.1 = -1 := by ext i j; simp [ε, exists_derivation_over_algebraic_extension, one_apply]
  have a : ∀ x, upper_half_plane_action (exists_derivation_over_algebraic_extension ε.1) x = x := fun x => by rw [q]; exact ((exists_square_decomposition_of_quartic g).2.2.1 x).2
  refine ⟨γ * ε, mul_mem hγ (Subgroup.subset_closure fun x _ => ⟨1, one_ne_zero, by rw [(exists_square_decomposition_of_quartic g).1, a, one_smul]⟩),
    number_field_prime_condition_16.conjugate_period_lattice_iff_local.2 ?_, ?_⟩
  · rw [Submonoid.coe_mul, map_mul, number_field_prime_condition_16.conjugate_period_lattice_iff_local.1 c, ← map_mul]; simp [ε]
  · rw [e, (exists_square_decomposition_of_quartic g).1, (exists_square_decomposition_of_quartic g).1, Submonoid.coe_mul, number_field_prime_condition_16.germ_value_mul,
      (((exists_square_decomposition_of_quartic g).2.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 ε).1).2 τ h).2.2 _ ((exists_square_decomposition_of_quartic g).2.1 γ).1, a]

theorem uniform_bound_of_projective_generators (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (H : valuative_matrix_condition_2) (analytic_of_finite_condition : valuative_descent_condition) (scaled_det_eq_of_mem_span : signed_level_action_growth_bounds) (pu : valued_intermediate_field_condition_1) (exists_integral_commutator_expansion : valuation_extension_neighborhood_principle) : paired_orbit_test_and_nontriviality := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ r y k β eve_101 R D C P i ⟨s, hs, hz⟩
  have hξ : ∀ i, ξ i ∈ divisor_section_space_1 T := fun i => mem_of_nat_mul_mem D.mod.pos (D.mod.hs i).1
  choose a ha using fun j => tendsto_imaginary_ray pu ((exists_integral_commutator_expansion g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y _ D.mod.basis hξ C (P.exists_integral_commutator_expansion i)).1 j)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendsto_zero_of_positive_growth hz hs)
  have pt : ∀ᶠ x : ℝ in atTop, EtaleSolution I c₀ (affine_height_le_of_pullback_vanishes (β i (x * Complex.I))) (homogeneous_quotient_span_eq_iff (β i (x * Complex.I))) (β i (x * Complex.I)).2 ∧
      Is I X (β i (x * Complex.I)).2 t := (drop_nonpos_of_zero_direction.eventually eventually_matrix_compatible).mono fun x hx => by
    obtain ⟨a1, φ, -, a2⟩ := C.homogeneous_system_of_integral_extension _ ((P.exists_integral_commutator_expansion i).2 _ hx)
    exact ⟨a1, (funext a2 : (β i (x * Complex.I)).2 = _) ▸ realization_map_val φ hξ D.ty⟩
  obtain ⟨h_lt_382, ⟨𝒯, field_tower_polynomial_criterion, hq⟩, -⟩ := lv
  have ⟨hM, h4, _, c', _, _, _, _, _, _, AnalyticParametrization⟩ := field_tower_polynomial_criterion
  have r1 : ∀ b, TwoPointTestFunction (fun u => invariant_form_block false (β i u).1) b → _ := fun b hb =>
    theta_family_limit_of_coordinate_limits analytic_of_finite_condition AnalyticParametrization hb (fun c => ha (I.u c)) (pt.mono fun x hx => ⟨hx.1.2.2.1, fun c => (hx.1.2.2.2.2.2 c).1⟩)
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, o, c₁⟩
  · refine ⟨fun _ => ?_, by simp⟩
    have norm_sq_mul_pow_le_sum_of_squares : ∀ᶠ x : ℝ in atTop, ∀ j, ‖(β i (x * Complex.I)).2 j‖ ≤ ‖a‖ + 1 :=
      (((tendsto_pi_nhds.2 ha).norm).eventually_le_const (lt_add_one ‖a‖)).mono fun x hx j =>
        (norm_le_pi_norm _ j).trans hx
    have hB : 1 ≤ ‖a‖ + 1 := le_add_of_nonneg_left (norm_nonneg _)
    obtain ⟨b, hb⟩ := P.lim i false (P.polynomial_filtration_condition_holds i false (invariant_form_family_bound exists_square_decomposition_of_quartic scaled_det_eq_of_mem_span field_tower_polynomial_criterion ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and norm_sq_mul_pow_le_sum_of_squares).mono fun x ⟨⟨⟨p1, _, p2, _, _, projection_eq_of_bracket_eq_zero⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (projection_eq_of_bracket_eq_zero c).1 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (projection_eq_of_bracket_eq_zero c).1.symm)).trans q.2.1⟩)))
    obtain ⟨b', hb'⟩ := P.lim i true (P.polynomial_filtration_condition_holds i true (invariant_form_family_bound exists_square_decomposition_of_quartic scaled_det_eq_of_mem_span field_tower_polynomial_criterion ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and norm_sq_mul_pow_le_sum_of_squares).mono fun x ⟨⟨⟨_, p1, _, p2, _, projection_eq_of_bracket_eq_zero⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (projection_eq_of_bracket_eq_zero c).2 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (projection_eq_of_bracket_eq_zero c).2.symm)).trans q.2.2.1⟩)))
    obtain ⟨e1, e2⟩ := r1 b hb
    obtain ⟨f1, f2⟩ := theta_family_limit_of_coordinate_limits analytic_of_finite_condition AnalyticParametrization hb' (fun c => ha (I.u' c))
      (pt.mono fun x hx => ⟨hx.1.2.2.2.1, fun c => (hx.1.2.2.2.2.2 c).2⟩)
    have spe_100 : ∀ c, a (I.u c) = a (I.u' c) := fun c => by
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).sub (ha (I.u' c))) ((ha I.z).mul (ha (I.ρ c)))
        (pt.mono fun x hx => hx.2.2.2.2.2 c)
      rwa [z0, zero_mul, sub_eq_zero] at this
    obtain ⟨κ, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := exists_trace_span_element exists_square_decomposition_of_quartic AnalyticParametrization hb.1 hb'.1 ⟨_, div_ne_zero f1 e1, funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, e2 c, f2 c, spe_100, ← mul_assoc, div_mul_cancel₀ _ e1]⟩
    refine ⟨κ, shifted_commutator_sandwich_eq_zero, number_field_prime_condition_16.ConjugatePeriodLattice.integral_condition_of_dvd mul_106 (Nat.mul_dvd_mul_left 2 h_lt_382), b, e1, hb, ?_⟩
    rwa [act_on_analytic_coordinates, ← ad_mul_vec_eq_inclusion_mul_ad_mul_projection, comparison_sym]
  · refine ⟨by simp, fun _ h1 => ?_⟩
    obtain ⟨b, hb⟩ := P.lim i false h1
    obtain ⟨-, def_101, -, -, -, -, -, -, b₀, hb₀⟩ := D.ty
    obtain ⟨S₁, nz⟩ := theta_coefficient_vanishes_on_lifts H one_pos hb.1
    obtain ⟨w, hw⟩ := nz b₀
    obtain ⟨c, b₁, k, e, hc⟩ := exists_representative_mod_four hM h4 (b₀ + (2 * ((1 : ℕ) : ℤ)) • w)
    obtain ⟨j, hj⟩ := theta_shift_by_four S₁ b₁ k
    have e0 : a (I.u c) = 0 := by
      by_cases int_109 : c ∈ Z₀
      · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds
          (pt.mono fun x hx => hx.2.2.2.2.2.2.1 c int_109)
      have h0 := (hb₀ c fun x => ⟨w x - 2 * k x, by
        have := congrFun e x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one] at this
        linear_combination hc x - M * this⟩).resolve_left int_109
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).pow (o c₁)) (((ha I.z).pow (o c)).mul (ha (I.ρ c)))
        (pt.mono fun x hx => (hx.2.2.2.2.2.2.2.1 c int_109).1)
      rwa [z0, zero_pow h0.ne', zero_mul, pow_eq_zero_iff def_101.ne'] at this
    rw [theta_coefficient_scaled_lift hM one_pos hc, (r1 b hb).2 c, e0, mul_zero, mul_zero, ← e] at hj
    exact hw (by simpa using hj)

end SiegelGeometry.weighted_degree_sequence_condition.R
