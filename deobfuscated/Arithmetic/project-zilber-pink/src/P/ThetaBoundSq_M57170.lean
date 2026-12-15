import P.ArithmeticFunctionFamily_M02216
import P.ValuationComparisonOfLinearForms_M85573
import P.ValuationBoundOfFourTermRelation_M18263

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.U
open SiegelGeometry Matrix Complex MvPolynomial ConePolynomialRelations
variable {g M : ℕ}

theorem uniform_bound_of_cone_cover (f : ThetaLevelHypotheses) {𝒯} {𝔉 : WittCoordinateLift g → Prop} {c : ℝ} {b δ ω : ℕ} {C : ℕ → ℕ → ℕ} (hl : Sig_100 g M 𝒯) (hG : level_action_with_cyclotomic_multiplier g M)
    (hA : lie_witness_of_nonvanishing_on_ball g M) (hb : 16 ≤ b) (hM : M ≤ b) (hm : M ^ (2 * g) ≤ b) (h_loc_10644 : ∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, 𝔉 (arithmeticAction_1 γ.1 τ))
    (h_arg_12677 : ∀ τ, 𝔉 τ → Med_100 c τ) (hS : matrix_transform_bounds g c b) (hX : arithmetic_analytic_bound_1 g M b) (hC : coordinate_polynomial_complexity g M 𝔉 C)
    (hω : (exists_ring_maps_with_nilpotent_images 3 b * (C (δ + 1) (16 * b * 1) + 1)) ^ 8 ≤ ω) : complex_polynomial_bound_2 bounded_ideal_neighborhood g M δ ω := by
  intro V hV
  have orbit_height := f.siegel_finite_family g M 𝒯 hl
  have commuting_matrix_polynomial_relation := f.siegel_polynomial_condition g M 𝒯 hl hG
  have h_loc_11894 : is_relative_polynomial_zero_locus (exi_130 g) (number_field_evaluation_estimate M) (⊥ : Subfield ℂ) δ V := hV.imp fun 𝒢 h => ⟨fun P hP => ⟨(h.1 P hP).1, fun m => by
    obtain ⟨q, hq⟩ := (h.1 P hP).2 m
    exact hq ▸ SubfieldClass.ratCast_mem (⊥ : Subfield ℂ) q⟩, h.2⟩
  have hK : finite_family_element.bounded_degree_field_condition 1 ⊥ := ⟨0, Fin.elim0, algebraicIndependent_empty_type, fun i => i.elim0, ⊥, inferInstance,
    IntermediateField.finrank_bot.le, (bot_le : (⊥ : Subfield ℂ) ≤ IntermediateField.toSubfield ⊥)⟩
  have first_period_eq := hl.1
  have hz : 0 < 2 * M ^ 2 := by positivity
  have hζ : dou_100 M ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := by exact_mod_cast first_period_eq.ne'
    rw [dou_100, ex, ← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_two_pi_mul_I
    push_cast
    field_simp
  have hX' : ∀ d, ∀ p ∈ exi_130 g, F.complex_polynomial_ideal_degree_condition ⊥ d (number_field_evaluation_estimate M p) → ∃ N ≤ b * d ^ b, bounded_witt_lifts M (witt_lift_neighborhood M p) N := fun d p hp hd => by
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hX d p hp hd
    exact ⟨n, h4, (((f.siegel_polynomial_condition_8 g _ 𝒯 hl).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩
  have hcard : Fintype.card (FiniteRelationWitnesses g M) = M ^ (2 * g) := by simp [two_mul]
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248, h_loc_7277⟩ := adjoint_lie_word_functional.exists_common_power_bound hb hM hm
  have analytic_polynomial_condition_of_special_linear : 0 < b := by omega
  obtain ⟨d₀, n₀, a1, -, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := adjoint_lie_word_functional.scale_separation_estimates_1 (C := (trace_span_of_paired_scalars g M).index * C (δ + 1) (2 * (8 * 1 * b)) * b)
    (c := C (δ + 1) (16 * b * 1) + 1) analytic_polynomial_condition_of_special_linear one_pos one_pos hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * 1 * b) = 16 * b * 1 by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((witt_substitution_bound f.binary_map_property_1 f.matrix_nondegenerate hl).trans u1) mem_subfield_of_algebraic_sequence) (Nat.le_succ _)) triple_sub_one_mul_eq_zero u4 h_loc_20248
  have hO := reduction_of_period_matrix (δ := δ + 1) (n := 8 * 1 * b) f hl hA h_loc_10644 h_arg_12677 hS analytic_polynomial_condition_of_special_linear (by positivity) hC
  have h_loc_20465 := finite_family_element.orbit_family_card_le f orbit_height commuting_matrix_polynomial_relation hz hζ hK h_loc_11894 analytic_polynomial_condition_of_special_linear hX' hO a3 a1 le_one_sub_inv_mul
  rw [hcard] at h_loc_20465
  rw [pow_one, pow_one, mul_one (_ * _ ^ 5)] at iterate_two_pow_le_ack
  have iterate_ack_le_higher_ack := (iterate_two_pow_le_ack.trans (adjoint_lie_word_functional.omega_le_degree_mul_pow h_loc_7277 (Nat.succ_pos _))).trans hω
  have hfin : {W | ideal_rank_relation M V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := h_loc_20465 s fun W hW => h1 hW
    omega
  refine ⟨hfin, ?_, fun W hW j => ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact ((h_loc_20465 _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans iterate_ack_le_higher_ack
  · obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := (finite_family_element.exists_nonzero_vanishing_chart_polynomial f orbit_height commuting_matrix_polynomial_relation hz hζ hK h_loc_11894 analytic_polynomial_condition_of_special_linear hX' hO a3 hW rfl).1 j
    rw [hcard] at p2
    exact ⟨_, P, Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ (h_loc_20465 {W} fun W' h => Finset.mem_singleton.1 h ▸ hW)).trans iterate_ack_le_higher_ack),
      p1, ⟨p2.1, fun _ => trivial⟩, projection_eq_of_bracket_eq_zero⟩

theorem theta_bound_sq (f : ThetaLevelHypotheses) {C : ℕ → ℕ} (hl : Ari_100 g M) (h : ∀ δ, complex_polynomial_bound_2 Set.univ g M δ (C δ)) : uniform_genus_bound g M fun δ => C δ ^ 2 := by
  intro Γ hΓ V hV δ h_loc_11894
  classical
  obtain ⟨hl, hG⟩ := hl
  obtain ⟨hfin, hn, hd⟩ := h δ V h_loc_11894
  have orbit_height := f.siegel_finite_family g M _ hl
  obtain ⟨-, -, hidx, -, nonvanishing_on_closed_ball_of_frequently, hinv, -, -⟩ := f.binary_map_property_1 g M _ hl
  have hq := fun W' => GroupActions.subalgebra_orbit_invariance (a := fun (γ : GermExpressionBound g) τ => arithmeticAction_1 γ.1 τ) (W' := W') (f.siegel_polynomial_condition_7 g M _ hl Γ hΓ) f.symplectic_shift
    (f.siegel_finiteness _ _ _ _ _ orbit_height).1
    (fun τ hτ => ⟨arithmetic_action_one_eq_id f.matrix_nondegenerate τ, fun γ _ => ⟨matrix_action_mem_of_maps_le f.matrix_nondegenerate γ hτ, fun δ _ => arithmetic_action_mul_1 f.matrix_nondegenerate δ γ hτ⟩⟩)
    (fun W hW => ⟨orbit_of_closed_set f.matrix_nondegenerate hidx hinv Γ hW, fun γ _ => nonvanishing_on_closed_ball_of_frequently γ W hW⟩)
    (fun S hS γ _ => (f.siegel_polynomial_condition_8 g M _ hl).2.1 S hS γ) (exists_trace_span_transform f.matrix_nondegenerate hl hΓ)
    (f.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ orbit_height (f.siegel_polynomial_condition g M _ hl hG)).1 hV
  have hsub : {W | domain_pair_condition (filtered_piece_le_homogeneous_image Γ) Γ V W} ⊆ mem_of_iterate_smul_relation Γ '' {W | ideal_rank_relation M V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, (((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans
    hn).trans (Nat.le_self_pow two_ne_zero _), fun W' hW' j => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset (Set (WittCoordinateLift g)), ∀ W, W ∈ s ↔ ideal_rank_relation M V W ∧ mollify_support_and_fderiv M W = dim (filtered_piece_le_homogeneous_image Γ) W' :=
    ⟨hfin.toFinset.filter fun W => mollify_support_and_fderiv M W = dim (filtered_piece_le_homogeneous_image Γ) W', fun W =>
      Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
  have hd' : ∀ W ∈ s, complex_set_ideal_degree_condition Set.univ M (dim (filtered_piece_le_homogeneous_image Γ) W') (C δ) W := fun W hW => ((hs W).1 hW).2 ▸ hd W ((hs W).1 hW).1
  choose! e P p0 p1 p2 projection_eq_of_bracket_eq_zero using fun W hW => hd' W hW j
  choose! k shifted_commutator_sandwich_eq_zero mul_106 using fun W hW => (p2 W hW).1
  refine ⟨_, ∏ W ∈ s, P W, le_rfl, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k mul_106⟩, fun _ => trivial⟩,
    fun τ hτ => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun W hW => (shifted_commutator_sandwich_eq_zero W hW).trans (Nat.cast_le.1 (p0 W hW))).trans
      ((Nat.mul_le_mul_right _ (le_trans ?_ hn)).trans_eq (sq _).symm)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun W hW => ((hs W).1 hW).1) hfin
  · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
    rw [map_prod]
    exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (projection_eq_of_bracket_eq_zero W ((hs W).2 ⟨h1, h3⟩) τ h2)

theorem theta_level_of_functional_equation (f : ThetaLevelHypotheses) (hq : ∀ g M, 0 < M → ∀ T, T ∈ relation_witness_subsets g M ↔ weighted_degree_sequence_condition.finite_witness_condition T) (good : analytic_number_field_condition_1) (exists_quadratic_lattice_bound : arithmetic_analytic_condition_1) (arithmetic_analytic_property : number_field_analytic_bound) (scaled_matrix_product_expansion : aeval_congruence_differentiability_condition)
    (lie_102 : intermediate_field_valuation_extension_property) (pairing_bound_of_geometric_decay : analytic_bounds_of_prime_power_window) (eqn : analytic_number_field_bound) (ht : exponential_parameter_transfer) (complex_of_rooted_direction_system : arithmetic_analytic_bound_of_theta_frame) : polynomial_support_condition_6 := by
  refine ⟨fun g M δ hM hd => ?_, fun g M C => theta_bound_sq f⟩
  have g_of_lefschetz_and_symmetric_operators := good g M hM hd
  generalize hb : E 20 M = b at g_of_lefschetz_and_symmetric_operators
  have definable_vector_combination := g_of_lefschetz_and_symmetric_operators.exi_138
  obtain ⟨e1, e2⟩ := pairing_bound_of_geometric_decay g M b g_of_lefschetz_and_symmetric_operators
  have lv : weighted_degree_sequence_condition.Ari_100 g M := ⟨dvd_trans ⟨4, rfl⟩ g_of_lefschetz_and_symmetric_operators.dvd, ⟨_, g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion, hq g M hM⟩, g_of_lefschetz_and_symmetric_operators.exists_independent_descent, _, e1⟩
  have h := ht g M _ lv ⟨g_of_lefschetz_and_symmetric_operators.mono (le_expansion 30 b), e1, (eqn g M b g_of_lefschetz_and_symmetric_operators lv).mono (up le_rfl)⟩
  rw [exp_iterate_add] at h
  have c := complex_of_rooted_direction_system g M _ (definable_vector_combination.E _) (exists_alg_hom_of_relations _ g_of_lefschetz_and_symmetric_operators.standard_growth_le) hM (exists_alg_hom_of_relations _ g_of_lefschetz_and_symmetric_operators.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [exp_iterate_add] at c
  have lo := g_of_lefschetz_and_symmetric_operators.low.trans g_of_lefschetz_and_symmetric_operators.le.1
  have t := scaled_matrix_product_expansion g M _ (exists_alg_hom_of_relations _ lo) (arithmetic_analytic_property g M b g_of_lefschetz_and_symmetric_operators)
  rw [exp_iterate_add] at t
  have exists_finite_level_representatives : (0 : ℝ) < N.dist_le_of_rare_residue_error g := by exact_mod_cast N.residue_error_bound_pos g
  have k : E 74 b ≤ exists_integral_lift_of_integer M := by
    rw [← hb, exp_iterate_add]
    exact (iterate_le_ackermann_2 (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine ⟨⟨g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion, g_of_lefschetz_and_symmetric_operators.exists_independent_descent⟩, (eqn g M b g_of_lefschetz_and_symmetric_operators lv).mono ((up le_rfl).trans k), uniform_bound_of_cone_cover f g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion g_of_lefschetz_and_symmetric_operators.exists_independent_descent g_of_lefschetz_and_symmetric_operators.as
    (le_trans (by norm_num) (definable_vector_combination.E _)) (exists_alg_hom_of_relations _ g_of_lefschetz_and_symmetric_operators.le.1) (exists_alg_hom_of_relations _ g_of_lefschetz_and_symmetric_operators.le.2) g_of_lefschetz_and_symmetric_operators.red.1 g_of_lefschetz_and_symmetric_operators.red.2.1
    ((exists_quadratic_lattice_bound g _ b definable_vector_combination g_of_lefschetz_and_symmetric_operators.standard_growth_le (one_div_pos.2 exists_finite_level_representatives) (by rw [one_div, inv_inv]; exact_mod_cast g_of_lefschetz_and_symmetric_operators.red.2.2)).mono (le_exp_bound_of_le le_rfl))
    c (lie_102 g M _ hM (exists_alg_hom_of_relations _ lo) t) ?_⟩
  unfold characteristic_locus
  generalize exists_integral_lift_of_integer M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + 1 + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have deformed_anticommutator : E (1 + 2) b ≤ δ + 1 + κ := (up le_rfl).trans x1
  have cubic_parameter_bound : δ ≤ δ + 1 + κ := by omega
  have delta_le_initial_mul_pow_two : 1 ≤ δ + 1 + κ := by omega
  exact valuation_bound_of_four_term_relation _ ((definable_vector_combination.E _).mono x1) x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two

end PolynomialMatrix_4.U
