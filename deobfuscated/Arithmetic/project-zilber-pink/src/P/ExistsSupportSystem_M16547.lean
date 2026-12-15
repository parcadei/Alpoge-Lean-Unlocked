import Mathlib
import P.MatrixMulEntryMem_M87534
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem analytic_continuation_estimate : analytic_extension_condition_68 := by
  intro n1 mixed_sum_le_cube analytic_condition_6 continuity_condition_11 analytic_map_continuity_1 continuity_condition_9 evr_100 continuity_condition_5 finite_family_condition_32 h_arg_5111 germ atlas fin g
  classical
  obtain ⟨M₀, first_period_eq, h_loc_9611⟩ := atlas g
  refine ⟨M₀, first_period_eq, fun M hM hd r T c₀ ⟨integral_of_derivation_valuation_bounds, hs⟩ ⟨t1, mem_base_of_mem_dvr_localizations, eva_108⟩ h0 => ?_⟩
  obtain ⟨L, -, -, 𝒞, -, hcov⟩ := h_loc_9611 M hM hd r c₀
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (scalar_tower_polynomial_comparison (T t)) = T t := fun t ht => sym_of_symmetric (hs t ht).1
  set α : ℂ → invariant_forms_submodule (g + r) := fun t => scalar_tower_polynomial_comparison (T t) with hα
  have h_loc_6512 : ∀ t ∈ ball (0 : ℂ) 1, sym (α t) ∈ theta_coordinate_value_pow_four_transform g r := fun t ht => by rw [hsym t ht]; exact hs t ht
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (integral_of_derivation_valuation_bounds p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨Y, -, hY⟩ := hcov (α 0) (h_loc_6512 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  let C : LocalSiegelChart Y.U (α 0) := { Y.C with mem := Y.full.all.1 ▸ hY }
  have hF : Full_1 Y.U C := ⟨Y.full.all, Y.full.sign, Y.full.inertia_action_of_finite_order, Y.full.scalar_tower_polynomial_comparison⟩
  obtain ⟨s, t, ρ, a, hP, hind⟩ := mixed_sum_le_cube _ _ Y.U α C (han 0 hz) fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h mem_base_of_mem_dvr_localizations
    exact eva_108 (by rw [← hsym _ mem_base_of_mem_dvr_localizations, ← hsym _ hz]; exact congrArg sym this)
  obtain ⟨R⟩ := analytic_condition_6 _ _ s t Y.U _ C α ρ a hP
  obtain ⟨X⟩ := continuity_condition_11 _ _ s t Y.U _ C α ρ a hP R
  obtain ⟨hcan, dif_105, bounded_field_representation_one, h_arg_4291, h_loc_9241⟩ := continuity_condition_9 _ _ s t Y.U _ C α ρ a X
  have abv_100 := analytic_map_continuity_1 _ _ s t Y.U _ C α ρ a hP X
  obtain ⟨mem_subfield_of_algebraic_sequence, hu2, hsum, h_linIndep_16, hmem⟩ := evr_100 _ _ X.c a X.Δ X.D X.analytic_at_orbit_coordinates hcan dif_105 bounded_field_representation_one h_arg_4291
  have hw0 : a mem_subfield_of_algebraic_sequence ∈ X.D := X.analytic_at_orbit_coordinates.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a mem_subfield_of_algebraic_sequence), w ∈ X.D := X.analytic_at_orbit_coordinates.is_open_1.mem_nhds hw0
  have hΔ : ∀ᶠ u in 𝓝 mem_subfield_of_algebraic_sequence, u ∈ X.Δ := X.analytic_at_orbit_coordinates.isOpen.mem_nhds hu2
  have hG : C.G = C.extended_automorphy_subgroup := funext fun v => by simp [LocalSiegelChart.G, hF.all.2]
  have hc : (fun w => 1 * X.exists_congruent_lift_of_small_coordinates w * (C.extended_automorphy_subgroup (X.s w))⁻¹) = X.c := funext fun w => by
    rw [Matrix.one_mul, ← hG]; rfl
  have hg0 : matrix_analytic_on ℂ X.exists_congruent_lift_of_small_coordinates {a mem_subfield_of_algebraic_sequence} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.cyclic_subspace_estimate i j _ hw0
  have wed_100 : ∀ i : t, ev (sym (α mem_subfield_of_algebraic_sequence)) (exists_integral_adjoint_separator X.c (.inr i) (a mem_subfield_of_algebraic_sequence)) = 0 := fun i => by
    have hz := (abv_100 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_loc_9241 _ hw0 _ hz.2, ← (X.val mem_subfield_of_algebraic_sequence hu2).1]
    exact continuity_condition_5 _ _ X.exists_congruent_lift_of_small_coordinates X.σ _ _ hg0 (X.analytic_sigma _ hw0) (hD.mono fun w hw => (abv_100 w hw).2.1) (X.eventually_forall_mem_valuation_ring _ hw0).2.1 hz.1
  obtain ⟨E, hE, exi_115⟩ := finite_family_condition_32 _ s t (sym (α mem_subfield_of_algebraic_sequence)) (fun i => exists_integral_adjoint_separator X.c i (a mem_subfield_of_algebraic_sequence))
    (fun i => deriv (fun t => a t i) mem_subfield_of_algebraic_sequence) wed_100 hsum (X.eventually_analytic_orbit_relation mem_subfield_of_algebraic_sequence hu2)
  have hdn : LieGeneratingWeights X.c (a mem_subfield_of_algebraic_sequence) := by
    rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ exists_det_difference_representation
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
    have global_bound_of_local_estimates := (X.analytic_at_orbit_coordinates.ana_103 mem_subfield_of_algebraic_sequence hu2).continuousAt.tendsto
    have h1 : ∀ᶠ u in 𝓝 mem_subfield_of_algebraic_sequence, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
      filter_upwards [hΔ, global_bound_of_local_estimates.eventually exists_det_difference_representation, global_bound_of_local_estimates.eventually hψ.eventually_analyticAt] with u hu hk h_integrable_36
      have hau := (X.analytic_at_orbit_coordinates.ana_103 u hu).differentiableAt
      refine ⟨h_integrable_36.differentiableAt.comp u hau, ?_⟩
      rw [fderiv_fun_comp u h_integrable_36.differentiableAt hau]
      ext1
      refine hk (fderiv ℂ a u 1) ?_
      rw [← directional_derivative_comp_1 (fun i j => (hcan i j _ (X.analytic_at_orbit_coordinates.maps hu)).differentiableAt) hau,
        directional_derivative_congr_2 (Filter.mem_of_superset (X.analytic_at_orbit_coordinates.isOpen.mem_nhds hu) bounded_field_representation_one), directional_derivative_const]
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ᶠ u in 𝓝 mem_subfield_of_algebraic_sequence, ψ (a u) - ψ (a mem_subfield_of_algebraic_sequence) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
      sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
        (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
    have h4 := (n1 _).1 (ball (a mem_subfield_of_algebraic_sequence) ε) (fun w => ψ w - ψ (a mem_subfield_of_algebraic_sequence)) a mem_subfield_of_algebraic_sequence isOpen_ball (convex_ball _ _).isPreconnected
      (fun w hw => (hb w hw).1.sub analyticAt_const)
      ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a mem_subfield_of_algebraic_sequence)))),
        Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
          simpa [residue_weighted_subobject, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
      (X.analytic_at_orbit_coordinates.ind mem_subfield_of_algebraic_sequence hu2) ((global_bound_of_local_estimates.eventually (ball_mem_nhds _ hε)).and h3)
    exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)
  have product_index_transfer := fin g r _ _ Y.U _ C X.Q X.D (a mem_subfield_of_algebraic_sequence) X.s X.exists_congruent_lift_of_small_coordinates 1 Y.mu hF
    ⟨⟨X.analytic_at_orbit_coordinates.is_open_1, X.analytic_at_orbit_coordinates.conv, hw0⟩, ⟨X.effective_nullstellensatz_int, X.cyclic_subspace_estimate⟩, fun w hw => ⟨⟨(X.exists_polynomial_relations_of_integral w hw).1, C.sub (X.eventually_forall_mem_valuation_ring w hw).1, fun j => by
      have := (X.exists_polynomial_relations_of_integral w hw).2 j
      rw [← (abv_100 w hw).1] at this
      exact this⟩, (X.eventually_forall_mem_valuation_ring w hw).2.1⟩, by rw [Matrix.one_mul, X.derivation_bound_of_polynomial_system mem_subfield_of_algebraic_sequence hu2, ← hG]; exact (X.val mem_subfield_of_algebraic_sequence hu2).2.2⟩
  simp only [hc] at product_index_transfer
  obtain ⟨S, Γ, 𝔩, 𝔫, -, hn, h_loc_2874, h_le_3771⟩ := product_index_transfer hdn h_linIndep_16 hmem
  rw [X.derivation_bound_of_polynomial_system mem_subfield_of_algebraic_sequence hu2] at h_le_3771
  have hB : ∀ u ∈ X.Δ, sym (α u) ∈ (fun p : conjugate_point_condition (g + r) (s ⊕ t) (coordinate_linear_map_2 (g + r) × coordinate_linear_map_2 (g + r)) => sym p.2.1) '' S :=
    fun u hu => ⟨_, h_loc_2874 _ (X.analytic_at_orbit_coordinates.maps hu), congrArg sym (X.derivation_bound_of_polynomial_system u hu)⟩
  obtain ⟨h_loc_12790, hsub, -⟩ := hn.exists_spanning_field_generators _ (hB mem_subfield_of_algebraic_sequence hu2)
  have g1 := (germ g r 𝔩 (sym (α mem_subfield_of_algebraic_sequence))).2 α (ball 0 ρ) (convex_ball _ _).isPreconnected hP.analytic_on_ball
    (fun u hu => Y.mu.mem _ (C.sub (hP.mem hu))) mem_subfield_of_algebraic_sequence (X.sub hu2) (hΔ.mono fun u hu => hsub (hB u hu))
  have g2 := (germ g r 𝔩 (sym (α mem_subfield_of_algebraic_sequence))).2 α (ball 0 1) (convex_ball _ _).isPreconnected han h_loc_6512 0 hz
    (Filter.mem_of_superset (ball_mem_nhds _ hP.pos) g1)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := (h_arg_5111 g r 𝔩 _ h_loc_12790).2.1 _ (g2 0 hz)
  rw [hsym 0 hz] at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  refine ⟨𝔩, shifted_commutator_sandwich_eq_zero, fun u hu => by rw [mul_106, ← hsym u hu]; exact g2 u hu, fun a' b ha hb => ?_⟩
  choose f hf using Y.cf
  have h_inj_21 : complex_family_condition_1 0 fun u (i : s) => Sum.elim (α u) (fun p => F.exists_intermediate_field_with_indep_generators (co M) c₀ (T u) (f p)) i.1 := fun P hP' => by
    refine hind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    have : (fun p => Y.U.x (α u) (C.f p)) = fun p => F.exists_intermediate_field_with_indep_generators (co M) c₀ (T u) (f p) := funext fun p => by
      rw [show C.f p = Y.ι (f p) from hf p, (Y.rat _ (C.sub (hP.mem h2))).2, hsym u h3]
    rw [this]
    exact h1
  have h1 := card_le_of_local_family_growth s _ h_inj_21 (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _ ha (by
    rintro (p | p) hp
    · exact ⟨p.1, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_of_local_family_growth s _ h_inj_21 (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  have h5 := h_le_3771 E exi_115
  rw [Fintype.card_coe] at hE
  omega

theorem exists_support_system {g r M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} {x : is_admissible_complex_matrix g r M → ℂ} (h : uniform_polynomial_criterion 𝒯 x) :
    ∃ 𝒰 : Finset (is_admissible_complex_matrix g r M), ContainsSpecialLinear_1 𝒯 𝒰 ∧ ∀ k, k ∈ 𝒰 ↔ x k ≠ 0 := by
  classical
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := h
  refine ⟨Finset.univ.filter fun k => x k ≠ 0, ⟨⟨T, hT, fun c hc => ?_⟩, fun o => (h2 o).imp fun c hc => ?_⟩,
    fun k => by simp⟩
  · simpa using Finset.prod_ne_zero_iff.1 h1 c hc
  · simpa using hc

theorem uniform_polynomial_of_prod_ne_zero {g r M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} {𝒰 : Finset (is_admissible_complex_matrix g r M)} (h : ContainsSpecialLinear_1 𝒯 𝒰)
    {x : is_admissible_complex_matrix g r M → ℂ} (hx : ∏ k ∈ 𝒰, x k ≠ 0) : uniform_polynomial_criterion 𝒯 x := by
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := h
  rw [Finset.prod_ne_zero_iff] at hx
  exact ⟨⟨T, hT, Finset.prod_ne_zero_iff.2 fun c hc => hx _ (h1 c hc)⟩, fun o => (h2 o).imp fun c hc => hx _ hc⟩

theorem analytic_continuation_bound_1 : analytic_comparison_condition_5 := by
  intro good h_arg_9854 combine_algebra_blocks cl analytic_criterion bracket_map_of_fixed_vector lattice_span_locus_mono root weighted_support_of_submodule_expr h_arg_14445 least g
  obtain ⟨M₀, first_period_eq, h_loc_9611⟩ := good g
  refine ⟨M₀, first_period_eq, fun M hM hd r W hW => ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := h_loc_9611 M hM hd
  have hB := combine_algebra_blocks g r M c 𝒯 hG
  have hWs : ∀ T ∈ W, T ∈ theta_coordinate_value_pow_four_transform g r := fun T h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨T1, pol_110⟩ := hW.2.1
  obtain ⟨𝒰, h_loc_15676, h𝒰⟩ := exists_support_system (hB.off T1 (hWs _ pol_110))
  obtain ⟨c₀, hc₀⟩ := h_loc_15676.2 none
  obtain ⟨U, ⟨hΓ, h_mem_2487, hx⟩, hU, -⟩ := (lattice_span_locus_mono g r M c 𝒯 hG).2 𝒰 h_loc_15676 _ hc₀
  obtain ⟨hhom, hprime⟩ := bracket_map_of_fixed_vector _ _ (theta_coordinate_value_pow_four_transform g r) (co M) 𝒰 _ hc₀
  obtain ⟨𝔭, -, h_prime_4⟩ := (h_arg_9854 g r).2.1
  obtain ⟨P, hP, int_109, hiff⟩ := hprime (fun x hx0 hrel => by
    have := (cl g r M c 𝒯 hG 𝔭 T1 (h_prime_4 T1 (hWs _ pol_110)).1).2.2.2 x (uniform_polynomial_of_prod_ne_zero h_loc_15676 hx0)
    rw [(h_prime_4 T1 (hWs _ pol_110)).2.1] at this
    exact this hrel) W hW ⟨T1, pol_110, hWs _ pol_110, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have h_mem_2216 : ∀ T ∈ coordinate_locus (theta_coordinate_value_pow_four_transform g r) (co M) 𝒰, scalar_tower_polynomial_comparison T ∈ U.Ω ∧ U.x (scalar_tower_polynomial_comparison T) = coe_div_eq_coeff_div (co M) (none, c₀) 𝒰 T := fun T h => by
    rw [h_mem_2487, hx, Set.mem_preimage]
    simp only [sym_of_symmetric h.1.1]
    exact ⟨h, trivial⟩
  obtain ⟨n, i, Q, S, Γ, hle, hcov, hconn, hS, h_loc_8795⟩ := weighted_support_of_submodule_expr _ _ U P hP fun z hz => by
    obtain ⟨T, hT, rfl⟩ := int_109 hz
    exact ⟨_, (h_mem_2216 T hT).1, (h_mem_2216 T hT).2⟩
  have h_subset_49 : ∀ p ∈ S, p.2.1 ∈ U.Ω := fun p hp => (hS p hp).1.2.1
  have hO : ∀ p ∈ S, sym p.2.1 ∈ coordinate_locus (theta_coordinate_value_pow_four_transform g r) (co M) 𝒰 := fun p hp => by
    have := h_subset_49 p hp
    rwa [h_mem_2487] at this
  have hxp : ∀ v, U.x v = coe_div_eq_coeff_div (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  obtain ⟨𝔩, 𝔫, hn⟩ := h_arg_14445 g r _ _ Q.h S Γ ⟨hcov, hconn, fun γ hγ => (hU.admissible_on_group γ (hle hγ)).1,
    fun p hp => hU.mem _ (h_subset_49 p hp), fun β hβ => hU.lift (root _ _ _ _ U Q S β (fun p hp => (hS p hp).1) hβ).1⟩
  obtain ⟨Φ, hΦ, h_loc_3015⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at h_loc_3015
  have h_mem_1894 : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp)).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => sym p.2.1) '' S, Φ, 𝔩, ?_, hΦ, ?_, fun T hT h0 => ?_,
    fun T hT => ⟨(hn.exists_spanning_field_generators T hT).1, (hn.exists_spanning_field_generators T hT).2.1, least g r _ Γ 𝔩 𝔫 hn T hT⟩, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_mem_1894 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_mem_1894 p hp, (h_loc_3015 _ (hO p hp).1).2 ⟨hO p hp, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (h_loc_3015 _ (hWs T hT)).1 h0
    obtain ⟨p, hp, hpx⟩ := h_loc_8795 _ ((hiff _ h3).2 hT) h4
    obtain ⟨γ, hγ, hh⟩ := hU.sep _ (h_subset_49 p hp) _ (h_mem_2216 T h3).1 (hpx.trans (h_mem_2216 T h3).2.symm)
    refine ⟨γ, hΓ ▸ hγ, _, ⟨p, hp, rfl⟩, ?_⟩
    rw [← ((analytic_criterion _ _).2 γ (U.valuation_compatibility_holds_2 γ hγ _ (h_subset_49 p hp))).2.1, ← hh, sym_of_symmetric (hWs T hT).1]
  · obtain ⟨k, t, γ, h1, h2⟩ := hn.span A hA
    exact ⟨k, t, γ, fun j => ⟨hΓ ▸ hle (h1 j), (hn.der_100 _ (h1 j)).2.1⟩, h2⟩

end is_admissible_matrix.holds_for_admissible_forms
