import P.AevalPreservesCongruence_M80741

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.Pol_101
open finite_scale_index finite_scale_index.IsHypersurfacePresentation finite_scale_index.analytic_matrix_data finite_scale_index.analytic_matrix_data.AnalyticContinuity_5 Matrix Complex Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
open analytic_on_complex_ball (local_parameter differential_height_family_condition)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)

section
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} (H : IrreducibleChartCriterion) {k w r M : ℕ} {θ θ' θ₂ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {ψ ψ₂ : complex_coordinate_condition D.n ℝ → complex_coordinate_condition D.n ℝ} {J J₂ f f' : differential_generation_condition D}
  {x y : complex_coordinate_condition D.n ℝ} {z z' : ℂ × complex_coordinate_condition D.n ℂ} {ξ : complex_coordinate_condition D.n ℂ} {d d₂ : RationalAndLocalMatrixData D} {g e : transform_compatible D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : matrix_transformation_group D.n}
include H
variable (B : AnalyticParametrization 3 k θ)
include B
theorem bounded_algebraic_integer_of_matrix_bounds (contract_wedge : admissible_transform D e) (S : conjugate_coordinate_condition_1 d.σ θ) (hx : x ∈ D.X) (h : ∀ v, int_102 K k θ x (D.pm x *ᵥ v) d.σ) (j : K.theta_pair_condition d k θ θ') (l : CompatibleTorsionAction K k θ θ' ψ J d.y') :
    ∃ a, EtaleSolution K k θ θ d.σ (ψ d.y') a ∧ ∀ w f f', analytic_at_point D f' (ψ d.y') → K.J d w f (det_rename_update_eq_update_row w ψ J f') → K.J a w f f' := by
  obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := exists_rational_local_data H d contract_wedge B l ((period_matrix_dot_product H three_pos dvd_rfl B d.ok.1).exists_alg_equiv_of_fixed_values H j) (all H B S contract_wedge hx hx h j l)
  obtain ⟨a, a1, -, a3, -, -, -, le_one_sub_inv_mul⟩ := (H.jacobian_matrix_identity D K d).2.2.2.2.2.2.2.1 c c2
  have := fun w f f' o j => le_one_sub_inv_mul w f _ f' j (integer_ring_criterion_of_saturation w f' o)
  exact ⟨a, ⟨by rw [a1, c1]; rfl, a3.trans curve_point_vanishing_of_fiber_hypotheses, fun i => this _ _ _ (analytic_at_theta_coordinate H B l.pow_mul_mem_of_span_mul_le i) (((transform_germ_unique H (j i)).2.2 _).2 (l.exists_rational_intertwiner_of_weight_vanishing i))⟩, this⟩
theorem analytic_trace_intertwining {α β} {a : ℕ} {t : ℂ} (a0 : 0 < a) (q : differential_height_family_condition D (exists_positive_trace_ratio α)) (p : differential_height_family_condition D g) (b : differential_height_family_condition D β) (evr_100 : β *ᵥ D.y₀ = D.y₀) (s : exists_positive_trace_ratio α * g = g * β)
    (l1 : ∀ u a, analytic_at_point D u D.y₀ → u D.y₀ ≠ 0 → (∀ᶠ y in 𝓝[D.X] D.y₀, u (β *ᵥ y) = a * u y) → ∀ᶠ y in 𝓝[D.X] D.y₀, u y = u D.y₀)
    (exists_square_decomposition_of_quartic : ∀ φ : _ → complex_coordinate_condition D.n ℝ, (∀ i, analytic_at_point D (fun y => K.cd (φ y) i) D.y₀) → (∀ᶠ y in 𝓝[D.X] D.y₀, φ y ∈ D.X ∧ φ (β *ᵥ y) = β *ᵥ φ y) →
      ∃ L : complex_coordinate_condition K.N ℂ →L[ℂ] complex_coordinate_condition K.N ℂ, ∀ᶠ y in 𝓝[D.X] D.y₀, K.cd (φ y) = L (K.cd y)) (d : RationalAndLocalMatrixData D) (l : CompatibleTorsionAction K k θ θ' ψ J D.y₀) (i : associated_submodule K k θ' D.y₀ 1)
    (e : ψ D.y₀ = g *ᵥ D.y₀) (h : ∀ᶠ y in 𝓝[D.X] D.y₀, ∀ I : Fin a → Fin r, ∏ m, height_estimate_of_quartic_duplication D β k (θ' · (I m)) y =
      t * ∏ m, det_rename_update_eq_update_row k ψ J (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio α) k (θ · (I m))) y) (v) : ∃ z, MapComplexityBound K k θ θ' ψ J D.y₀ z (D.pm (g *ᵥ D.y₀) *ᵥ v) := by
  obtain ⟨_, o, -⟩ := B.1
  obtain ⟨O, def_101, ist_100⟩ := (H.zero_free_polydisc_iff_ring_bifiltration D K 3 k r θ three_pos dvd_rfl B _ l.pow_mul_mem_of_span_mul_le).2.1
  obtain ⟨J', l', e'⟩ := l.aeval_preserves_congruence H d p
  have T := evr_100 ▸ action_tendsto_within b exists_bounded_polynomial_coefficients
  have j := fun {g} (a : differential_height_family_condition D g) {y} (m : y ∈ D.X) => pow_ne_zero k (analytic_matrix_data.K.automorphy_factor_action H.cn a m).1
  have f : exists_positive_trace_ratio α *ᵥ ψ D.y₀ = ψ D.y₀ := by rw [e, mulVec_mulVec, s, ← mulVec_mulVec, evr_100]
  have c : ∀ᶠ y in 𝓝[D.X] D.y₀, g⁻¹ *ᵥ ψ (β *ᵥ y) = β *ᵥ g⁻¹ *ᵥ ψ y := by
    filter_upwards [h, l.mab_100 H, T.eventually (l.mab_100 H), T (l.uniform_bound_of_projective_generators H def_101), l.uniform_bound_of_projective_generators H (action_tendsto_within q l.pow_mul_mem_of_span_mul_le (f.symm ▸ def_101 :))] with y mixed_anticommutator_eq_scaled_delta y2 h_le_4472 distinguished_value_2 h_loc_9460
    have u : HomogeneousEliminationData (θ (ψ (β *ᵥ y))) fun i => height_estimate_of_quartic_duplication D β k (θ' · i) y := homogeneous_elimination_trans h_le_4472.exists_bounded_integral_realization ⟨_, inv_ne_zero (j b y2.m), funext fun i => div_eq_inv_mul _ _⟩
    rw [ist_100 _ distinguished_value_2 _ h_loc_9460 (homogeneous_elimination_trans u (homogeneous_elimination_symm (homogeneous_elimination_trans ⟨_, div_ne_zero (pow_ne_zero k y2.n) (j q y2.pow_mul_mem_of_span_mul_le), funext fun i => by
      simp only [det_rename_update_eq_update_row, height_estimate_of_quartic_duplication, Pi.smul_apply, smul_eq_mul]; ring⟩ (homogeneous_elimination_of_proportional_products (a := fun i => det_rename_update_eq_update_row k ψ J (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio α) k (θ · i)) y) a0
        (u.elim fun s w => w.2 ▸ smul_ne_zero w.1 (o.model.ne _ h_le_4472.pow_mul_mem_of_span_mul_le)) mixed_anticommutator_eq_scaled_delta)))), mulVec_mulVec, mulVec_mulVec,
      ← mul_nonsing_inv_cancel_right g (exists_positive_trace_ratio α) p.1.1, s, mul_assoc g, nonsing_inv_mul_cancel_left _ _ p.1.1]
  obtain ⟨L, hL⟩ := exists_square_decomposition_of_quartic _ l'.p ((l'.e.and c).mono fun _ m => ⟨m.1.1, m.2⟩)
  have relation_idempotent_presentation := ((H.it D _).2.1 _ exists_bounded_polynomial_coefficients l'.j).1
  have c' : ∀ᶠ y in 𝓝[D.X] D.y₀, J' y = J' D.y₀ := coordinate_derivative_of_simple_root (mul_pos B.2.1 a0) relation_idempotent_presentation (l1 (J' ^ (k * a)) t ((analytic_at_iff_chart K exists_bounded_polynomial_coefficients).2
    (((analytic_at_iff_chart K exists_bounded_polynomial_coefficients).1 l'.j).pow _)) (pow_ne_zero _ l'.n) (by
      filter_upwards [h, e', l'.mab_100 H, T.eventually l'.e, c] with y mixed_anticommutator_eq_scaled_delta y2 h_le_4472 distinguished_value_2 h_loc_9460
      obtain ⟨i, n⟩ := Function.ne_iff.1 (o.model.ne _ (p.2 _ (b.2 _ h_le_4472.pow_mul_mem_of_span_mul_le)))
      have g1 := fun y => IntegralValuations.MatrixDifferentiation_3.determinant_chart_identity (y := y) H.ch (product_automorphism_complexify b.1).2 ((finite_scale_index.L.complexify_mul_vec_1 β _).symm.trans (congrArg block_mem_lie_algebra_iff evr_100))
      have := mixed_anticommutator_eq_scaled_delta fun _ => i
      rw [Fin.prod_const, Fin.prod_const, y2, det_rename_update_eq_update_row, analytic_matrix_data.K.weight_action_mul H.cn _ p h_le_4472.pow_mul_mem_of_span_mul_le, s, ← analytic_matrix_data.K.weight_action_mul H.cn _ b h_le_4472.pow_mul_mem_of_span_mul_le, height_estimate_of_quartic_duplication, distinguished_value_2.2, h_loc_9460, height_estimate_of_quartic_duplication,
        (g1 _ h_le_4472.pow_mul_mem_of_span_mul_le).trans (g1 _ h_le_4472.m).symm, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_pow, mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul] at this
      exact mul_right_cancel₀ (pow_ne_zero _ (div_ne_zero (div_ne_zero n (j p (b.2 _ h_le_4472.pow_mul_mem_of_span_mul_le))) (j b h_le_4472.m))) this))
  have E : ∀ w i, ∀ᶠ y in 𝓝[D.X] D.y₀, bidegree_component_1 K k (θ' · i) (0, K.B *ᵥ w) y = J' y ^ k * bidegree_component_1 K k (height_estimate_of_quartic_duplication D g k (θ · i)) (0, K.B *ᵥ L w) (g⁻¹ *ᵥ ψ y) :=
    fun w i => by
      filter_upwards [eventually_eventually_nhdsWithin.2 (hL.and (c'.and l'.e)), l'.mab_100 H, c', hL] with y mixed_anticommutator_eq_scaled_delta y2 h_le_4472 distinguished_value_2
      have a := analytic_at_hat K (k := k) y2.pow_mul_mem_of_span_mul_le (analytic_at_transform (k := k) H d K p y2.pow_mul_mem_of_span_mul_le (analytic_at_theta_coordinate H B (p.2 _ y2.pow_mul_mem_of_span_mul_le) i)) 1
      have : K.hat k (θ' · i) =ᶠ[𝓝 (1, K.cd y)] J' D.y₀ ^ k • K.hat k (height_estimate_of_quartic_duplication D g k (θ · i)) ∘ (ContinuousLinearMap.id ℂ ℂ).prodMap L := by
        filter_upwards [(countable_field_growth_estimate y2.m 1).eventually mixed_anticommutator_eq_scaled_delta, (continuous_snd.tendsto (1, K.cd y)).eventually (K.op.1.mem_nhds (K.bij.2 y y2.m).1)]
          with u m m'
        have := hat_apply_scaled (K := K) (k := k) (s := u.1) (f := height_estimate_of_quartic_duplication D g k (θ · i)) m.2.2.1
        rw [m.1, (K.bij.1 _ m').2] at this
        exact .trans (by rw [ScaledLaurentMonomialData.hat, m.2.2.2, m.2.1]; exact mul_left_comm _ _ _) (congrArg (_ * ·) this).symm
      rw [distinguished_value_2] at a
      simp only [bidegree_component_1, exists_monic_division_degree_bound, pairing_apply_matrix_vector, mul_zero, h_le_4472, distinguished_value_2, this.fderiv_eq]
      rw [((a.differentiableAt.hasFDerivAt.comp (1, K.cd y) ((ContinuousLinearMap.id ℂ ℂ).prodMap L).hasFDerivAt).const_smul _).fderiv]
      rfl
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero L.toLinearMap).2 fun w (z : L w = 0) =>
    congrArg Prod.snd (i (0, w) fun m => by
      simpa only [bidegree_component_1, exists_monic_division_degree_bound, pairing_apply_matrix_vector, mul_zero, z, Prod.mk_zero_zero, map_zero] using (E w m).self_of_nhdsWithin exists_bounded_polynomial_coefficients)) (exists_bounded_projective_scaling K (g⁻¹.map ofReal *ᵥ v))
  refine ⟨_, fun m => ((E w m).and (e'.and l'.e)).mono fun y u => u.1.trans ?_⟩
  rw [u.2.1, bidegree_component_transformation H p u.2.2.1 (analytic_at_theta_coordinate H B (p.2 _ u.2.2.1) m), show L w = _ from hw, mul_vec_projective_scaling, mulVec_mulVec _ (g.map ofReal),
    (IntegralValuations.MatrixDifferentiation_3.intertwine_domain_operator (product_automorphism_complexify p.1).2 (finite_scale_index.L.complexify_mul_vec_1 g _).symm).1, mulVec_mulVec v, mul_assoc, exists_bounded_integer_scaling p, mul_one, det_rename_update_eq_update_row]
omit B in
theorem two_le_parameter : differential_polynomial_reduction := fun D K k r θ B σ e α N a r' η c hc n contract_wedge is_compatible_lie_extension integral_block_form B' h_loc_6023 sc p S p1 p2 => by
  have a0 := Nat.pos_of_mul_pos_left B'.2.1
  obtain ⟨_, o, -⟩ := B.1
  obtain ⟨_, o', -⟩ := B'.1
  have q := analytic_matrix_data.K.finite_family_of_ordered_iso n.1.1
  have f : exists_positive_trace_ratio α *ᵥ c = c := n.2.2.1
  obtain ⟨g, β, weierstrass_invariants_and_torsion_mem, b, rfl, evr_100, s, l1, exists_square_decomposition_of_quartic⟩ := exists_conjugate_stabilizer H K hc n
  have h_loc_7769 := ((H.cn D).2.1 g weierstrass_invariants_and_torsion_mem).1
  have i : g⁻¹ *ᵥ g *ᵥ D.y₀ = D.y₀ := by rw [mulVec_mulVec, nonsing_inv_mul g weierstrass_invariants_and_torsion_mem.1.1, one_mulVec]
  let d : RationalAndLocalMatrixData D := ⟨σ, _, _, _, 1, hc, exists_bounded_polynomial_coefficients, product_automorphism_complexify h_loc_7769.1, one_ne_zero, by
    have : ∀ i j, σ (D.complex_structure_intertwine (g *ᵥ D.y₀) i j) = D.complex_structure_intertwine (g *ᵥ D.y₀) i j := fun i j => by simp [IsHypersurfacePresentation.complex_structure_intertwine, ad, Matrix.sum_apply, block_mem_lie_algebra_iff, sc]
    rw [show (D.exi_101 _).map σ = D.exi_101 (g *ᵥ D.y₀) from Matrix.ext fun i j => by simp [IsHypersurfacePresentation.exi_101, sq, mul_apply, this, h_loc_6023, map_ofNat],
      ← (IntegralValuations.MatrixDifferentiation_3.intertwine_domain_operator (product_automorphism_complexify h_loc_7769.1).2 ((finite_scale_index.L.complexify_mul_vec_1 _ _).symm.trans (congrArg block_mem_lie_algebra_iff i))).2, mul_assoc, holds_after_finite_extension.NaturalScalarFamilyCondition.annihilator_idempotent (analytic_on_complex_ball.P.field_range_le_of_ratios_generate hc)]⟩
  have pp := fun x m y m' => homogeneous_elimination_transfer_1 (x := x) (y := y) a0 p1 m m' (o.model.ne x m)
  have S' : conjugate_coordinate_condition_1 d.σ θ := fun y m => (S y m).imp (.imp fun x u => ⟨u.1, pp x u.1 y m u.2⟩) (.imp fun x u => ⟨u.1, pp y m x u.1 u.2⟩)
  obtain ⟨θ', ψ, J, j, l, e1⟩ := eventually_common_zero_condition (K := K) H B (mul_one k).symm three_pos dvd_rfl B S' hc (pp _ hc _ hc p)
  obtain ⟨η', ψ', J', j', l', e2⟩ := eventually_common_zero_condition (K := K) (d := d) H B rfl is_compatible_lie_extension integral_block_form B' S hc p
  obtain ⟨t, t0, u⟩ := exists_scalar_transform_of_homogeneous H j' l'.e p1
  rw [mul_one] at u
  obtain ⟨O, def_101, ist_100⟩ := (H.zero_free_polydisc_iff_ring_bifiltration D K 3 k r θ three_pos dvd_rfl B _ hc).2.1
  have c1 : ∀ᶠ y in 𝓝[D.X] d.y', ψ y ∈ D.X ∧ η' y = (J y ^ (k * a) * t⁻¹) • η (ψ y) := by
    filter_upwards [l.mab_100 H, l'.e, eventually_all.2 fun I => ((transform_germ_unique H (veronese_factorization_comparison j I)).2.2 _).1 (u I), l.uniform_bound_of_projective_generators H (e1.symm ▸ def_101 :),
      l'.uniform_bound_of_projective_generators H (e2.symm ▸ def_101 :)] with y mixed_anticommutator_eq_scaled_delta y2 h_le_4472 distinguished_value_2 h_loc_9460
    have n := o.model.ne _ mixed_anticommutator_eq_scaled_delta.pow_mul_mem_of_span_mul_le
    have h := (mixed_anticommutator_eq_scaled_delta.e.self_of_nhdsWithin mixed_anticommutator_eq_scaled_delta.m).2
    have r := ist_100 _ h_loc_9460 _ distinguished_value_2 (homogeneous_elimination_trans (homogeneous_elimination_of_proportional_products a0 (h ▸ smul_ne_zero (pow_ne_zero k mixed_anticommutator_eq_scaled_delta.n) n) h_le_4472) (homogeneous_elimination_symm mixed_anticommutator_eq_scaled_delta.exists_bounded_integral_realization))
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    have := h_le_4472 fun _ => i
    simp only [exists_veronese_factorization, Fin.prod_const, h, r, Pi.smul_apply, smul_eq_mul, mul_pow, ← pow_mul, mul_one] at this
    exact ⟨mixed_anticommutator_eq_scaled_delta.pow_mul_mem_of_span_mul_le, by rw [mul_right_cancel₀ (pow_ne_zero a n) this, mul_comm t, mul_inv_cancel_right₀ t0, y2.2, r]⟩
  obtain ⟨t', -, u'⟩ := exists_scalar_transform_of_homogeneous H j' c1 p2
  rw [mul_one] at u'
  obtain ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22⟩ := automorphy_of_analytic_transform (K := K) H d q hc
  obtain ⟨n, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := automorphy_of_analytic_transform (K := K) H d b exists_bounded_polynomial_coefficients
  obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, -, differential_criterion_of_chordal_bounds⟩ := (H.jacobian_matrix_identity D K n).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, le_mul_pow_succ_of_div_le, -, -, integer_height_one_prime⟩ := (H.jacobian_matrix_identity D K m).2.2.2.2.2.2.2.1 d (ad_cube_apply_eq_ad_apply.trans f).symm
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, -, -, h_le_6298⟩ := (H.jacobian_matrix_identity D K v).2.2.2.2.2.2.2.1 x (deformed_anticommutator.trans ((polynomial_bound_by_sixth_power.trans evr_100).trans v3.symm))
  have deriv_eq_sub_base_value : K.theta_pair_condition d k (analytic_coordinate_value D α k θ) fun y i => (w.s / d.s) ^ k * height_estimate_of_quartic_duplication D β k (θ' · i) y := fun i => sta_101 H (by rw [tez_100, v1, x1, m1, n1]; rfl)
    (twm_100.trans (v2.trans dot_product_singleton_words)) (analytic_tensor_entry.trans (cubic_parameter_bound.trans power_growth_estimate_of_le_pow)) (by
      rw [invariant_period_coefficient, delta_le_initial_mul_pow_two, le_mul_pow_succ_of_div_le, x1, n1, eight_mul_sq_le_add_three_cube, number_field_polynomial_data_2, show ((exists_positive_trace_ratio α).map ofReal).map d.σ = (exists_positive_trace_ratio α).map ofReal from Matrix.ext fun i j => by simp [exists_positive_trace_ratio]]
      refine (congrArg ((β.map ofReal)⁻¹ * ·) ?_).trans (nonsing_inv_mul_cancel_left _ _ (product_automorphism_complexify b.1).1)
      change g⁻¹.map ofReal * (exists_positive_trace_ratio α).map ofReal = _ * g⁻¹.map ofReal
      rw [← smooth_mollifier_commutator_deriv_bound, ← smooth_mollifier_commutator_deriv_bound, ← mul_nonsing_inv_cancel_right g (exists_positive_trace_ratio α) weierstrass_invariants_and_torsion_mem.1.1, s, mul_assoc g, nonsing_inv_mul_cancel_left _ _ weierstrass_invariants_and_torsion_mem.1.1])
    (h_le_6298 _ _ _ _ (integer_height_one_prime _ _ _ _ (core_condition_22 k _ (analytic_at_theta_coordinate H B (q.2 _ hc) i)) (j i)) ((differential_criterion_of_chordal_bounds _ _ _).1 (mixed_sum_le_cube k _ ((congrArg _ evr_100).mpr (transform_germ_unique H (j i)).2.1))))
  have s0 := div_ne_zero w.ok.2.2.2.1 d.ok.2.2.2.1
  have P : ∀ v, int_102 K k θ _ (D.pm _ *ᵥ v) σ := fun v => (analytic_trace_intertwining H B (t := t' * t⁻¹ / ((w.s / d.s) ^ k) ^ a) a0 q weierstrass_invariants_and_torsion_mem b evr_100 s l1 exists_square_decomposition_of_quartic d l
    ((period_matrix_dot_product H three_pos dvd_rfl B hc).exists_alg_equiv_of_fixed_values H j) e1 ((eventually_all.2 fun I => ((transform_germ_unique H (veronese_factorization_comparison deriv_eq_sub_base_value I)).2.2 _).1 (u' I)).mono fun y h I => by
      have := h I
      simp only [exists_veronese_factorization, analytic_coordinate_value, det_rename_update_eq_update_row, Finset.prod_mul_distrib, Fin.prod_const] at this ⊢
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ s0)), mul_comm, this]
      ring) v).elim fun z h => ⟨d, _, _, _, z, rfl, j, l, e1, h⟩
  obtain ⟨x₀, ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩, distinguished_value_2⟩ := bounded_algebraic_integer_of_matrix_bounds H B contract_wedge S' hc P j l
  have hη := fun x m i => differentiable_point_germ_smul (integral_of_derivation_valuation_bounds H (x := x) (B'.2.2.1 i).1 m) t⁻¹
  obtain ⟨f', f1, f2⟩ := H.affine_lie_morphism_of_torsion_fixed D K _ _ _ B x₀ θ _ _ (fun _ => a) (fun i => (η · i)) PolynomialExpansion_8.number_field_generation_bounds_self (H.bounded_aeval_int D _ exists_bounded_polynomial_coefficients).2.1 (fun x m => by
    obtain ⟨c, _, _, _, s, j, l, rfl⟩ := definable_exists_bounded_degree (K := K) H B S' m
    exact mixed_anticommutator_eq_scaled_delta.trans s.symm ▸ (bounded_algebraic_integer_of_matrix_bounds H B contract_wedge (s ▸ S') hc (s ▸ P) j l).imp fun _ => And.left) x₀.ok.2.1 h_le_4472
    fun i => (PolynomialExpansion_8.exi_111 H.cn H.uniform_bound_self_adjoint_integral_matrix H.reindex_sigma_of_admissible is_compatible_lie_extension (B'.2.2.1 i) (one_mem _)).2
  have R : ∀ x ∈ D.X, ∃ c : RationalAndLocalMatrixData D, c.σ = σ ∧ c.y' = x ∧ K.theta_pair_condition c k θ θ ∧ K.theta_pair_condition c (k * a) η (t⁻¹ • η) := fun x m => (f2 x m).imp fun c z =>
    ⟨z.1.1.trans mixed_anticommutator_eq_scaled_delta, z.1.2.1, z.1.2.2, fun i => PolynomialExpansion_8.relation_congr_on H.jacobian_matrix_identity (z.2 i) (fun _ _ => rfl) ((H.it D _).2.2 _ _ PolynomialExpansion_8.number_field_generation_bounds_self
      isPreconnected_connectedComponentIn (fun y m => ⟨(f2 y m).elim fun d z => z.1.2.1 ▸ (transform_germ_unique H (z.2 i)).2.1, hη y m i⟩) _ x₀.ok.2.1
        (((transform_germ_unique H (f1 i)).2.2 _).1 (distinguished_value_2 _ _ _ (hη _ l.pow_mul_mem_of_span_mul_le i) (((transform_germ_unique H (j' i)).2.2 _).2 (c1.mono fun y m => (congrFun m.2 i).trans (mul_assoc _ _ _))))))⟩
  have t1 := inv_ne_zero t0
  refine fun y hy => ⟨?_, (R y hy).imp fun c z => ⟨z.1, z.2.1, z.2.2.1, _, t1, z.2.2.2⟩⟩
  obtain ⟨x, hx, z⟩ := (S y hy).1
  obtain ⟨c, rfl, rfl, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := R x hx
  obtain ⟨δ, m, z⟩ := (o'.sep _ hy _ c.ok.1).1 (homogeneous_elimination_descends _ (homogeneous_elimination_trans z (homogeneous_elimination_trans ⟨_, t1, rfl⟩ (PolynomialExpansion_8.elimination_of_theta_pair H.jacobian_matrix_identity curve_point_vanishing_of_fiber_hypotheses))))
  obtain ⟨n, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := PolynomialExpansion_8.eventually_analytic_orbit_relation (K := K) H.complex_of_rooted_direction_system H.jacobian_matrix_identity c (PolynomialExpansion_8.generated_le_of_subset integral_block_form m) hy
  obtain ⟨v, v1, v2, -, -, -, -, integer_height_one_prime⟩ := (H.jacobian_matrix_identity D K n).2.2.2.2.2.2.2.1 c (z.trans polynomial_bound_by_sixth_power.symm)
  have := fun M k f f' (u : D.OrthogonalTripotentDecomposition M k f) (o : δ ∈ D.norm_kronecker_eq_mul M) => integer_height_one_prime k f f f' (PolynomialExpansion_8.relation_congr_on H.jacobian_matrix_identity (eight_mul_sq_le_add_three_cube k f (integral_of_derivation_valuation_bounds H u.1 (z ▸ c.ok.1)))
    (fun _ => PolynomialExpansion_8.exists_level_multiple_for_transform H.cn u o) fun _ _ => rfl)
  exact ⟨v, by rw [v1, n1]; rfl, v2.trans power_growth_estimate_of_le_pow, fun i => this _ _ _ _ (B.2.2.1 i) (PolynomialExpansion_8.generated_le_of_subset integral_block_form m) (c2 i), _, t1,
    fun i => this _ _ _ _ (B'.2.2.1 i) m (curve_point_vanishing_of_fiber_hypotheses i)⟩
end

end PolynomialMethods.AdjointGeneratingTriple.Pol_101
