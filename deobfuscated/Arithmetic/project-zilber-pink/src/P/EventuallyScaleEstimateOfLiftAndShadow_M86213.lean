import P.ExistsUniformValuationBoundOfIsAlgebra_M06671

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.Int_100
open Matrix Complex finite_scale_index.IsHypersurfacePresentation finite_scale_index.H Filter Topology Metric
open MvPolynomial (eval)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data ArithmeticHypotheses complex_set_radius_condition homogeneous_pullback_vanishing exists_invariant_of_bounded_degree hol_101 Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings GeneratedSublattice IsFractionFieldImage group_map_condition Isr_100 add_nat_mem identity_mem_compatible)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
open Function.Periodic
variable {D : IsHypersurfacePresentation}

theorem exists_theta_mem_mul_with_smul_identity {m : ℝ} (hm : 0 < m) {q : ℂ} (h : q ∈ ball (0 : ℂ) 1) (h0 : q ≠ 0) : ∃ u ∈ matrix_point_compatibility, qParam m u = q :=
  ⟨_, (norm_qParam_lt_iff hm 0 _).1 (by rw [qParam_right_inv hm.ne' h0]; simpa using h), qParam_right_inv hm.ne' h0⟩

theorem filtered_independent_frame {m C : ℝ} (hm : 0 < m) {f : ℂ → ℂ} (d : ∀ u ∈ matrix_point_compatibility, DifferentiableAt ℂ f u) (p : ∀ u ∈ matrix_point_compatibility, f (u + m) = f u)
    (b : ∀ u ∈ matrix_point_compatibility, ‖f u‖ ≤ C) : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ ∀ u ∈ matrix_point_compatibility, F (qParam m u) = f u := by
  have valuation_bound_polynomial_eval : Function.Periodic (matrix_point_compatibility.indicator f) m := fun u => by
    have e : u + m ∈ matrix_point_compatibility ↔ u ∈ matrix_point_compatibility := by simp [matrix_point_compatibility]
    by_cases h : u ∈ matrix_point_compatibility
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e.2 h), p u h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt e.1 h)]
  have d' : ∀ u ∈ matrix_point_compatibility, DifferentiableAt ℂ (matrix_point_compatibility.indicator f) u := fun u h => (d u h).congr_of_eventuallyEq
    (((isOpen_lt continuous_const continuous_im).eventually_mem h).mono fun _ h => Set.indicator_of_mem h f)
  have ev : ∀ᶠ z in comap im atTop, z ∈ matrix_point_compatibility := preimage_mem_comap (Ioi_mem_atTop 0)
  refine ⟨cuspFunction m (matrix_point_compatibility.indicator f), fun q h => DifferentiableAt.differentiableWithinAt ?_,
    fun u h => (eq_cuspFunction hm.ne' valuation_bound_polynomial_eval u).trans (Set.indicator_of_mem h f)⟩
  by_cases h0 : q = 0
  · exact h0 ▸ differentiableAt_cuspFunction_zero hm valuation_bound_polynomial_eval (ev.mono d') (Asymptotics.IsBigO.of_bound C (ev.mono fun z h => by
      rw [Set.indicator_of_mem h, Pi.one_apply, norm_one, mul_one]; exact b z h))
  · obtain ⟨u, hu, rfl⟩ := exists_theta_mem_mul_with_smul_identity hm h h0
    exact differentiableAt_cuspFunction hm.ne' valuation_bound_polynomial_eval (d' u hu)

theorem punctured_disc_mem_at_zero {N : ℕ} {Ω : Set (Fin N → ℂ)} (o : IsOpen Ω) (c : Convex ℝ Ω) {F : ℂ → Fin N → ℂ}
    (d : DifferentiableOn ℂ F (ball 0 1)) (m : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → F q ∈ Ω) : F 0 ∈ Ω := by
  by_contra n
  obtain ⟨l, hl⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) c o n
  have b : ∀ᶠ q in 𝓝 (0 : ℂ), q ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ one_pos
  have k : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → ‖cexp (l (F q))‖ < ‖cexp (l (F 0))‖ := fun q h h0 => by
    rw [norm_exp, norm_exp]; exact Real.exp_lt_exp.2 (hl _ (m q h h0))
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := ((((norm_eventually_eq_of_isLocalMax (f := fun q => cexp (l (F q))) (b.mono fun q h =>
    (l.differentiableAt.comp q (d.differentiableAt (isOpen_ball.mem_nhds h))).cexp) (b.mono fun q h => by
      by_cases h0 : q = 0
      exacts [h0 ▸ le_rfl, (k q h h0).le])).and b).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  exact (k q h2 h3).ne h1

theorem eve_101 {m : ℝ} (hm : 0 < m) {β : ℂ → complex_coordinate_condition D.n ℝ} (mp : Set.MapsTo β matrix_point_compatibility D.X)
    (ana_103 : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) matrix_point_compatibility) (p : ∀ u ∈ matrix_point_compatibility, β (u + m) = β u) :
    ∃ β' : ℂ → complex_coordinate_condition D.n ℝ, Set.MapsTo β' (ball 0 1) D.X ∧ AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β' u)) (ball 0 1) ∧
      ContinuousAt β' 0 ∧ ∀ u ∈ matrix_point_compatibility, β' (qParam m u) = β u := by
  obtain ⟨c⟩ := analytic_condition_of_graded_generators D
  obtain ⟨G, -, hG⟩ := holds_after_finite_extension.AnalyticMap_3.left c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  choose F d hF using fun i => filtered_independent_frame (f := fun u => G (D.co D.y₀ (β u)) i) (C := C) hm (fun u h =>
    differentiableAt_pi.1 ((holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials G _).comp (ana_103 u h)).differentiableAt i) (fun u h => by rw [p u h]) fun u h => by
      rw [hG _ (mp h)]; exact (norm_le_pi_norm _ i).trans (hC _ (c.bij.2 _ (mp h)).1)
  have e : ∀ u ∈ matrix_point_compatibility, (fun i => F i (qParam m u)) = c.cd (β u) := fun u h => (funext fun i => hF i u h).trans (hG _ (mp h))
  have d' : DifferentiableOn ℂ (fun q i => F i q) (ball 0 1) := differentiableOn_pi.2 d
  have m1 : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → (fun i => F i q) ∈ c.Ω := fun q h h0 => by
    obtain ⟨u, hu, rfl⟩ := exists_theta_mem_mul_with_smul_identity hm h h0
    exact e u hu ▸ (c.bij.2 _ (mp hu)).1
  have dot_product_singleton_words : ∀ q ∈ ball (0 : ℂ) 1, (fun i => F i q) ∈ c.Ω := fun q h => by
    by_cases h0 : q = 0
    exacts [h0 ▸ punctured_disc_mem_at_zero c.op.1 c.op.2.1 d' m1, m1 q h h0]
  have a := d'.analyticOnNhd isOpen_ball
  exact ⟨fun q => c.pt fun i => F i q, fun q h => (c.bij.1 _ (dot_product_singleton_words q h)).1, AnalyticOnNhd.congr isOpen_ball
    (fun q h => (holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials c.B.mulVecLin _).comp (a q h)) fun q h => (holds_after_finite_extension.AnalyticMap_3.lower_right_block c (dot_product_singleton_words q h)).symm,
    ContinuousAt.comp (f := fun q i => F i q) (c.ana_103.1 _ (dot_product_singleton_words 0 (mem_ball_self one_pos))).continuousAt
      (a 0 (mem_ball_self one_pos)).continuousAt, fun u h => by beta_reduce; rw [e u h, (c.bij.2 _ (mp h)).2.1]⟩

theorem finite_normalized_inverse_matrices (n : ℕ) (B : ℝ) : {A : transform_compatible n ℤ | has_normalized_inverse_data B A}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => (isCompact_closedBall (0 : ℤ) B).finite_of_discrete).subset
    fun _ h i j => mem_closedBall_zero_iff.2 (h i j)

theorem constant_prod_pow_pred_eq_one : paired_representation_derivative_condition := fun _ _ us eq un D => by
  obtain ⟨c, hc⟩ := us D
  obtain ⟨c', he⟩ := eq D
  refine ⟨6 * c, fun m β T mp ana_103 m0 integral_base_of_positive_level p => ?_⟩
  have ha : ∀ (Y δ κ : ℝ) t, 0 < δ → ‖t - Y * I‖ ≤ Y - δ → Y ≤ κ * δ → Eqv D (κ ^ c) (β (Y * I)) (β t) := fun Y δ κ t h1 h2 h3 => by
    have s : ball (Y * I) Y ⊆ matrix_point_compatibility := fun u h => by
      have := (abs_lt.1 ((abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 h))).1
      simpa [matrix_point_compatibility] using this
    have b : t ∈ ball (Y * I) Y := mem_ball_iff_norm.2 (by linarith)
    have pol_105 := pos_of_mem_ball b
    exact eqv_mono (mp (s (mem_ball_self pol_105))) (mp (s b)) (pow_le_pow_left₀ (div_nonneg pol_105.le (by linarith))
      ((div_le_div_of_nonneg_left pol_105.le h1 (by linarith)).trans ((div_le_iff₀ h1).2 h3)) c) (hc β _ Y (mp.mono_left s) (ana_103.mono s) t b)
  have E : ∀ x : ℕ, Eqv D ((x + 2) ^ (6 * c)) (β I) (β (I + x)) := fun x => by
    have x0 : (0 : ℝ) ≤ x := x.cast_nonneg
    have k : ∀ z : ℝ, z ^ 2 ≤ x ^ 2 → Eqv D (((x + 2) ^ 3) ^ c) (β ((x ^ 2 + 1 : ℝ) * I)) (β (I + z)) := fun z h =>
      ha _ (1 / 2) _ _ one_half_pos ((abs_le_of_sq_le_sq' (by
        rw [Complex.sq_norm, normSq_apply]
        simp only [sub_re, add_re, I_re, ofReal_re, mul_re, ofReal_im, I_im, sub_im, add_im, mul_im]
        nlinarith) (by nlinarith)).2) (by nlinarith [pow_nonneg x0 3])
    have := equiv_trans_1 (by positivity) (by positivity) (is_symm_smul_single_zero (k 0 (by simp))) (k x le_rfl)
    rwa [ofReal_zero, add_zero, ofReal_natCast, ← mul_pow, ← pow_add, ← pow_mul] at this
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ n : ℕ, ∀ u ∈ matrix_point_compatibility, β (u + (n * m : ℕ)) = arithmeticAction_1 (T ^ n).1 (β u) := fun n u h => by
    induction n with
    | zero => rw [zero_mul, Nat.cast_zero, add_zero]; exact (one_matrix_action _).symm
    | succ n ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, p _ (add_nat_mem u h _), ih, pow_succ']; exact (matrix_mul_action_eq_comp_apply _ _ _).symm
  have i0 := mp identity_mem_compatible
  have rc : plane_map_condition D β → T = 1 := fun ⟨B, h⟩ => by
    obtain ⟨B', evr_100, blm_100, def_100⟩ : ∃ B' : ℝ, 2 ≤ B' ∧ 2 ^ c ≤ B' ∧ B ≤ B' :=
      ⟨max 2 (max (2 ^ c) B), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
    obtain ⟨y, ⟨γ, g1, g2⟩, mixed_anticommutator_eq_scaled_delta⟩ := (h.and_eventually (eventually_gt_atTop
      (2 * ((finite_normalized_inverse_matrices D.n (B' ^ c')).toFinset.card * m : ℕ) : ℝ))).exists
    have frame_residual : 0 < y := lt_of_le_of_lt (by positivity) mixed_anticommutator_eq_scaled_delta
    have chart_measure_element : (y : ℂ) * I ∈ matrix_point_compatibility := by simpa [matrix_point_compatibility] using frame_residual
    lift γ to D.norm_kronecker_eq_mul 3 using g1
    obtain ⟨j, -, k, -, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (_ + 1))
      (t := (finite_normalized_inverse_matrices D.n (B' ^ c')).toFinset) (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
      (f := fun j => (γ * T ^ j * γ⁻¹).1.1) fun j hj => by
        have l : ((j * m : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (Nat.mul_le_mul_right m (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
        have := arithmetic_action_preserves_equiv_1 γ (ha y (y / 2) 2 (y * I + (j * m : ℕ)) (by positivity) (by
          rw [add_sub_cancel_left, norm_natCast]; linarith) (by linarith))
        exact (finite_normalized_inverse_matrices _ _).mem_toFinset.2 ((((((he _ (matrix_action_mem_of_maps_le γ (mp chart_measure_element))).2 _ (matrix_action_mem_of_maps_le γ (mp (add_nat_mem _ chart_measure_element _)))).2 _ this).2 B' evr_100 blm_100
          (g2.trans def_100)).2 _ (γ * T ^ j * γ⁻¹).2 (by
            rw [exists_uniform_valuation_bound_of_is_algebraic j _ chart_measure_element, Subgroup.coe_mul, Subgroup.coe_mul, matrix_mul_action_eq_comp_apply, matrix_mul_action_eq_comp_apply, Subgroup.coe_inv, inverse_action_action])).1)
    obtain ⟨C, hC⟩ := ((not_not.1 (mt injective_pow_iff_not_isOfFinOrder.2 fun i => ne (i (mul_left_cancel (mul_right_cancel
      (Subtype.ext (Units.ext e) : γ * T ^ j * γ⁻¹ = γ * T ^ k * γ⁻¹)))))).finite_powers.image
        fun A : D.norm_kronecker_eq_mul 3 => ‖fun i j => A.1.1 i j‖).bddAbove
    exact Subtype.ext (Units.ext ((un _ T.1.1 C 0 integral_base_of_positive_level fun n i j => by
      rw [pow_zero, mul_one]
      exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (T ^ n).1.1 i j) i)).trans (hC ⟨_, ⟨n, rfl⟩, rfl⟩)).2 rfl))
  have valuation_bound_polynomial_eval : T = 1 → ∃ b, TwoPointTestFunction D β b ∧ Eqv D ((m + 2) ^ (6 * c)) (β I) b := fun h => by
    have m1 : (0 : ℝ) < m := Nat.cast_pos.2 m0
    obtain ⟨β', a1, a2, a3, le_one_sub_inv_mul⟩ := eve_101 m1 mp ana_103 fun u hu => (p u hu).trans (h ▸ one_matrix_action _)
    have z := a1 (mem_ball_self one_pos)
    refine ⟨β' 0, ⟨z, (a3.tendsto.comp (((qParam_tendsto m1).mono_right nhdsWithin_le_nhds).comp (tendsto_comap_iff.2
      (tendsto_id.congr fun y => by simp)))).congr' ((eventually_gt_atTop 0).mono fun y h => le_one_sub_inv_mul _ (by simpa [matrix_point_compatibility] using h))⟩, ?_⟩
    have bracket_quadratic_form_le := norm_qParam_lt_one m1 identity_mem_compatible
    have := hc β' 0 1 a1 a2 _ (mem_ball_zero_iff.2 bracket_quadratic_form_le)
    rw [le_one_sub_inv_mul _ identity_mem_compatible, sub_zero] at this
    refine eqv_mono i0 z ((pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) ?_ c).trans (pow_le_pow_right₀ (by linarith)
      (by omega))) (is_symm_smul_single_zero this)
    have k : ‖qParam m I‖ * (1 / m + 1) ≤ 1 := by
      rw [norm_qParam, I_im, mul_one]
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← add_div]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_gt_three]) m1.le)
    rw [div_add_one m1.ne', ← mul_div_assoc, div_le_one m1] at k
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨(un _ T.1.1 ((‖β I‖ + (m + 2) ^ (6 * c) + 2) ^ c') (6 * c * c') integral_base_of_positive_level fun n => ?_).1, fun h => (valuation_bound_polynomial_eval h).imp fun _ h => h.1,
    rc, p I identity_mem_compatible ▸ E m, fun b hb => ?_⟩
  · have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have m1 : (0 : ℝ) ≤ m := m.cast_nonneg
    have n1 : (1 : ℝ) ≤ (n + 1) ^ (6 * c) := one_le_pow₀ (by linarith)
    have power_growth_estimate_of_le_pow : (0 : ℝ) ≤ (m + 2) ^ (6 * c) := by positivity
    have polynomial_bound_by_sixth_power := norm_nonneg (β I)
    have eight_mul_sq_le_add_three_cube := le_mul_of_one_le_right (show 0 ≤ ‖β I‖ + (m + 2) ^ (6 * c) + 2 by positivity) n1
    rw [pow_mul _ (6 * c), ← mul_pow]
    refine ((((((he _ i0).2 _ (mp (add_nat_mem _ identity_mem_compatible _))).2 _ (E (n * m))).2 _ (le_trans (by linarith) eight_mul_sq_le_add_three_cube) ?_
      (le_trans (by linarith) eight_mul_sq_le_add_three_cube)).2 _ (T ^ n).2 (exists_uniform_valuation_bound_of_is_algebraic n I identity_mem_compatible)).1 :)
    calc _ ≤ (((m : ℝ) + 2) * (n + 1)) ^ (6 * c) := pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨b', h1, h2⟩ := valuation_bound_polynomial_eval (rc ⟨‖b‖ + 1, ((hb.2.norm.eventually_lt_const (lt_add_one _)).mono fun y h =>
      ⟨1, one_mem _, by rw [one_matrix_action]; exact h.le⟩).frequently⟩)
    exact tendsto_nhds_unique h1.2 hb.2 ▸ h2

end finite_scale_index.lie_matrix_subgroup.Int_100
