import P.TrdegOfIndependentCoordinatePolynomial_M34713
import P.TendstoOfFlatValuationTransfer_M61722
import P.EventuallyScaleEstimateOfLiftAndShadow_M86213
import P.FrobeniusSemilinearGeneration_M84104

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.Int_100
open Matrix Complex finite_scale_index.IsHypersurfacePresentation finite_scale_index.H Filter Topology Metric
open MvPolynomial (eval)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data ArithmeticHypotheses complex_set_radius_condition homogeneous_pullback_vanishing exists_invariant_of_bounded_degree hol_101 Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings GeneratedSublattice IsFractionFieldImage group_map_condition Isr_100 IterateGrowthBounds wronskian_bounds_of_group_data complex_pair_condition arithmetic_zero_iff_eq chain_succ_iff add_nat_mem identity_mem_compatible exists_common_power_bound_of_two_le exists_uniform_exponential_scale)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
open PolynomialMethods.NumberFieldPolynomials_5 (norm_sq_mul_pow_le_sum_of_squares)
variable {D : IsHypersurfacePresentation} {c c₀ c₁ c₂ c₃ c₄ h_loc_8047 C : ℕ}
open Function.Periodic
def polynomial_auxiliary_data := norm_sq_mul_pow_le_sum_of_squares fun h : bounded_orbit_chart_condition => h
def hypersurface_coordinate_data (D : IsHypersurfacePresentation) := norm_sq_mul_pow_le_sum_of_squares fun h : local_valuation_condition_5 => mat_110 h D
def hypersurface_polynomial_family_1 (D : IsHypersurfacePresentation) := norm_sq_mul_pow_le_sum_of_squares fun h : analytic_derivative_hypothesis_2 => h D
def hypersurface_polynomial_family (D : IsHypersurfacePresentation) (c₀ : ℕ) := norm_sq_mul_pow_le_sum_of_squares fun h : analytic_regular_condition => h D c₀

theorem exists_bounded_analytic_parameter (two : norm_sq_mul_pow_le_sum_of_squares (fun h : SiegelGeometry.weighted_degree_sequence_condition.filtration_integrability_condition_1 => h) C) : norm_sq_mul_pow_le_sum_of_squares (fun h : uniform_orbit_representative_condition => h) (6 * C + 10) := by
  classical
  have cont_diff_at_smul_fderiv_apply := SiegelGeometry.weighted_degree_sequence_condition.arithmetic_estimate_of_core_hypotheses SiegelGeometry.weighted_degree_sequence_condition.analytic_induction_bound
  refine fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY h_loc_24771 hρ h_mem_439 ⟨q₀, hq₀⟩ hj => ?_
  have commuting_span_involution_bound : IterateGrowthBounds h S := ⟨fun p hp => (hc.mem p hp).1, polynomial_condition_after_extension g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := polynomial_continuation_holds g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ exists_invariant_of_bounded_degree S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [exists_invariant_of_bounded_degree]
  let act := principal_open_action hc hH b o
  let el : exists_invariant_of_bounded_degree S b o Set.univ → HasComplexityBound g := fun p => ⟨p.1.1, infDist p.1.1 (homogeneous_pullback_vanishing h b o), fun t => (σ p.1 t).1⟩
  let r : exists_invariant_of_bounded_degree S b o Set.univ → exists_invariant_of_bounded_degree S b o Set.univ → Prop := fun p q =>
    complex_pair_condition (homogeneous_pullback_vanishing h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : exists_invariant_of_bounded_degree S b o Set.univ) s, ArithmeticHypotheses (complex_pair_condition (homogeneous_pullback_vanishing h b o)) k x.1.1 s →
      ∃ y : exists_invariant_of_bounded_degree S b o Set.univ, y.1.1 = s ∧ ArithmeticHypotheses r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, arithmetic_zero_iff_eq.1 hs, arithmetic_zero_iff_eq.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := chain_succ_iff.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.mem_place_ideal_iff hP hn)⟩, rfl, chain_succ_iff.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, pol_110, -, combined_bound_eq⟩ := h_mem_439 b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (exists_invariant_of_bounded_degree S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : exists_invariant_of_bounded_degree S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) pol_110, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : exists_invariant_of_bounded_degree S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := cont_diff_at_smul_fderiv_apply Γ (exists_invariant_of_bounded_degree S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ wronskian_bounds_of_group_data (homogeneous_pullback_vanishing h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_loc_24771 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' commuting_span_involution_bound hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := combined_bound_eq q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨extend_with_witnesses, G2⟩ := key
  have adj : ∀ x y, r x y → SplitLieQuotient (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, ArithmeticHypotheses r k f₀ (γ • x) → ArithmeticHypotheses SplitLieQuotient (k + 1) (el f₀) ((el x).aeval_preserves_congruence γ.1) :=
    fun k γ x a => chain_succ_iff.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (extend_with_witnesses.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : EquivariantFiltrationFamily g e => act_on_analytic_coordinates γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩
theorem polynomial_bound_of_filtration_integrability (two : norm_sq_mul_pow_le_sum_of_squares (fun h : SiegelGeometry.weighted_degree_sequence_condition.filtration_integrability_condition_1 => h) C) : polynomial_auxiliary_data (6 * C + 10) :=
  fun g d e _ _ h Δ S Γ b o ρ Y hc hS h1 h2 a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight =>
  exists_bounded_analytic_parameter two g d e h S Γ b o ρ Y hc (analytic_condition_of_invariant_open hc) a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight (homogeneous_frobenius_lift g d e h Δ S Γ b o hc (analytic_condition_of_invariant_open hc) hS h1 h2)
theorem polynomial_property_of_finite_data (h : PolynomialMethods.H.reduction_witness_predicate D c) : hypersurface_coordinate_data D c := fun g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact eqv_mono (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.ana_103 j).comp ha.2.1 ha.2.2) t b)
theorem scaled_polynomial_bound_of_finite_data (hc : PolynomialMethods.H.reduction_witness_predicate D c) : hypersurface_polynomial_family_1 D (6 * c) := by
  have un := finite_matrix_of_differential_bound
  obtain ⟨c', he⟩ := valuation_aeval_eq_one_map D
  refine fun m β T mp ana_103 m0 integral_base_of_positive_level p => ?_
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
theorem exists_uniform_polynomial_exponent_1 (c₁ C c₀ : ℕ) : norm_sq_mul_pow_le_sum_of_squares (fun _ : True => exists_common_power_bound_of_two_le c₁ C c₀) (3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀) := by
  refine fun X hX => ⟨?_, ?_⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]
theorem differential_extension_of_residue_data (differential_extension_condition_holds : holds_after_finite_extension.differential_extension_condition_2) (ind : SiegelGeometry.weighted_degree_sequence_condition.analytic_differentiability_condition_3) (bp : norm_sq_mul_pow_le_sum_of_squares (fun h : SiegelGeometry.weighted_degree_sequence_condition.analytic_derivative_condition_6 => h) c₁) (short : polynomial_auxiliary_data C) (ch : PolynomialMethods.H.finite_index_family D c₂)
    (hf : hypersurface_coordinate_data D c₃) (constant_prod_pow_pred_eq_one : hypersurface_polynomial_family_1 D c₄) (hc : norm_sq_mul_pow_le_sum_of_squares (fun _ : True => exists_common_power_bound_of_two_le c₁ (c₂ * (C + 1) + c₃ + 2 * c₄ + C) c₀) c) :
    hypersurface_polynomial_family D c₀ c := by
  classical
  refine fun g R d e _ _ X h S Γ hX log_height_le_of_size_bound hz hS hcon h4 hO hA => ?_
  have hH := analytic_condition_of_invariant_open hS
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := hc X hX
  obtain ⟨r, ε, a, o, Δ, hr, hε, eva_108, hD, ho, hfin, hnon, hcard, hsep, log_height_rat_cast_le_1⟩ :=
    bp d h X hX log_height_le_of_size_bound (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := eva_108 a (mem_ball_self hε) I identity_mem_compatible
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_le_6454 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_loc_2816, hc0, hR, hk, h_loc_17868, hgen, hrep⟩ := short _ _ e _ Δ S Γ _ o _ (X ^ (c₁ + 1)) hS hcon.isPreconnected hD ho
    hfin hnon hsep (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_le_6454))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (differential_extension_condition_holds _ _ e _ S Γ hS hcon.nonempty _ hb)
  have h_le_5584 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  obtain ⟨V, n1, h_loc_19596, hV2, hV4, h_le_924⟩ : ∃ V, 3 * V ≤ X ^ c ∧ (k : ℝ) ≤ V ∧ c₂ * ((k : ℝ) + 1) + c₃ ≤ V ∧ c₄ * (X + 1) ≤ V ∧
      X + X ^ c₁ ≤ V := by
    refine ⟨_, n1, ?_⟩
    generalize (X ^ (c₁ + 1)) ^ 3 = Z at h_le_5584 hk
    have z : 1 ≤ Z := by linarith
    have a1 : c₂ * ((k : ℝ) + 1) ≤ c₂ * ((C + 1) * Z) := mul_le_mul_of_nonneg_left (by linarith) c₂.cast_nonneg
    have a2 : (c₃ : ℝ) ≤ c₃ * Z := le_mul_of_one_le_right c₃.cast_nonneg z
    have a3 : c₄ * (X + 1) ≤ c₄ * (2 * Z) := mul_le_mul_of_nonneg_left (by linarith) c₄.cast_nonneg
    have p1 : 0 ≤ c₂ * ((C + 1) * Z) := by positivity
    have p2 : 0 ≤ c₃ * Z := by positivity
    have projection_eq_of_bracket_eq_zero : 0 ≤ c₄ * (2 * Z) := by positivity
    have transpose_mul_form_eq_form_mul : 0 ≤ C * Z := by positivity
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  generalize X ^ c = W at n1 power_growth_estimate_of_le_pow ⊢
  have hV0 := (Real.exp_pos V).le
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_le_5871 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have prime_measure_eq_4 : (2 : ℝ) ^ (c₂ * (k + 1)) * 2 ^ c₃ ≤ Real.exp V := by
    rw [← pow_add, ← one_add_one_eq_two]; exact exists_binomial_remainder zero_le_one (by push_cast; linarith)
  have hm : ∀ p ∈ S, ∀ j, R.pt j p.2.1 ∈ D.X := fun p hp j => (R.mem j _ (hH p hp)).1
  have hact : ∀ p ∈ S, ∀ γ j, R.pt j (act_on_analytic_coordinates γ p.2.1) = arithmeticAction_1 (R.ρ j γ).1 (R.pt j p.2.1) := fun p hp γ j => (R.mem j _ (hH p hp)).2 γ
  have hch : ∀ a', ArithmeticHypotheses SplitLieQuotient k a₀ a' → ∀ j, Eqv D (2 ^ (c₂ * (k + 1))) (R.pt j (a₀.β 0)) (R.pt j (a'.β a'.c)) := fun a' s j =>
    hc0 ▸ ((ch g R k a₀ h_loc_2816).1 a' s).2 _ (mem_closedBall_self (half_pos ((ch g R k a₀ h_loc_2816).1 a' s).1.1).le) j
  obtain ⟨h_loc_13854, h₀⟩ := h_loc_17868 0 (mem_ball_self h_loc_2816.1)
  obtain ⟨ε', hε', h_loc_19040⟩ := mab_100 hS hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have h_loc_11986 := eva_108 y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : difference_eq_sum_self_pairings r y I ∈ ball (difference_eq_sum_self_pairings r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_le_2507, h_loc_19016⟩ := exists_integral_commutator_expansion _ d e _ S Γ X r y hS hO h_loc_11986
  obtain ⟨T₀, hT₀, hTS, h_loc_20086⟩ := hO (difference_eq_sum_self_pairings r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, PolynomialIdentityWitness S r y β ∧ β I = exists_rational_matrix_polynomials γ (T₀.equivFin.symm i).1 ∧
      ∀ j, Eqv D (Real.exp V) (R.pt j (a₀.β 0)) (R.pt j (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', a'', hq', evr_100, blm_100, t, def_100, par_102⟩ := h_loc_19040 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_le_2507 I identity_mem_compatible _ (hS.der_100 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, fun j => ?_⟩
    have e2 := hch a' hst j
    have finite_prime_condition_of_max_valuation_diff := arithmetic_action_preserves_equiv_1 (R.ρ j γ) (hf g R a'' evr_100 t def_100 j)
    rw [blm_100, par_102, ← hact _ hq', ← hact _ hq, ← e0] at finite_prime_condition_of_max_valuation_diff
    rw [e1]
    exact eqv_mono (hm _ h₀ j) (hm _ (hS.der_100 γ hγ _ hq) j) prime_measure_eq_4 (equiv_trans_1 (by positivity) (by positivity) e2 finite_prime_condition_of_max_valuation_diff)
  choose β γ hγ hβ h_mem_2042 h_loc_3863 using h1
  have h2 := fun i => (h_loc_19016 _ (hβ i)).2
  choose eve_101 T hT hp0 hpX hper using h2
  have hM := fun i j => constant_prod_pow_pred_eq_one (eve_101 i) (fun u => R.pt j (β i u).1) (R.ρ j (T i)) (fun u hu => hm _ ((hβ i).2 u hu) j)
    ((R.ana_103 j).comp (analytic_on_nhd_fst (hβ i).1) fun u hu => hH _ ((hβ i).2 u hu)) (hp0 i) (h4 _ (hT i) j) fun u hu => by
      beta_reduce
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) (T i) j
  have hs₀ : ∀ j, R.pt j (a₀.β 0) ∈ D.X := hm _ h₀
  refine ⟨r, y, T₀.card, β, eve_101, fun i => ⟨T i, hT i⟩, _, a₀,
    ⟨hind, hr, h_loc_11986, hT₀, hβ, fun β' hβ' => ?_, h_le_2507, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => (hM i j).1, fun i j => (hM i j).2.1, fun i j => (hM i j).2.2.1⟩,
    ⟨by linarith, ⟨hS, hcon⟩, h4, hgen, ⟨h_loc_2816, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, fun t ht =>
      (h_loc_17868 t ht).elim fun _ h => ⟨_, h, rfl⟩⟩, ⟨k, by linarith, fun δ hδ => hδ⟩, fun δ hδ j => ?_, fun m Q hQ h_loc_17958 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I identity_mem_compatible
    obtain ⟨δ, hδ, hmem⟩ := h_loc_20086 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (h_loc_19016 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_mem_2042, Equiv.symm_apply_apply, ← action_mul_apply_of_mem_weight_submonoid _ _ _ (hH _ hq), inverse_matrix_transform_cancel _ _ (hH _ hq)]
  · have e2 : Eqv D _ _ (R.pt j (act_on_analytic_coordinates δ.1 (a₀.β a₀.c))) := hch _ hδ j
    rw [hc0, hact _ h₀] at e2
    exact eqv_mono (hs₀ j) (matrix_action_mem_of_maps_le _ (hs₀ j)) ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)).trans
      (prime_measure_eq_4.trans (Real.exp_le_exp.2 (by linarith)))) e2
  · obtain ⟨ξ, hξ⟩ := h_loc_17868 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨N, a1, a3⟩ := (hA _ (by linarith) _ hξ (log_height_rat_cast_le_1 m Q hQ h_loc_17958)).1
    exact ⟨N, a1, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := log_height_rat_cast_le_1 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, m, hα⟩ := (hA _ hx0 _ h₀ this).2
    exact ⟨⟨α, m⟩, hα.trans (Real.exp_le_exp.2 power_growth_estimate_of_le_pow)⟩
  · have h_mem_2399 := hm _ ((hβ i).2 I identity_mem_compatible) j
    have hp : ((eve_101 i : ℝ) + 2) ^ c₄ ≤ Real.exp V := by
      rw [← one_add_one_eq_two, ← add_assoc]
      exact exists_binomial_remainder (by positivity) ((mul_le_mul_of_nonneg_left (by linarith [hpX i]) c₄.cast_nonneg).trans hV4)
    exact ⟨eqv_mono (hs₀ j) (matrix_action_mem_of_maps_le _ (hs₀ j)) hVW (equiv_trans_1 (by positivity) hV0 (equiv_trans_1 hV0 hV0 (h_loc_3863 i j) (eqv_mono h_mem_2399
      (matrix_action_mem_of_maps_le _ h_mem_2399) hp (hM i j).2.2.2.1)) (arithmetic_action_preserves_equiv_1 _ (is_symm_smul_single_zero (h_loc_3863 i j)))), fun b hb => eqv_mono (hs₀ j) hb.1 h_le_5871
      (equiv_trans_1 hV0 hV0 (h_loc_3863 i j) (eqv_mono h_mem_2399 hb.1 hp ((hM i j).2.2.2.2 b hb)))⟩
end finite_scale_index.lie_matrix_subgroup.Int_100
