import P.ExistsIntegralCommutatorExpansion_M81285
import P.ExistsFractionOfAdjoinEq_M67010
import P.ExistsUniformResidueBound_M58449
import P.ExistsIntegralAdjointSeparator_M62955
import P.LieNormBound_M15518
import P.OneMatrixAction_M12715
import P.ExistsAuxiliaryPolynomialDegreeBound_M86458

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.Int_100
open Matrix Complex finite_scale_index.IsHypersurfacePresentation finite_scale_index.H Filter Topology Metric
open MvPolynomial (eval)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data ArithmeticHypotheses complex_set_radius_condition homogeneous_pullback_vanishing exists_invariant_of_bounded_degree hol_101 Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings GeneratedSublattice IsFractionFieldImage group_map_condition Isr_100 arithmetic_zero_iff_eq chain_succ_iff arithmetic_hypotheses_one_iff)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition)
open finite_scale_index.N (ProductFieldAutomorphism)
open finite_scale_index.L (exists_congruent_lift_of_small_coordinates)
variable {D : IsHypersurfacePresentation} {y y' y'' : complex_coordinate_condition D.n ℝ} {κ κ' : ℝ} {a a' : transform_compatible D.n ℝ}

theorem deriv_eval_eq_sum_linear_coeff_mul_deriv (h : y ∈ D.X) : (D.exists_exponential_summability y).PosDef := (L.mem_homogeneous_system_1 h).2
theorem dot_mul_vec_nonneg_of_mem (h : y ∈ D.X) (x : complex_coordinate_condition D.n ℝ) : 0 ≤ x ⬝ᵥ D.exists_exponential_summability y *ᵥ x :=
  let ⟨_, s0, hs⟩ := holds_after_finite_extension.AnalyticMap_3.involution_compression (deriv_eval_eq_sum_linear_coeff_mul_deriv h); (mul_nonneg s0.le (sq_nonneg _)).trans (hs x)
theorem equiv_one_refl : Eqv D 1 y y := fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩
theorem is_symm_smul_single_zero (h : Eqv D κ y y') : Eqv D κ y' y := fun x => (h x).symm
theorem eqv_mono (m : y ∈ D.X) (m' : y' ∈ D.X) (l : κ ≤ κ') (h : Eqv D κ y y') : Eqv D κ' y y' := fun x =>
  ⟨(h x).1.trans (mul_le_mul_of_nonneg_right l (dot_mul_vec_nonneg_of_mem m x)), (h x).2.trans (mul_le_mul_of_nonneg_right l (dot_mul_vec_nonneg_of_mem m' x))⟩
theorem equiv_trans_1 (k : 0 ≤ κ) (k' : 0 ≤ κ') (h : Eqv D κ y y') (h' : Eqv D κ' y' y'') : Eqv D (κ * κ') y y'' := fun x =>
  ⟨(h' x).1.trans ((mul_le_mul_of_nonneg_left (h x).1 k').trans_eq (by ring)),
    (h x).2.trans ((mul_le_mul_of_nonneg_left (h' x).2 k).trans_eq (by ring))⟩
theorem quadratic_form_change_basis (h : ProductFieldAutomorphism D a) (y x : complex_coordinate_condition D.n ℝ) : x ⬝ᵥ D.exists_exponential_summability (a *ᵥ y) *ᵥ x = (a⁻¹ *ᵥ x) ⬝ᵥ D.exists_exponential_summability y *ᵥ (a⁻¹ *ᵥ x) := by
  rw [analytic_on_complex_ball.P.form_matrix_transform h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
theorem eqv_mul_vec (h : ProductFieldAutomorphism D a) (e : Eqv D κ y y') : Eqv D κ (a *ᵥ y) (a *ᵥ y') := fun x => by
  rw [quadratic_form_change_basis h, quadratic_form_change_basis h]; exact e _
theorem finite_family_of_level {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul 3) : differential_height_family_condition D (exists_congruent_lift_of_small_coordinates ℝ γ) :=
  have k := (((L.canonical_heights D 3).1 γ).1 h).1
  ⟨⟨isUnit_det_of_right_inverse (L.lift_mul_inv_and_inv_mul γ).1, L.mul_ad_eq_ad_mul k⟩, fun y hy => k.2.subset ⟨y, hy, rfl⟩⟩
theorem matrix_action_mem_of_maps_le (γ : D.norm_kronecker_eq_mul 3) (h : y ∈ D.X) : arithmeticAction_1 γ.1 y ∈ D.X := (finite_family_of_level γ.2).2 y h
theorem arithmetic_action_preserves_equiv_1 (γ : D.norm_kronecker_eq_mul 3) (e : Eqv D κ y y') : Eqv D κ (arithmeticAction_1 γ.1 y) (arithmeticAction_1 γ.1 y') := eqv_mul_vec (finite_family_of_level γ.2).1 e
theorem matrix_mul_action_eq_comp_apply {n : ℕ} (γ δ : matrix_transformation_group n) (y : complex_coordinate_condition n ℝ) : arithmeticAction_1 (γ * δ) y = arithmeticAction_1 γ (arithmeticAction_1 δ y) :=
  (congrArg (· *ᵥ y) (L.lift_mul_eq_lift_add γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem one_matrix_action {n : ℕ} (y : complex_coordinate_condition n ℝ) : arithmeticAction_1 1 y = y := (congrArg (· *ᵥ y) L.matrix_lift_one).trans (one_mulVec y)
theorem inverse_action_action {n : ℕ} (γ : matrix_transformation_group n) (y : complex_coordinate_condition n ℝ) : arithmeticAction_1 γ⁻¹ (arithmeticAction_1 γ y) = y := by rw [← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action]
theorem trdeg_of_independent_coordinate_polynomials (h : y ∈ D.X) : ∃ a, differential_height_family_condition D a ∧ a *ᵥ D.y₀ = y :=
  let ⟨Y, _, _, e⟩ := (L.lie_norm_bound _ D.L D.y₀ D.mem).2.2.2.2.2.1 y h; ⟨_, L.exp_ad_preserves_locus D Y, e.symm⟩
theorem inv_mul_vec_mul_vec_and_converse (h : ProductFieldAutomorphism D a) (x : complex_coordinate_condition D.n ℝ) : a⁻¹ *ᵥ a *ᵥ x = x ∧ a *ᵥ a⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ h.1, mul_nonsing_inv _ h.1, one_mulVec, and_self]

theorem abs_dot_product_le_1 {n : ℕ} {u v : complex_coordinate_condition n ℝ} {A B : ℝ} (h : ∀ i, |u i| ≤ A) (h' : ∀ i, |v i| ≤ B) : |u ⬝ᵥ v| ≤ n * (A * B) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i) (h' i) (abs_nonneg _) ((abs_nonneg _).trans (h i)))).trans_eq (by simp))

theorem exists_uniform_valuation_bound_of_is_algebraic (K : ℝ) (k : ℕ) : ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B → K * B ^ k ≤ B ^ c := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt K (one_lt_two (α := ℝ))
  refine ⟨j + k, fun B h => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hj.le.trans (pow_le_pow_left₀ zero_le_two h j)) (by positivity)

theorem exists_uniform_residue_bound (D : IsHypersurfacePresentation) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, ProductFieldAutomorphism D a → ∀ y ∈ D.X, ∀ i j, |a i j| ≤ K * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖)) := by
  obtain ⟨C, h⟩ := analytic_on_complex_ball.P.large_degree_power_bounds (D := D)
  refine ⟨D.n * C ^ 2, by positivity, fun a ha y m i j => ?_⟩
  obtain ⟨b, hb, rfl⟩ := trdeg_of_independent_coordinate_polynomials m
  have := abs_dot_product_le_1 (fun k => (h (a * b) ⟨det_mul a b ▸ ha.1.mul hb.1.1, L.SurjectiveParabolicLieEndomorphism.mul ha.2 hb.1.2⟩ i k).1) fun k => (h b hb.1 k j).2
  rw [← mulVec_mulVec] at this
  exact ((congrArg (fun M : transform_compatible D.n ℝ => |M i j|) (mul_nonsing_inv_cancel_right b a hb.1.1)).symm.trans_le this).trans_eq (by ring)

theorem low (D : IsHypersurfacePresentation) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ D.X, ∀ x, ‖x‖ ^ 2 ≤ K * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.exists_exponential_summability y *ᵥ x) := by
  obtain ⟨C, h⟩ := analytic_on_complex_ball.P.large_degree_power_bounds (D := D)
  obtain ⟨s, s0, hs⟩ := holds_after_finite_extension.AnalyticMap_3.involution_compression (deriv_eval_eq_sum_linear_coeff_mul_deriv (D := D) holds_after_finite_extension.NaturalScalarFamilyCondition.base_point_mem_1)
  refine ⟨(D.n * C) ^ 2 / s, by positivity, fun y m x => ?_⟩
  obtain ⟨b, hb, rfl⟩ := trdeg_of_independent_coordinate_polynomials m
  obtain ⟨w, rfl⟩ : ∃ w, b *ᵥ w = x := ⟨_, (inv_mul_vec_mul_vec_and_converse hb.1 x).2⟩
  have := pow_le_pow_left₀ (norm_nonneg (b *ᵥ w)) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i =>
    (abs_dot_product_le_1 (fun k => (h b hb.1 i k).1) (norm_le_pi_norm w)).trans (le_abs_self _)) 2
  rw [quadratic_form_change_basis hb.1, (inv_mul_vec_mul_vec_and_converse hb.1 w).1]
  refine this.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hs w) (by positivity)))
  rw [sq_abs]
  field_simp

theorem commute_local_parameter_pow (m : y ∈ D.X) (m' : y' ∈ D.X) (h : ad D.L ℝ y *ᵥ y' = 0) : y = y' := by
  have p := L.mem_homogeneous_system_1 m
  obtain ⟨b, hb, e⟩ := (L.map_mem_valuation_subring_iff p).1.subset (L.orbit_eq_of_mem m ▸ m')
  have e1 := (L.cayley_transform_eq_iff hb).1 e.symm
  have t : L.affine_map_intertwines D.L y *ᵥ y' = y' := by
    rw [L.affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_zero, smul_zero, add_zero]
  rw [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at e1
  have e2 := congrArg (L.affine_map_intertwines D.L y *ᵥ ·) e1
  simp only [mulVec_sub, mulVec_add, (L.parabolic_lie_automorphism_affine p.1).exists_integral_commutator_expansion, show L.affine_map_intertwines D.L y *ᵥ b = -b from hb.1, t, L.affine_matrix_mul_vec_self, L.ad_neg_2,
    neg_mulVec] at e2
  exact smul_right_injective _ (two_ne_zero' ℝ) (show (2 : ℝ) • y = (2 : ℝ) • y' by linear_combination (norm := module) -e1 - e2)

theorem valuation_aeval_eq_one_map : analytic_differential_hypothesis_2 := fun D => by
  obtain ⟨K, K0, hK⟩ := low D
  obtain ⟨K', K1, hK'⟩ := exists_uniform_residue_bound D
  have com_109 := dot_mul_vec_nonneg_of_mem (D := D) holds_after_finite_extension.NaturalScalarFamilyCondition.base_point_mem_1 D.y₀
  obtain ⟨c, hc⟩ := exists_uniform_valuation_bound_of_is_algebraic (K * 4 * (D.y₀ ⬝ᵥ D.exists_exponential_summability D.y₀ *ᵥ D.y₀)) 3
  obtain ⟨c', hc'⟩ := exists_uniform_valuation_bound_of_is_algebraic (K' * 4) (c + 1)
  refine ⟨c + c', fun y m => ⟨deriv_eval_eq_sum_linear_coeff_mul_deriv m, fun y' m' => ⟨commute_local_parameter_pow m m', fun κ e => ⟨fun γ h => arithmetic_action_preserves_equiv_1 ⟨γ, h⟩ e, fun B h1 h2 h3 => ?_⟩⟩⟩⟩
  have evr_100 : 1 ≤ B := one_le_two.trans h1
  have blm_100 := one_le_pow₀ evr_100 (n := c)
  have n1 : ‖y'‖ ≤ B ^ c := by
    obtain ⟨b, hb, rfl⟩ := trdeg_of_independent_coordinate_polynomials m'
    have := (e (b *ᵥ D.y₀)).2
    rw [quadratic_form_change_basis hb.1, (inv_mul_vec_mul_vec_and_converse hb.1 _).1] at this
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc _ ≤ _ := hK y m _
      _ ≤ K * (2 * B) ^ 2 * (B * (D.y₀ ⬝ᵥ D.exists_exponential_summability D.y₀ *ᵥ D.y₀)) := by
        gcongr
        · exact dot_mul_vec_nonneg_of_mem m _
        · linarith
        · exact this.trans (mul_le_mul_of_nonneg_right h2 com_109)
      _ ≤ B ^ c := le_trans (le_of_eq (by ring)) (hc B h1)
      _ ≤ _ := le_self_pow₀ blm_100 two_ne_zero
  have power_growth_estimate_of_le_pow : K' * ((1 + ‖y'‖) * (1 + ‖y‖)) ≤ B ^ (c + c') :=
    calc _ ≤ K' * ((2 * B ^ c) * (2 * B)) := by gcongr <;> linarith
      _ ≤ B ^ c' := le_trans (le_of_eq (by ring)) (hc' B h1)
      _ ≤ _ := pow_le_pow_right₀ evr_100 (Nat.le_add_left _ _)
  refine ⟨n1.trans (pow_le_pow_right₀ evr_100 (Nat.le_add_right _ _)), fun γ h e' => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · exact (hK' _ (finite_family_of_level h).1 y m i j).trans (e' ▸ power_growth_estimate_of_le_pow :)
  · have := hK' _ (finite_family_of_level (inv_mem h)).1 y' m' i j
    rw [show exists_congruent_lift_of_small_coordinates ℝ γ⁻¹ *ᵥ y' = y from e' ▸ inverse_action_action γ y, mul_comm (1 + ‖y‖)] at this
    exact this.trans power_growth_estimate_of_le_pow

theorem analytic_condition_of_graded_generators (D : IsHypersurfacePresentation) : Nonempty (holds_after_finite_extension.HomogeneousConePresentation D) := holds_after_finite_extension.AnalyticDifferentiation_5.ex L.lie_norm_bound L.lie_matrix_norm_bound is_admissible_matrix.holds_for_admissible_forms.Q.cont_diff_at_transition D

theorem exists_column_choice_for_det_product (c : holds_after_finite_extension.HomogeneousConePresentation D) : ∃ K : ℝ, 0 < K ∧ ∀ v η, K * ‖v - c.cd D.y₀‖ ≤ η → η ≤ 1 / 2 → Eqv D (1 + 2 * η) D.y₀ (c.pt v) := by
  obtain ⟨m, e, -⟩ := c.bij.2 _ holds_after_finite_extension.NaturalScalarFamilyCondition.base_point_mem_1
  obtain ⟨s, s0, hs⟩ := holds_after_finite_extension.AnalyticMap_3.involution_compression (deriv_eval_eq_sum_linear_coeff_mul_deriv (D := D) holds_after_finite_extension.NaturalScalarFamilyCondition.base_point_mem_1)
  have ana_103 : holds_after_finite_extension.AnalyticDifferentiation_5.matrix_regular_at ℝ (fun v => D.exists_exponential_summability (c.pt v)) (c.cd D.y₀) :=
    .exi_106 (.mul (.const _) (.add (.const _) (.smul (.sq_le_sum_norm_pow_sq (.ad D.L (c.ana_103.1 _ m))) 2)))
  obtain ⟨C, C0, h⟩ := (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (ana_103 i) : AnalyticAt ℝ
    (fun v i j => D.exists_exponential_summability (c.pt v) i j) _).differentiableAt.isBigO_sub.exists_pos
  obtain ⟨δ, δ0, h⟩ := Metric.eventually_nhds_iff.1 h.bound
  refine ⟨D.n ^ 2 * C / s + 1 / δ, by positivity, fun v η h1 h2 x => ?_⟩
  have n := norm_nonneg (v - c.cd D.y₀)
  have n1 : 0 ≤ D.n ^ 2 * C / s * ‖v - c.cd D.y₀‖ := by positivity
  have power_growth_estimate_of_le_pow : 0 ≤ 1 / δ * ‖v - c.cd D.y₀‖ := by positivity
  rw [add_mul] at h1
  have h3 := h (y := v) (by
    rw [dist_eq_norm, ← div_lt_one δ0, div_eq_inv_mul, ← one_div]; linarith)
  rw [e] at h3
  have h4 : |x ⬝ᵥ (D.exists_exponential_summability (c.pt v) - D.exists_exponential_summability D.y₀) *ᵥ x| ≤ _ := abs_dot_product_le_1 (norm_le_pi_norm x) fun i => abs_dot_product_le_1
    (fun j => (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans h3)) (norm_le_pi_norm x)
  have h5 := h4.trans (le_trans (le_of_eq (by field_simp)) (mul_le_mul (show D.n ^ 2 * C / s * ‖v - c.cd D.y₀‖ ≤ η by linarith)
    (hs x) (by positivity) (by linarith)))
  rw [sub_mulVec, dotProduct_sub, abs_le] at h5
  have q0 := dot_mul_vec_nonneg_of_mem (D := D) holds_after_finite_extension.NaturalScalarFamilyCondition.base_point_mem_1 x
  have eta_pos : 0 ≤ η := by linarith
  have := mul_nonneg eta_pos q0
  exact ⟨by linarith, by nlinarith [mul_nonneg this (sub_nonneg.2 h2), mul_le_mul_of_nonneg_left h5.1 eta_pos]⟩

theorem con_101 (D : IsHypersurfacePresentation) : ∃ K : ℝ, 0 < K ∧ ∀ (β : ℂ → complex_coordinate_condition D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, K * (‖t - z‖ / R) ≤ 1 / 2 →
      Eqv D (1 + 2 * (K * (‖t - z‖ / R))) (β z) (β t) := by
  obtain ⟨c⟩ := analytic_condition_of_graded_generators D
  obtain ⟨K, K0, h⟩ := exists_column_choice_for_det_product c
  obtain ⟨F, -, hF⟩ := holds_after_finite_extension.AnalyticMap_3.left c
  obtain ⟨ρ, family_projection_1, hρ⟩ := c.op.2.2.1.subset_closedBall_lt 0 (c.cd D.y₀)
  refine ⟨K * ρ, by positivity, fun β z R m ana_103 t ht l => ?_⟩
  obtain ⟨a, ha, e⟩ := trdeg_of_independent_coordinate_polynomials (m (mem_ball_self (pos_of_mem_ball ht)))
  have ha' := analytic_on_complex_ball.P.finite_family_inv ha
  have e' : a⁻¹ *ᵥ β z = D.y₀ := e ▸ (inv_mul_vec_mul_vec_and_converse ha.1 _).1
  have d : DifferentiableOn ℂ (fun u => c.cd (a⁻¹ *ᵥ β u)) (ball z R) :=
    ((fib_100.Ab.abs_val_form_le c L.lie_norm_bound L.lie_matrix_norm_bound ha').comp (f := fun u => F (D.co D.y₀ (β u)))
      (fun u hu => ((holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials F _).comp (ana_103 u hu)).differentiableAt.differentiableWithinAt)
      fun u hu => Set.mem_of_eq_of_mem (hF _ (m hu)) (c.bij.2 _ (m hu)).1).congr fun u hu => by
        rw [Function.comp_apply, hF _ (m hu), (c.bij.2 _ (m hu)).2.1]
  have s := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := ρ) d (fun u hu => by
    beta_reduce; rw [e']; exact hρ (c.bij.2 _ (ha'.2 _ (m hu))).1) ht
  rw [e', dist_eq_norm, dist_eq_norm] at s
  have := eqv_mul_vec ha.1 (h _ _ ((mul_le_mul_of_nonneg_left s K0.le).trans_eq (by ring)) l)
  rwa [e, (c.bij.2 _ (ha'.2 _ (m ht))).2.1, (inv_mul_vec_mul_vec_and_converse ha.1 _).2] at this

theorem differential_of_graded_generators : local_valuation_condition_5 := fun D => by
  obtain ⟨K, K0, h⟩ := con_101 D
  obtain ⟨c, hc⟩ := exists_nat_ge (2 * K)
  refine ⟨c, fun β z R m ana_103 t ht => ?_⟩
  have l : 0 < R - ‖t - z‖ := sub_pos.2 (mem_ball_iff_norm.1 ht)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K * ‖t - z‖ / (R - ‖t - z‖))
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨w, rfl⟩ : ∃ w, t = z + n * w := ⟨(t - z) / n, by
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0.ne'), add_sub_cancel]⟩
  have galois_valuation_estimate : ∀ k : ℕ, ‖z + k * w - z‖ = k * ‖w‖ := fun k => by rw [add_sub_cancel_left, norm_mul, norm_natCast]
  rw [galois_valuation_estimate] at l hn ⊢
  have wei_121 := norm_nonneg w
  have l1 : 2 * K * ‖w‖ ≤ R - n * ‖w‖ := le_of_mul_le_mul_left (by rw [div_lt_iff₀ l] at hn; linarith) n0
  suffices ∀ k : ℕ, k ≤ n → Eqv D ((R / (R - k * ‖w‖)) ^ c) (β z) (β (z + k * w)) from this n le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, sub_zero, add_zero, div_self (pos_of_mem_ball ht).ne', one_pow]
    exact equiv_one_refl
  | succ k ih =>
    have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ n by exact_mod_cast hk) wei_121
    have mul_106 : 0 ≤ k * ‖w‖ := by positivity
    obtain ⟨r, hr⟩ : ∃ r, r = R - k * ‖w‖ := ⟨_, rfl⟩
    have r1 : 0 < r - ‖w‖ := by linarith
    have tendsto_inv_pow_at_top_zero : 0 < r := by linarith
    have local_pair_relation : 0 < R := by linarith
    have s : ball (z + k * w) r ⊆ ball z R := ball_subset_ball' (by rw [dist_eq_norm, galois_valuation_estimate]; linarith)
    have b : z + k * w + w ∈ ball (z + k * w) r := by rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith
    have := h β _ r (m.mono_left s) (ana_103.mono s) _ b (by
      rw [add_sub_cancel_left, ← mul_div_assoc, div_le_iff₀ tendsto_inv_pow_at_top_zero]; linarith)
    rw [add_sub_cancel_left] at this
    have := equiv_trans_1 (by positivity) (by positivity) (hr ▸ ih (Nat.le_of_succ_le hk)) (eqv_mono (κ' := (r / (r - ‖w‖)) ^ c)
      (m (s (mem_ball_self tendsto_inv_pow_at_top_zero))) (m (s b)) (by
        have p : 0 ≤ ‖w‖ / r := by positivity
        calc _ ≤ 1 + c * (‖w‖ / r) := by nlinarith
          _ ≤ _ := one_add_mul_le_pow (by linarith) c
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
            rw [one_add_div tendsto_inv_pow_at_top_zero.ne', div_le_div_iff₀ tendsto_inv_pow_at_top_zero r1]; nlinarith) c) this)
    rw [← mul_pow, div_mul_div_cancel₀ tendsto_inv_pow_at_top_zero.ne', hr] at this
    rwa [Nat.cast_succ, Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc, ← sub_sub]

variable {g : TranslatedThresholdFamily}
theorem chart_estimate_action {a : HasComplexityBound g} (ha : a.projective_chart_valuation_estimate) (γ : GermExpressionBound g) : (a.aeval_preserves_congruence γ).projective_chart_valuation_estimate :=
  ⟨ha.1, (analytic_on_nhd_coordinate_action γ).comp ha.2.1 ha.2.2, fun _ h => act_mem_domain γ (ha.2.2 h)⟩
theorem arithmetic_hypotheses_map {k : ℕ} {a b : HasComplexityBound g} (h : ArithmeticHypotheses SplitLieQuotient k a b) (γ : GermExpressionBound g) : ArithmeticHypotheses SplitLieQuotient k (a.aeval_preserves_congruence γ) (b.aeval_preserves_congruence γ) :=
  h.map (HasComplexityBound.aeval_preserves_congruence γ) fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨chart_estimate_action h1 γ, chart_estimate_action h2 γ, h3, h4, fun _ ht => congrArg (act_on_analytic_coordinates γ) (h5 ht)⟩
theorem split_quotient_of_eq_on_ball {a b : HasComplexityBound g} (ha : a.projective_chart_valuation_estimate) (hc : b.c = a.c) (hR : b.R = a.R) (h : Set.EqOn a.β b.β (ball a.c a.R)) :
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

theorem mat_110 (u : local_valuation_condition_5) (D : IsHypersurfacePresentation) : ∃ c : ℕ, ∀ (g : TranslatedThresholdFamily) (R : IntegralFieldRealization D g) (a : HasComplexityBound g), a.projective_chart_valuation_estimate → ∀ t ∈ closedBall a.c (a.R / 2), ∀ j,
    Eqv D (2 ^ c) (R.pt j (a.β a.c)) (R.pt j (a.β t)) := (u D).imp fun c h g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact eqv_mono (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.ana_103 j).comp ha.2.1 ha.2.2) t b)

theorem exi_103 : analytic_matrix_of_differential_hypotheses := fun u _ D => (mat_110 u D).imp fun c h g R k a ha => by
  refine ⟨?_, fun Γ A m γ hA ⟨L, hL, h_loc_14464, hγ⟩ => ?_⟩
  · induction k with
    | zero => exact fun b hb => arithmetic_zero_iff_eq.1 hb ▸ ⟨ha, by rw [zero_add, mul_one]; exact h g R a ha⟩
    | succ k ih =>
      intro b' hb
      obtain ⟨b, hb, h1, h2, h3, -, h5⟩ := chain_succ_iff.1 hb
      have r := h1.1
      have abv_100 : b'.c ∈ closedBall b.c (b.R / 2) := by
        rw [mem_closedBall_iff_norm, norm_sub_rev]
        linarith [min_le_left b.R b'.R]
      refine ⟨h2, fun t ht j => ?_⟩
      have := (ih b hb).2 _ abv_100 j
      rw [h5 ⟨closedBall_subset_ball (half_lt_self r) abv_100, mem_ball_self h2.1⟩] at this
      rw [Nat.mul_succ, pow_add]
      exact equiv_trans_1 (by positivity) (by positivity) this (h g R b' h2 t ht j)
  have key : ArithmeticHypotheses SplitLieQuotient (L.length * (k + 1) + 1) a (a.aeval_preserves_congruence L.prod.1) := by
    clear hL hγ
    induction L with
    | nil =>
      rw [List.length_nil, zero_mul, zero_add]
      exact arithmetic_hypotheses_one_iff.2 (split_quotient_of_eq_on_ball ha rfl rfl fun t _ => (one_act_coordinates _).symm)
    | cons δ L ih =>
      have h3 := ((hA δ (h_loc_14464 δ List.mem_cons_self)).trans (arithmetic_hypotheses_map (ih fun x hx => h_loc_14464 x (List.mem_cons_of_mem _ hx))
        δ.1)).trans (arithmetic_hypotheses_one_iff.2 (split_quotient_of_eq_on_ball (b := a.aeval_preserves_congruence (δ.1 * L.prod.1)) (chart_estimate_action (chart_estimate_action ha _) _) rfl rfl fun t ht =>
          (mul_act_coordinates _ _ (ha.2.2 ht)).symm))
      rw [List.prod_cons, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact key.generic_point_degree_comparison (by gcongr) (split_quotient_of_eq_on_ball (chart_estimate_action ha _) rfl rfl fun _ _ => rfl)

end finite_scale_index.lie_matrix_subgroup.Int_100
