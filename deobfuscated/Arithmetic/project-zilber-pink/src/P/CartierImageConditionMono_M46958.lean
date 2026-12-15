import P.PolynomialRelationOfAnalyticBounds_M60696
import P.ValuationCriterionOfAuxiliaryHypothese_M79858
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility)
open MvPolynomial (eval)

theorem norm_le_exp {d : Type} [Fintype d] {Z : ℝ} {w : d → ℂ} (h : complex_coordinate_bound Z w) : ‖w‖ ≤ Real.exp Z := by
  obtain ⟨q, a, hq, -, ha⟩ := h
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos Z).le).2 fun i => ?_
  rw [(ha i).2, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans (ha i).1
theorem cartier_image_condition_mono {d : Type} {Z Z' : ℝ} {w : d → ℂ} (h : complex_coordinate_bound Z w) (int_109 : Z ≤ Z') : complex_coordinate_bound Z' w := by
  obtain ⟨q, a, hq, h1, ha⟩ := h
  have := Real.exp_le_exp.2 int_109
  exact ⟨q, a, hq, h1.trans this, fun i => ⟨(ha i).1.trans this, (ha i).2⟩⟩
theorem automorphy_bound_of_finite_cosets (u : ℂ) : ‖ex u‖ = Real.exp (-(2 * Real.pi * u.im)) := by
  rw [ex, Complex.norm_exp]; simp

theorem polynomial_condition_of_local_hypotheses (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (differential_extension_condition_holds : holds_for_admissible_forms.differential_extension_condition_2) (polynomial_condition_after_extension : holds_for_admissible_forms.analytic_continuity_condition_33) (analytic_condition_after_extension : holds_for_admissible_forms.analytic_extension_condition_41) (uniq : analytic_continuity_condition_5) (uniform_points_of_dehomogenization_2 : normalized_weight_valuation_condition)
    (move : valuation_subring_extension_condition) (two : filtration_integrability_condition_1) (cont_diff_at_smul_fderiv_apply : stabilizer_lift_compatibility) (h_loc_11518 : joined_in_transfer_between_directions) (h_loc_10801 : polynomial_nonvanishing_locus_properties) (h_loc_6638 : continuous_section_eventually_joined) (polynomial_differentiation : symmetric_comparison_on_ball) (valuation_aeval_eq_one_map : analytic_differential_hypothesis_2) (ch : analytic_matrix_condition_17)
    (ind : analytic_differentiability_condition_3) (bp : analytic_derivative_condition_6) : analytic_map_exponential_equivalence := by
  classical
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := exists_uniform_analytic_constant h_le_2310 polynomial_condition_after_extension uniq uniform_points_of_dehomogenization_2 move two cont_diff_at_smul_fderiv_apply ch
  obtain ⟨c, hc⟩ := exists_common_power_bound_of_two_le c₁ C 0
  refine ⟨c, fun G G' d e _ _ X h S Γ f π hX log_height_le_of_size_bound hz hS hcon hO hf => ?_⟩
  obtain ⟨n1, -⟩ := hc X hX
  obtain ⟨r, ε, a, o, D, hr, hε, eva_108, hD, ho, hfin, hnon, hcard, hsep, log_height_rat_cast_le_1⟩ :=
    bp d h X hX log_height_le_of_size_bound (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := eva_108 a (mem_ball_self hε) I identity_mem_compatible
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_le_6454 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have h_le_5584 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have matrix_geometry_identity : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  generalize X ^ (c₁ + 1) = Y at hXY h_le_6454 h_le_5584 matrix_geometry_identity n1
  generalize X ^ c = W at n1 hf ⊢
  have nb : ‖difference_eq_sum_self_pairings r a I‖ ≤ Real.exp Y := by
    have := norm_le_exp (log_height_rat_cast_le_1 0 1 one_pos zero_le_one)
    simp only [Nat.cast_zero, zero_div, zero_smul, add_zero, Nat.cast_one, Real.log_one] at this
    exact this.trans (Real.exp_le_exp.2 h_le_6454)
  have no : ‖o‖ ≤ 2 * Real.exp Y := by
    have := norm_le_exp (log_height_rat_cast_le_1 1 1 one_pos le_rfl)
    simp only [Nat.cast_one, div_one, one_smul, add_zero, Real.log_one] at this
    have a1 := norm_sub_le (difference_eq_sum_self_pairings r a I + o) (difference_eq_sum_self_pairings r a I)
    rw [add_sub_cancel_left] at a1
    linarith [Real.exp_le_exp.2 h_le_6454]
  have mixed_anticommutator_eq_scaled_delta : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have y2 : 1 ≤ Real.exp (C * Y ^ 3) := Real.one_le_exp matrix_geometry_identity
  have h_le_4472 : 3 * (Real.exp (C * Y ^ 3) * Real.exp Y) ≤ Real.exp W := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show 2 + (C * Y ^ 3 + Y) ≤ W by linarith))
    rw [Real.exp_add, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp 2]
  have distinguished_value_2 : Real.exp Y ≤ Real.exp (C * Y ^ 3) * Real.exp Y := le_mul_of_one_le_left (by linarith) y2
  have h_loc_9460 : ‖difference_eq_sum_self_pairings r a I‖ + 1 ≤ Real.exp W := by linarith
  obtain ⟨σ, a₀, k, h_loc_2816, hc0, hR, hk, h_loc_7492, h_loc_17868, hgen, hrep⟩ := short _ _ _ e _ S Γ _ o _ Y _ f π hS hf
    (by nlinarith [mul_le_mul_of_nonneg_left no (zero_le_one.trans y2)]) hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_le_6454))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (differential_extension_condition_holds _ _ e _ S Γ hS hcon.nonempty _ hb)
    (invariant_eval_comparison h_le_2310 hS polynomial_condition_after_extension h_loc_11518 h_loc_10801 h_loc_6638 hcon.isPreconnected hD ho)
  have h_loc_4741 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have prime_measure_eq_4 := (pow_and_sq_le_exp k 0 W (by linarith) (by simp; linarith)).1
  have h₀ : a₀.β 0 ∈ weight_submonoid G' := h_loc_2816.2.2 (by rw [hc0]; exact mem_ball_self h_loc_2816.1)
  obtain ⟨ε', hε', h_loc_19040⟩ := exists_independent_spanning_family_1 h_le_2310 hS polynomial_differentiation hf hb h_loc_9460
  obtain ⟨y, hy, hind⟩ := ind d a (min ε (min ε' 1)) (lt_min hε (lt_min hε' one_pos))
  have h_loc_11986 := eva_108 y (ball_subset_ball (min_le_left _ _) hy)
  have hya : dist y a < min ε' 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyb : difference_eq_sum_self_pairings r y I ∈ ball (difference_eq_sum_self_pairings r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_left _ _))
  have h_mem_2089 : ∀ u ∈ matrix_point_compatibility, ‖difference_eq_sum_self_pairings r y u‖ ≤ Real.exp W := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos W).le).2 ?_
    rintro (_ | i)
    · have a1 : ‖(r : ℂ) * ex I‖ ≤ Real.exp Y := (norm_le_pi_norm (difference_eq_sum_self_pairings r a I) none).trans nb
      show ‖(r : ℂ) * ex u‖ ≤ _
      rw [norm_mul, automorphy_bound_of_finite_cosets, Complex.norm_real, Real.norm_of_nonneg hr.le] at a1 ⊢
      have hu' : 0 < u.im := hu
      have a2 : Real.exp (-(2 * Real.pi * u.im)) ≤ Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8 := by
        rw [← Real.exp_add, I_im]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, Real.pi_pos])
      calc _ ≤ r * (Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8) := by gcongr
        _ ≤ Real.exp Y * Real.exp 8 := by rw [← mul_assoc]; gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · have a1 : ‖a i‖ ≤ ‖difference_eq_sum_self_pairings r a I‖ := norm_le_pi_norm (difference_eq_sum_self_pairings r a I) (some i)
      have a2 := (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_right _ _))
      rw [dist_eq_norm] at a2
      show ‖y i‖ ≤ _
      linarith [norm_sub_norm_le (y i) (a i)]
  obtain ⟨h_le_2507, h_loc_19016⟩ := valuation_criterion_of_auxiliary_hypotheses h_le_2310 analytic_condition_after_extension uniq hS hO h_loc_11986
  obtain ⟨T₀, hT₀, hTS, h_loc_20086⟩ := hO (difference_eq_sum_self_pairings r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, PolynomialIdentityWitness S r y β ∧ β I = exists_rational_matrix_polynomials γ (T₀.equivFin.symm i).1 ∧
      ∀ (G'' : ℕ) (F : invariant_forms_submodule G' → invariant_forms_submodule G''), AnalyticOnNhd ℂ F (weight_submonoid G') → Set.MapsTo F (weight_submonoid G') (weight_submonoid G'') →
        Eqv (Real.exp W) (sym (F (a₀.β 0))) (sym (F (f (β I).1))) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', spe_100⟩ := h_loc_19040 _ hyb _ hq
    obtain ⟨γ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_le_2507 I identity_mem_compatible _ (hS.der_100 γ.1 γ.2 _ hq)
    refine ⟨β, γ.1, γ.2, hβ, e1, fun G'' F hF hF' => ?_⟩
    obtain ⟨_, -, E2⟩ := valuation_aeval_eq_one_map G''
    have m1 : f (exists_rational_matrix_polynomials γ.1 q').1 ∈ weight_submonoid G' :=
      hf.mem (difference_eq_sum_self_pairings r a I, exists_rational_matrix_polynomials γ.1 q') (hS.der_100 γ.1 γ.2 _ hq') (show ‖difference_eq_sum_self_pairings r a I‖ ≤ _ by linarith)
    have dot_product_singleton_words : f (β I).1 ∈ weight_submonoid G' := hf.mem _ (hβ.2 I identity_mem_compatible) (h_mem_2089 I identity_mem_compatible)
    obtain ⟨def_101, ist_100⟩ := ((ch _ k a₀ h_loc_2816).1 a' hst).2.2 G'' F hF hF'
    have e2 : Eqv (2 ^ k) (sym (F (a₀.β a₀.c))) (sym (F (a'.β a'.c))) := ((ch _ k _ def_101).1 _ ist_100).2.1
    have eval_zero_combination_eq_sq : f (exists_rational_matrix_polynomials γ.1 q').1 = act_on_analytic_coordinates (π γ) (f q'.1) := hf.modular_action_equivariance γ (difference_eq_sum_self_pairings r a I, q') hq'
    rw [hc0, e0, ← eval_zero_combination_eq_sq] at e2
    have finite_prime_condition_of_max_valuation_diff := spe_100 γ.1 γ.2 G'' F hF hF'
    rw [← e1] at finite_prime_condition_of_max_valuation_diff
    have integral_polynomial_hypothesis_of_aux_conditions := (((E2 _ (hF' h₀)).2.2.2 _ (hF' m1)).2 _ h_loc_4741 e2).2.2.1 3 _ zero_le_three finite_prime_condition_of_max_valuation_diff
    exact (((E2 _ (hF' h₀)).2.2.2 _ (hF' dot_product_singleton_words)).2 _ (by linarith) integral_polynomial_hypothesis_of_aux_conditions).2.1 _ prime_measure_eq_4
  choose β γ hγ hβ h_mem_2042 h_loc_3863 using h1
  have h2 := fun i => (h_loc_19016 _ (hβ i)).2
  choose eve_101 T hT hp0 hpX hper using h2
  refine ⟨r, y, T₀.card, β, eve_101, fun i => ⟨T i, hT i⟩, _, _, o, σ, a₀, k,
    ⟨hind, hr, h_loc_11986, hT₀, hβ, fun β' hβ' => ?_, h_le_2507, fun i => ⟨hp0 i, hpX i, hper i⟩⟩, h_mem_2089, by linarith, h_loc_2816, hc0,
    le_trans (Real.exp_le_exp.2 (by linarith)) hR, h_loc_7492, h_loc_17868,
    fun m Q hQ hm => cartier_image_condition_mono (log_height_rat_cast_le_1 m Q hQ hm) (by linarith), hgen, by linarith, fun _ h => h, h_loc_3863⟩
  have hq := hβ'.2 I identity_mem_compatible
  obtain ⟨δ, hδ, hmem⟩ := h_loc_20086 _ hq
  refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
    (h_loc_19016 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
  rw [h_mem_2042, Equiv.symm_apply_apply, ← rational_matrix_action_mul h_le_2310 hS _ hδ hq, inverse_matrix_substitution h_le_2310 hS (Γ.mul_mem (hγ _) hδ) hq]

end is_admissible_matrix.galois_equivariant_correspondence_growth
