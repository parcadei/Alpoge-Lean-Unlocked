import P.BifiltrationAndDerivCompatibilityOfOve_M67859

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.PolynomialMatrixFamilies_1
open differentiable_function_integral_estimate differentiable_function_integral_estimate.C SiegelGeometry PolynomialMatrix_4 PolynomialMatrix_4.P PolynomialMatrix_4.AnalyticDegreeBounds Matrix Complex Filter Topology Finset
open differentiable_function_integral_estimate.C.arithmetic_variety_condition_1 hiding symmetric_lift_of_box scale_separation_estimates_1
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid)
open LinearApproximation (Mie_100 WeightedIrreducibilityBounds lie_word_list_condition)
variable {g : ℕ}

def Box (τ : WittCoordinateLift g) (z : ConjugatePeriodLattice g) (w : ℂ) : Prop := ∃ α : Fin g → ℝ, (∀ j, |α j| ≤ 3) ∧
  (fun i => (z i).im) = τ.map im *ᵥ α ∧ (∀ i, |(z i).re| ≤ 2 * (g + 2) ^ 2) ∧ |w.re| ≤ 2 * (2 * (g + 2) ^ 2)

theorem symmetric_lift_of_box (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) {τ : WittCoordinateLift g} (h : is_reduced_period_matrix τ) {z : ConjugatePeriodLattice g} {w : ℂ} (uniform_arithmetic_bounds : Box τ z w) {K l : ℝ} (hK : K = 6 * (g + 2) ^ 2)
    (hl : 2 * ∑ i, ∑ j, |(τ i j).im| + 1 - w.im / K ^ 2 ≤ l) : is_reduced_period_matrix (sym (affine_lie_morphism_of_torsion_fixed (scalar_tower_polynomial_comparison τ) ((K : ℂ)⁻¹ • z) (w / K ^ 2 + l * I))) := by
  obtain ⟨α, a1, a2, a3, le_one_sub_inv_mul⟩ := uniform_arithmetic_bounds
  have auxiliary_polynomial_substitution_1 : sym (scalar_tower_polynomial_comparison τ) = τ := sym_of_symmetric h.1
  have symmetric_shear_conjugation : (0 : ℝ) ≤ g := g.cast_nonneg
  have K0 : 0 < K := by rw [hK]; positivity
  refine (uniform_points_of_dehomogenization_2 g _ _ _ (K⁻¹ • α)).2 (auxiliary_polynomial_substitution_1.symm ▸ h) (fun i => ?_) ?_ (fun i => ?_) (funext fun i => ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, ← ofReal_inv, re_ofReal_mul, abs_mul, abs_of_pos (inv_pos.2 K0), inv_mul_le_iff₀ K0]
    nlinarith [a3 i]
  · rw [← ofReal_pow, add_re, div_ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, abs_div, abs_of_pos (pow_pos K0 2),
      div_le_iff₀ (pow_pos K0 2)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K by nlinarith) K0.le]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 K0), mul_left_comm, inv_mul_le_iff₀ K0]
    nlinarith [mul_le_mul_of_nonneg_left (a1 i) (show (0 : ℝ) ≤ g + 1 by positivity)]
  · rw [auxiliary_polynomial_substitution_1, mulVec_smul, ← a2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← ofReal_inv, im_ofReal_mul, smul_eq_mul]
  · rw [← ofReal_pow, add_im, div_ofReal_im, mul_I_im, ofReal_re]
    simp only [analytic_jet_coordinates, auxiliary_polynomial_substitution_1]
    linarith

theorem scale_separation_estimates_1 {M R b : ℕ} (g_of_lefschetz_and_symmetric_operators : PolynomialMatrix_4.Num_100 (g + 1) M b) (hb : b ≤ R) {n o : ℕ}
    (hn : n ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2) (ho : o ≤ R * R + 1) : 2 * (6 * (g + 2) ^ 2) < M ∧ 9 * (R * R) ≤ E 4 R ∧
      o * (M ^ (g + g) * ((g + 1) * (g + 1)) + M ^ (g + g) * ((g + 1) * (g + 1)) + n) + o ≤ E 4 R := by
  have hR : ContainsSpecialLinear_1 R := g_of_lefschetz_and_symmetric_operators.exi_138.mono hb
  have h1 : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (4 + (g + 2) * 2) ≤ exists_ring_maps_with_nilpotent_images 2 (g + 1 + 8) := Nat.pow_le_pow_right two_pos (by
    show _ ≤ 2 ^ (g + 2 + 7); rw [pow_add 2 (g + 2)]; omega)
  have h3 := (refinement_mono_left (show 2 ≤ 3 by norm_num) (g + 1 + 8)).trans g_of_lefschetz_and_symmetric_operators.low
  have h4 := Nat.pow_lt_pow_left h1 two_ne_zero
  rw [pow_add, pow_mul] at h2
  have m : M ^ (2 * g) ≤ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (g_of_lefschetz_and_symmetric_operators.le.2.trans hb)
  have a : ∀ j, Le j R R := fun _ => Le.measure_singleton_eq_zero le_rfl
  have g1 : Le 0 R (g + 1) := Le.measure_singleton_eq_zero (g_of_lefschetz_and_symmetric_operators.standard_growth_le.trans hb)
  have def_101 : Le 2 R o := (Le.add ((a 0).mul (a 0)) Le.exists_exponential_counting_parameters : Le 2 R (R * R + 1)).hei_100 ho
  have m1 : Le 2 R (M ^ (g + g) * ((g + 1) * (g + 1))) := (Le.measure_singleton_eq_zero (two_mul g ▸ m)).mul (g1.mul g1)
  have n1 : Le 4 R n := (Le.add (Le.mul (Le.pow g1 Le.exists_exponential_counting_parameters) (Le.measure_singleton_eq_zero m)) Le.exists_exponential_counting_parameters : Le 4 R ((g + 1) ^ 2 * M ^ (2 * g) + 2)).hei_100 hn
  exact ⟨by omega, up (valuation_comparison_of_relations hR (Le.mul Le.exists_exponential_counting_parameters ((a 0).mul (a 0)) : Le 2 R (9 * (R * R))).mono),
    up (valuation_comparison_of_relations hR (((def_101.mono (k := 5)).mul (((m1.add m1).mono (k := 4)).add n1)).add (def_101.mono (k := 6))).mono)⟩

theorem gen (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (scaled_ratio_mem_valuation_subring : number_field_analytic_bound_criterion) (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (adj : residue_ring_matrix_condition) (h_loc_1412 : mv_polynomial_condition_4) (finite_list_property : differentiable_chart_condition) (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) (nz : vanishes_on_lifts) (analytic_derivative_of_continuity : analytic_derivative_condition_21) (level_presentation_criterion : polynomial_coefficient_condition_5)
    (lim : paired_orbit_test_and_nontriviality) {M b R : ℕ} (g_of_lefschetz_and_symmetric_operators : PolynomialMatrix_4.Num_100 (g + 1) M b) (hb : b ≤ R) {I N : Type} [Fintype I] [DecidableEq I] [Fintype N]
    (pre_100 : Fintype.card I ≤ 9 * (R * R)) (cN : Fintype.card N ≤ R * R + 1) (y2 : lie_word_list_condition 4 (lie_word_functionals_1 I)) {τ : (I → ℝ) → WittCoordinateLift g}
    {Z : N × Bool → (I → ℝ) → ConjugatePeriodLattice g} {U : N × Bool → polynomial_index_type_3 I} (distinguished_value_2 : ∀ i j, satisfies_lie_constraints (lie_word_functionals_1 I) (3 * g + 9) fun x => τ x i j)
    (four_tuple_coordinates : ∀ k i, satisfies_lie_constraints (lie_word_functionals_1 I) (3 * g + 9) fun x => Z k x i) (analytic_tensor_entry : ∀ k, satisfies_lie_constraints (lie_word_functionals_1 I) (3 * g + 9) fun x => U k x) (h_loc_9460 : ∀ x, is_reduced_period_matrix (τ x))
    (uniform_arithmetic_bounds : ∀ k x, Box (τ x) (Z k x) (U k x)) (z0 : ∀ o x, Z (o, false) x = 0) (h_mem_471 : ∀ o x, U (o, true) x = 0) (p0 : N)
    (u0 : ∀ x, U (p0, false) x = 0) : ∃ L₂, (∀ u ∈ lie_word_functionals_1 I, u ∈ L₂) ∧ lie_word_list_condition (E 4 R) L₂ ∧ lie_word_bound_condition L₂ 14 (E 4 R) ∧ (∀ x, scalar_tower_polynomial_comparison (τ x) ∈ ReductionCompatible g) ∧
      (∀ o a, satisfies_lie_constraints L₂ 1 fun x => local_congruence_of_intertwining M a (scalar_tower_polynomial_comparison (τ x), (2 * Real.pi * Complex.I) • Z (o, true) x)) ∧
        ∀ o, satisfies_lie_constraints L₂ 1 fun x => ex (U (o, false) x / 2) := by
  classical
  have hM1 : RationalMatrixFamilyBounds (g + 1) M := ⟨g_of_lefschetz_and_symmetric_operators.low, dvd_trans ⟨16, rfl⟩ g_of_lefschetz_and_symmetric_operators.dvd⟩
  have hM : RationalMatrixFamilyBounds g M := ⟨(matrix_diff_mono 3 (by omega)).trans g_of_lefschetz_and_symmetric_operators.low, hM1.2⟩
  obtain ⟨Λ, _, _, L, T, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction, prime_condition_of_torsion_uniformization⟩ := finite_list_property.2 _ M b g_of_lefschetz_and_symmetric_operators
  obtain ⟨ν, _, den, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := analytic_derivative_of_continuity g M hM
  have cs : ∀ n, Fintype.card (right_index_finset n) ≤ n * n := fun n => by
    simpa using Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 ≤ p.2
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := scale_separation_estimates_1 g_of_lefschetz_and_symmetric_operators hb derivation_coordinate_eq_sum cN
  have local_pair_relation : 65536 ≤ R := g_of_lefschetz_and_symmetric_operators.exi_138.mono hb
  have directional_data_of_sequence : g + 1 ≤ R := g_of_lefschetz_and_symmetric_operators.standard_growth_le.trans hb
  have conjugate_orbit_condition : M ≤ R := g_of_lefschetz_and_symmetric_operators.le.1.trans hb
  have arithmetic_compatibility_of_three_comparisons : 65536 * R ≤ R * R := Nat.mul_le_mul_right R local_pair_relation
  have spe_100 : E 3 b ≤ E 4 R := up (bound_mono_right 3 hb)
  have finite_prime_condition_of_max_valuation_diff : E 4 b ≤ E 4 R := bound_mono_right 4 hb
  generalize E 4 R = B at power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power spe_100 finite_prime_condition_of_max_valuation_diff ⊢
  choose Φ cf hΦ using level_presentation_criterion g M _ hM1 n1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * (g + 2) ^ 2 := ⟨_, rfl⟩
  have K1 : ((6 * (g + 2) ^ 2 : ℕ) : ℝ) = K := by rw [hK]; push_cast; rfl
  have K0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rw [hK]; positivity)
  rw [← ofReal_natCast, K1] at hΦ
  have auxiliary_polynomial_substitution_1 : ∀ x, sym (scalar_tower_polynomial_comparison (τ x)) = τ x := fun x => sym_of_symmetric (h_loc_9460 x).1
  have pow_100 : ∀ x, scalar_tower_polynomial_comparison (τ x) ∈ ReductionCompatible g := fun x => finite_list_property.1 _ _ ((auxiliary_polynomial_substitution_1 x).symm ▸ h_loc_9460 x)
  have differentiable_at_jacobian_det : ∀ k x, (scalar_tower_polynomial_comparison (τ x), (2 * Real.pi * Complex.I) • Z k x) ∈ valuation_level_ideal g M := fun k x =>
    let ⟨α, a1, a2, _⟩ := uniform_arithmetic_bounds k x; ⟨pow_100 x, nz g M hM _ (pow_100 x) _ α a1 ((auxiliary_polynomial_substitution_1 x).symm ▸ a2)⟩
  have tez_100 : ∀ p, satisfies_lie_constraints (lie_word_functionals_1 I) (3 * g + 9) fun x => scalar_tower_polynomial_comparison (τ x) p := fun p => distinguished_value_2 _ _
  have twm_100 : ∀ (z : ℂ) k i, satisfies_lie_constraints (lie_word_functionals_1 I) (3 * g + 9) fun x => (z • Z k x) i := fun z k i => closed_under_const_mul z (four_tuple_coordinates k i)
  have invariant_period_coefficient : ∀ k, satisfies_lie_constraints (lie_word_functionals_1 I) (3 * g + 9) fun x => U k x / K ^ 2 := fun k => by
    simpa only [div_eq_inv_mul] using closed_under_const_mul ((K : ℂ) ^ 2)⁻¹ (analytic_tensor_entry k)
  have pc := fun k a => analytic_composition_condition_3 (fun p => (valuation_bound_coordinate_transform h_loc_1412 (tez_100 p) y2).1) (fun i => (valuation_bound_coordinate_transform h_loc_1412 (twm_100 _ k i) y2).1)
    fun x => (tensor_valuation_bound a).1 _ (differentiable_at_jacobian_det k x)
  have valuation_bound_polynomial_eval := fun k => derivative_exponential_coordinate (valuation_bound_coordinate_transform h_loc_1412 (analytic_tensor_entry k) y2).1
  have hs := fun x k l h => mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments (finite_list_property.1 _ _ (symmetric_lift_of_box uniform_points_of_dehomogenization_2 (h_loc_9460 x) (uniform_arithmetic_bounds k x) (l := l) hK h))
  obtain ⟨L₁, a1, a2, a3, -⟩ := (h_loc_1412 I (lie_word_functionals_1 I) 0 0 0 0).2.2.2.2 _ fun (a : (N × Bool) × MonomialPhaseOperator g M) x =>
    ex (U a.1 x / 2) * local_congruence_of_intertwining M a.2 (scalar_tower_polynomial_comparison (τ x), (2 * Real.pi * Complex.I) • Z a.1 x)
  have s1 : ∀ a : (N × Bool) × MonomialPhaseOperator g M, admissible_polynomial_index fun x =>
      ex (U a.1 x / 2) * local_congruence_of_intertwining M a.2 (scalar_tower_polynomial_comparison (τ x), (2 * Real.pi * Complex.I) • Z a.1 x) :=
    fun a k => ((valuation_bound_polynomial_eval a.1).1 k).mul ((pc a.1 (.inl (.inr a.2))).1 k)
  have shifted_commutator_sandwich_eq_zero := lim I Λ _ _ _ L L₁ 10 B T
    (fun q k x => affine_lie_morphism_of_torsion_fixed (scalar_tower_polynomial_comparison (τ x)) ((K : ℂ)⁻¹ • Z k x) (U k x / K ^ 2 + (-Real.log q / Real.pi : ℝ) * Complex.I))
    (fun q a v => Real.exp (Real.pi * (-Real.log q / Real.pi) * K ^ 2) * ∑ d, cf a d * local_congruence_of_intertwining M d (v, 0)) _
    (fun a p => Φ a.2 (affine_lie_morphism_of_torsion_fixed (scalar_tower_polynomial_comparison (τ p.1)) ((K : ℂ)⁻¹ • Z a.1 p.1) (U a.1 p.1 / K ^ 2), p.2))
    (by omega) (lie_word_bound_mono t2 spe_100) matrix_submodule_bound_combined (by omega) (by
      simp only [Fintype.card_prod, Fintype.card_bool]; omega)
    (by have := (cs (g + 1)).trans (Nat.mul_le_mul directional_data_of_sequence directional_data_of_sequence); omega) t1 (fun p => divisor_bound_mono (polynomial_criterion_of_valuation_reduction p) spe_100) (fun t => (integral_base_of_positive_level t).2)
    (fun q k p => divisor_bound_mono (polynomial_lift_preserves_property uniform_points_of_dehomogenization_2 tez_100 (twm_100 _ k) (lie_constraints_add (invariant_period_coefficient k) (degree_bound_const _ _)) p) (by omega))
    (fun q a => ⟨closed_under_const_mul _ (satisfies_lie_constraints_sum _ fun d => closed_under_const_mul _ (divisor_bound_mono (prime_condition_of_torsion_uniformization d) finite_prime_condition_of_max_valuation_diff)), fun t =>
      .const_mul (.fun_sum fun d _ => .const_mul (differentiable_at_restricted_congruence exists_eq_of_mixed_moments eval_sum_smul_basis hM1 d (integral_base_of_positive_level t).1) _) _⟩) s1
    (fun a x => by
      obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := (hΦ a.2 _ _ _).1 (pow_100 x) ⟨_, hs x a.1 _ le_rfl⟩
      refine ⟨u1.comp (x, 0) (((contDiff_pi.2 fun p => (valuation_bound_coordinate_transform h_loc_1412 (polynomial_lift_preserves_property uniform_points_of_dehomogenization_2 tez_100 (twm_100 _ a.1) (invariant_period_coefficient a.1) p) y2).1 1).comp
        contDiff_fst).prodMk contDiff_snd).contDiffAt, mem_subfield_of_algebraic_sequence.trans ?_⟩
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 K0), smul_smul, mul_inv_cancel_right₀ K0])
    (fun x₀ => by
      refine (eventually_congr (.of_forall fun p => imp_forall_iff)).2 (eventually_all.2 fun k => ?_)
      obtain ⟨h, hh⟩ : ∃ h : (I → ℝ) → ℝ, h = fun x => 2 * ∑ i, ∑ j, |(τ x i j).im| + 1 - (U k x).im / K ^ 2 :=
        ⟨_, rfl⟩
      have ch : Continuous h := hh ▸ ((continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_im.comp ((valuation_bound_coordinate_transform h_loc_1412 (distinguished_value_2 _ _) y2).1 0).continuous).abs)).add continuous_const).sub
          ((continuous_im.comp ((valuation_bound_coordinate_transform h_loc_1412 (analytic_tensor_entry k) y2).1 0).continuous).div_const _)
      filter_upwards [(ch.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (lt_add_one (h x₀)),
        continuous_snd.continuousAt.eventually_lt continuousAt_const (Real.exp_pos (-((h x₀ + 1) * Real.pi)))] with p p1 p2 p0
      have hl : h p.1 ≤ -Real.log p.2 / Real.pi := p1.le.trans ((le_div_iff₀ Real.pi_pos).2
        (le_neg.1 ((Real.log_le_iff_le_exp p0).2 p2.le)))
      rw [hh] at hl
      refine ⟨valuation_of_lie_reduction_1 _ (symmetric_lift_of_box uniform_points_of_dehomogenization_2 (h_loc_9460 _) (uniform_arithmetic_bounds k _) hK hl), fun a => Eq.trans ?_ ((hΦ a _ _ _).2 _ (hs _ k _ hl))⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, Real.exp_log p0]) a1
  obtain ⟨L₂, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := (h_loc_1412 I (lie_word_functionals_1 I) B 0 0 0).2.2.2.2 (N × ((MonomialPhaseOperator g M ⊕ MonomialPhaseOperator g M) ⊕ ν) ⊕ N)
    (Sum.elim (fun a x => Sum.elim (dot_product_singleton_words M) (fun a p => (den a p)⁻¹) a.2
      (scalar_tower_polynomial_comparison (τ x), (2 * Real.pi * Complex.I) • Z (a.1, true) x)) fun o x => ex (U (o, false) x / 2))
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have m1 : ∀ o a, satisfies_lie_constraints L₁ 1 fun x => dot_product_singleton_words M a (scalar_tower_polynomial_comparison (τ x), (2 * Real.pi * Complex.I) • Z (o, true) x) := by
    rintro o (a | a)
    · simpa only [z0, u0, smul_zero, x0, one_mul, dot_product_singleton_words,
        Sum.elim_inl] using a3 ((p0, false), a)
    · simpa only [h_mem_471, x0, one_mul, dot_product_singleton_words, Sum.elim_inr] using a3 ((o, true), a)
  have mul_106 := exists_pair_satisfying_lie_constraints adj (by omega) shifted_commutator_sandwich_eq_zero (fun f hf k => by
      rcases a1 f hf with u | ⟨a, rfl | rfl⟩
      exacts [(y2 f u).1 k, reCLM.contDiff.comp (s1 a k), imCLM.contDiff.comp (s1 a k)])
    (by simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] using polynomial_bound_by_sixth_power)
    (by
      rintro (a | o)
      exacts [(pc _ _).1, (valuation_bound_polynomial_eval _).1])
    (by
      rintro (⟨o, a | a⟩ | o)
      · exact ⟨_, _, divisor_bound_mono (m1 o a) (by omega), degree_bound_const _ 1, fun x => ⟨one_ne_zero, one_mul _⟩⟩
      · obtain ⟨⟨P, p1, p2⟩, projection_eq_of_bracket_eq_zero⟩ := deriv_eq_sub_base_value a
        exact ⟨_, _, degree_bound_const _ 1, divisor_bound_mono ((h_loc_1412 I L₁ 1 _ 0 0).2.2.2.1 _ _ P (m1 o) p1) (by omega), fun x => by
          rw [← p2 _ (differentiable_at_jacobian_det _ x)]; exact ⟨projection_eq_of_bracket_eq_zero _ (differentiable_at_jacobian_det _ x), mul_inv_cancel₀ (projection_eq_of_bracket_eq_zero _ (differentiable_at_jacobian_det _ x))⟩⟩
      · obtain ⟨z, -, hz⟩ := scaled_ratio_mem_valuation_subring g M 0 0 hM.localized_indicator_weight_sub_eq hM.exists_rescaled_parameter_bounds
        refine ⟨_, _, divisor_bound_mono (satisfies_lie_constraints_sum univ fun d => closed_under_const_mul (z d) (a3 ((o, false), d, none, none))) (by omega), degree_bound_const _ 1,
          fun x => ⟨one_ne_zero, ?_⟩⟩
        have e : (fun u : ConjugatePeriodLattice g => exi_136 none u * exi_136 none u * specialize_integer_variables 0 u) = 1 := funext fun u => by simp [exi_136, specialize_integer_variables]
        simp only [z0, smul_zero, local_congruence_of_intertwining, e, mul_left_comm (z _), ← mul_sum, ← mul_div_assoc (z _), ← sum_div,
          ← hz 1 (one_satisfies_period_condition exists_eq_of_mixed_moments) _ (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments (pow_100 x)), Sum.elim_inr]
        rw [mul_comm, P.adjoint_relation_of_local_coordinates, div_self (automorphic_norm_ne_zero_1 eval_sum_smul_basis hM (pow_100 x) 0)])
    fun f hf => (c1 f hf).imp_left (a2 f)
  exact ⟨L₂, c2, (integer_ring_criterion_of_saturation (lie_word_list_mono y2 (by omega)) (by
    rintro (a | o)
    · refine ⟨(pc _ _).1, fun j => ?_⟩
      have d := fun ξ => show satisfies_lie_constraints L₂ (M * 1) fun x => fderiv ℂ (Sum.elim (dot_product_singleton_words M) (fun a p => (den a p)⁻¹) a.2)
          (scalar_tower_polynomial_comparison (τ x), (2 * Real.pi * Complex.I) • Z (a.1, true) x) ξ by
        obtain ⟨P, p1, p2⟩ := (tensor_valuation_bound a.2).2 ξ
        rw [funext fun x => p2 _ (differentiable_at_jacobian_det (a.1, true) x)]
        exact (h_loc_1412 I L₂ 1 M 0 0).2.2.2.1 _ _ P (fun b => curve_point_vanishing_of_fiber_hypotheses (.inl (a.1, b))) p1
      rw [Sum.elim_inl, (pc (a.1, true) a.2).2 j]
      exact divisor_bound_mono (lie_constraints_add (satisfies_lie_constraints_sum _ fun p => degree_bound_mul (satisfies_lie_constraints_mono c2 ((valuation_bound_coordinate_transform h_loc_1412 (tez_100 p) y2).2 j)) (d _))
        (satisfies_lie_constraints_sum _ fun i => degree_bound_mul (satisfies_lie_constraints_mono c2 ((valuation_bound_coordinate_transform h_loc_1412 (twm_100 _ _ i) y2).2 j)) (d _))) (by omega)
    · refine ⟨(valuation_bound_polynomial_eval _).1, fun j => ?_⟩
      rw [Sum.elim_inr, (valuation_bound_polynomial_eval (o, false)).2 j]
      exact divisor_bound_mono (closed_under_const_mul _ (degree_bound_mul (curve_point_vanishing_of_fiber_hypotheses (.inr o)) (satisfies_lie_constraints_mono c2 ((valuation_bound_coordinate_transform h_loc_1412 (analytic_tensor_entry _) y2).2 j)))) (by omega))), mul_106, pow_100,
    fun o a => curve_point_vanishing_of_fiber_hypotheses (.inl (o, .inl (.inr a))), fun o => curve_point_vanishing_of_fiber_hypotheses (.inr o)⟩

end ArithmeticAlgebra.PolynomialMatrixFamilies_1
