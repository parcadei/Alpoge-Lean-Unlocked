import P.PairingConditionOfAbsDetLe_M75923
import P.RationalMatrixBoundOfSimilitude_M02076
import P.PeriodUniformization_M24368
import P.NumberFieldAbsoluteValueBound_M81817

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.H.differential_field_condition_11
open MvPolynomial W V K Matrix PolynomialDifferentiation_1
open PolynomialDifferentials_4 (AnalyticActionHypotheses polynomial_differentiation_property)
open IntegralPolynomials_2 (bounded_arithmetic_theta_mono)
open SiegelGeometry.F (Alg_100)
theorem auxiliary_degree_bound_at_point {D : IsHypersurfacePresentation} {β cd} (c : ConvexCoordinateChart D β cd) {s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ} (h : ∀ j, D.DifferentiablePointGerm (s · j))
    (T : Matrix (Fin (differential_anticommutes_with_action D + 1)) (Fin (differential_anticommutes_with_action D + 1)) ℂ) {y} (hy : y ∈ D.X) : exists_auxiliary_polynomial_degree_bound D β (fun x => T *ᵥ s x) y = T.det * exists_auxiliary_polynomial_degree_bound D β s y := by
  rw [exists_auxiliary_polynomial_degree_bound, exists_auxiliary_polynomial_degree_bound, ← det_mul]
  exact congrArg det (Matrix.ext fun j i => i.cases rfl fun i => c.deriv_eval_sum_mul h (T j) hy i)
def eventually_bounded_family_relation_of_mem_adjoin {R : Type} [Semiring R] (e c c' : ℕ) (Y : R) : R := (Y + 2) ^ c + 2 + (Y * (e + 1) + 1) + (Y + Y + (Y * (e + 1) + 1) + 2) ^ c'
def def_100 (e c : ℕ) (Y : ℝ) : ℝ := e * (Y + 2) ^ c + (Y + (Y + Y) + 2) ^ c + (Y + (Y * (e + 1) + 1) * (e + 1 + (Y + 2) ^ c))
def finite_closure_of_mul_sub_mul (e c c' c'' : ℕ) (Y : ℝ) : ℝ := eventually_bounded_family_relation_of_mem_adjoin e c c' Y + def_100 e c Y + (Y + 1) * (eventually_bounded_family_relation_of_mem_adjoin e c c' Y + def_100 e c Y + 2) ^ c'' +
  (e + 1 + (e + 1).factorial * ((Y + 2) ^ c) ^ (e + 1)) + 2 * Y

set_option maxHeartbeats 800000 in
theorem valuation_bound_of_expansion (bs : absolute_value_hypothesis) (exists_integral_commutator_expansion : unit_valuation_locus_realization) (pr : polynomial_differentiation_condition_1.minor_vanishing_differential_condition) (exi_145 : field_range_continuous_differential_condition) (exists_ring_maps_with_nilpotent_images : integral_lift_analytic_polynomial_hypothesis) (ch : polynomial_differential_condition_15.valuation_subring_cover_condition) (cusp_norm_bounds : valuation_derivative_condition) (ana_103 : analytic_at_of_summable_monomial_majorant) (eta_100 : number_field_absolute_value_bound_1) :
    H.valuation_cover_condition_1 := fun n => by
  classical
  obtain ⟨c₁, ch⟩ := ch n
  obtain ⟨c₃, cusp_norm_bounds⟩ := cusp_norm_bounds n
  choose c₂ exists_ring_maps_with_nilpotent_images using exists_ring_maps_with_nilpotent_images
  choose c₄ eta_100 using fun e => eta_100 e (e + 2)
  obtain ⟨h_loc_8047, h₅⟩ := eventually_norm_sub_fderiv_le_second_variable (P := fun e c => ∀ x : ℝ, x ≥ 0 → |finite_closure_of_mul_sub_mul e (c₂ e) c₃ (c₄ e) x| ≤ (x + 2) ^ c) (fun e =>
    show PadicComplexValuation fun x => finite_closure_of_mul_sub_mul e (c₂ e) c₃ (c₄ e) x by
    simp only [finite_closure_of_mul_sub_mul, def_100, eventually_bounded_family_relation_of_mem_adjoin]
    with_reducible_and_instances repeat' first | exact PadicComplexValuation.analytic_at_matrix_of | exact PadicComplexValuation.const _ | apply PadicComplexValuation.add | apply PadicComplexValuation.mul | apply PadicComplexValuation.pow) n
  obtain ⟨c, h₆, l₁⟩ := (Filter.Eventually.and ((((((PadicComplexValuation.analytic_at_matrix_of.add (.const 3)).pow c₁).add (.const 1)).add .analytic_at_matrix_of).add (.const 2)).pow h_loc_8047)
    (Filter.eventually_ge_atTop c₁)).exists
  refine ⟨c, fun D r M w z Δ hn hM E β lam B constantZero_1 ⟨l1, analytic_at_of_local_condition, S, exists_square_decomposition_of_quartic, exi_119⟩ => ?_⟩
  obtain ⟨cd, cc⟩ := ex exists_integral_commutator_expansion l1
  obtain ⟨s, P, ⟨⟨A₀, a1, a2⟩, ⟨d₁, h_loc_17742, h_loc_23538, hypersurface_presentation_fst_snd⟩, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, local_orbit_comparison⟩, ⟨h, -, -, closed_pair_orbit_bound⟩, d₂, h_loc_1718, h_loc_9517, h_le_6989⟩ := ch D r M w z Δ hn hM E β lam
    B constantZero_1 ⟨l1, analytic_at_of_local_condition, S, ⟨exists_square_decomposition_of_quartic.1, fun k u => exists_square_decomposition_of_quartic.2 k (u.trans (Nat.pow_le_pow_right (by omega) l₁))⟩, exi_119⟩ {D.y₀} (by simpa using analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ : ∃ Y : ℕ, (Δ + B + Real.log (1 + ({D.y₀} : Finset _).card) + 2) ^ c₁ ≤ Y ∧ Δ ≤ Y ∧
      finite_closure_of_mul_sub_mul (differential_anticommutes_with_action D) (c₂ (differential_anticommutes_with_action D)) c₃ (c₄ (differential_anticommutes_with_action D)) Y ≤ (Δ + B + 2) ^ c := by
    have a := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    have b := Real.log_nonneg (one_le_two (α := ℝ))
    refine ⟨⌈((Δ : ℝ) + B + 3) ^ c₁⌉₊ + Δ, ?_, Nat.le_add_left _ _, (le_abs_self _).trans ((h₅ _ ((Nat.div_le_self _ _).trans
      ((rank_le_width _).trans hn)) _ (Nat.cast_nonneg _)).trans (le_trans ?_ ((le_abs_self _).trans (h₆ _ (by positivity)))))⟩
    · rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, Nat.cast_add]
      exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans ((Nat.le_ceil _).trans (le_add_of_nonneg_right Δ.cast_nonneg))
    · rw [Nat.cast_add]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.ceil_lt_add_one (show 0 ≤ ((Δ : ℝ) + B + 3) ^ c₁ by positivity)]) _
  generalize (Δ + B + Real.log (1 + ({D.y₀} : Finset _).card) + 2) ^ c₁ = B₁ at *
  generalize ((Δ : ℝ) + B + 2) ^ c = F at *
  clear h₅ h₆ ch exists_square_decomposition_of_quartic exi_119
  obtain ⟨-, M0, -, wei_121, wr'⟩ := E.pos
  replace transpose_mul_form_eq_form_mul := transpose_mul_form_eq_form_mul _ (Finset.mem_singleton_self _)
  obtain ⟨p, p0, mul_vec_mem, meromorphic_data, eip_100⟩ := exists_nonzero_integer_specialization p2 (fun z => transpose_mul_form_eq_form_mul (by rw [z, map_zero])) projection_eq_of_bracket_eq_zero
  obtain ⟨U, q₀, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := exists_ring_maps_with_nilpotent_images _ p Y (Y + Y) p0 (mul_vec_mem.trans (Nat.cast_le.1 (p1.trans mixed_anticommutator_eq_scaled_delta))) (by positivity)
    fun μ => IntegralLinearIndependence.mono (meromorphic_data μ) (by linarith)
  obtain ⟨q, hq⟩ := generic_point_degree_comparison triple_sub_one_mul_eq_zero
  obtain ⟨T, T', t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := eval_sum_elim_eq_algebra_map_mul U u1 (c := (Y + 2) ^ c₂ (differential_anticommutes_with_action D)) (Nat.one_le_pow _ _ (by omega)) fun i j => by
    exact_mod_cast mem_subfield_of_algebraic_sequence i j
  have mm : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℤ) (X' : Matrix (Fin b) (Fin c) ℤ) (v : Fin c → ℂ),
      X.map Int.cast *ᵥ X'.map Int.cast *ᵥ v = (X * X').map Int.cast *ᵥ v := fun X X' v =>
    (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) (Matrix.map_mul (f := Int.castRingHom ℂ)).symm)
  have ist_101 : ∀ v : _ → ℂ, T.map Int.cast *ᵥ T'.map Int.cast *ᵥ v = v := fun v => by
    rw [mm, t1, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  obtain ⟨A, matrix_relation_of_mem, e1⟩ : ∃ A : Fin (differential_anticommutes_with_action D + 1) → Fin r → ℂ, (∀ j i, A j i ∈ Alg_100) ∧ ∀ y, coordinate_row_pairing z A y = T'.map Int.cast *ᵥ s y :=
    ⟨fun j i => (T' * A₀) j i, fun _ _ => intCast_mem _ _, fun y => ((congrArg _ (a2 y)).trans (mm T' A₀ _)).symm⟩
  have e2 : ∀ y, s y = T.map Int.cast *ᵥ coordinate_row_pairing z A y := fun y => by rw [e1, ist_101]
  have weighted_idempotent_presentation : ∀ y ∈ D.X, exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) y = exists_auxiliary_polynomial_degree_bound D β s y := fun y m => by
    rw [funext e2, auxiliary_degree_bound_at_point cc (fun j => (row_pairing_tripotent_decomposition E A j).1.1) _ m, ← Int.cast_det, t2, Int.cast_one, one_mul]
  have pol_105 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have measure_normalization_constant : w * (differential_anticommutes_with_action D + 1) + 1 ≤ Y * (differential_anticommutes_with_action D + 1) + 1 := Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega))
  have card_root_scale : (r : ℝ) ≤ Y := Nat.cast_le.2 (by omega)
  have n1 : (0 : ℝ) ≤ differential_anticommutes_with_action D * (Y + 2) ^ c₂ (differential_anticommutes_with_action D) + (Y + (Y + Y) + 2) ^ c₂ (differential_anticommutes_with_action D) := by positivity
  have power_growth_estimate_of_le_pow : (0 : ℝ) ≤ Y + (Y * (differential_anticommutes_with_action D + 1) + 1) * (differential_anticommutes_with_action D + 1 + (Y + 2) ^ c₂ (differential_anticommutes_with_action D)) := by positivity
  have up : ∀ k a, k ≤ Y * (differential_anticommutes_with_action D + 1) + 1 → BoundedArithmeticTheta D.X B₁ k a s → BoundedArithmeticTheta D.X (def_100 (differential_anticommutes_with_action D) (c₂ (differential_anticommutes_with_action D)) Y) k a (coordinate_row_pairing z A) := fun k a l u => by
    have := (polynomial_differentiation_property _ _ _ _ _ _ k 1 a s (coordinate_row_pairing z A) one_pos u).1 fun j => bounded_arithmetic_theta_congr (bounded_theta_of_linear_combination (T j) fun i => (matrix_submodule_bound_combined j i).1)
      fun y _ => congrFun (e2 y) j
    rw [mul_one, Fintype.card_fin] at this
    refine bounded_arithmetic_theta_mono this (le_add_of_nonneg_of_le n1 (add_le_add mixed_anticommutator_eq_scaled_delta ?_))
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity)
  replace hypersurface_presentation_fst_snd := fun i => up _ _ (Nat.le_add_left _ _) (hypersurface_presentation_fst_snd i)
  replace h_le_6989 := bounded_arithmetic_theta_congr (up _ _ measure_normalization_constant h_le_6989) fun y m => congrArg (fun t => d₂ * (lam * t ^ w)) (weighted_idempotent_presentation y m)
  have group_action_of_lie_data : coordinate_expansion_condition z A := fun i => integral_of_scaled_theta (hypersurface_presentation_fst_snd i) h_loc_17742
  have evaluate_relation_family := tripotent_decomposition_const_mul_1 lam (orthogonal_decomposition_pow (auxiliary_polynomial_derivative_bound pr E l1 A) w)
  have rational_matrix_bound_of_similitude : ∀ {B d}, BoundedAlgebraicInteger B d → d ∈ Alg_100 := fun h => action_scalar_algebraic ⟨_, h.1⟩
  have exi_122 : 0 ≤ def_100 (differential_anticommutes_with_action D) (c₂ (differential_anticommutes_with_action D)) Y := add_nonneg n1 power_growth_estimate_of_le_pow
  have sz : ∀ j, PolynomialExpressionBound (def_100 (differential_anticommutes_with_action D) (c₂ (differential_anticommutes_with_action D)) Y) (eventually_bounded_family_relation_of_mem_adjoin (differential_anticommutes_with_action D) (c₂ (differential_anticommutes_with_action D)) c₃ Y) (q j) := fun j => (hq j).2.1.le
    (by push_cast; exact le_add_of_nonneg_right power_growth_estimate_of_le_pow) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have h_loc_16070 : Y * (differential_anticommutes_with_action D + 1) + 1 ≤ eventually_bounded_family_relation_of_mem_adjoin (differential_anticommutes_with_action D) (c₂ (differential_anticommutes_with_action D)) c₃ Y := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have rho_sq_eq : ∀ k ≤ Y * (differential_anticommutes_with_action D + 1) + 1, (Δ + M + k + 2) ^ c₃ ≤ eventually_bounded_family_relation_of_mem_adjoin (differential_anticommutes_with_action D) (c₂ (differential_anticommutes_with_action D)) c₃ Y := fun k l =>
    (Nat.pow_le_pow_left (Nat.add_le_add_right (add_le_add (add_le_add y2 (hM.trans y2)) l) 2) _).trans (Nat.le_add_left _ _)
  rw [finite_closure_of_mul_sub_mul, show eventually_bounded_family_relation_of_mem_adjoin (differential_anticommutes_with_action D) (c₂ (differential_anticommutes_with_action D)) c₃ (Y : ℝ) = (eventually_bounded_family_relation_of_mem_adjoin (differential_anticommutes_with_action D) (c₂ (differential_anticommutes_with_action D)) c₃ Y : ℕ) by simp [eventually_bounded_family_relation_of_mem_adjoin]] at h_le_4472
  generalize eventually_bounded_family_relation_of_mem_adjoin (differential_anticommutes_with_action D) (c₂ (differential_anticommutes_with_action D)) c₃ Y = Q at *
  generalize def_100 (differential_anticommutes_with_action D) (c₂ (differential_anticommutes_with_action D)) Y = B₃ at *
  have definable_coordinate_bounds := fun y (v : complex_ideal_zero_locus D.X (fun x (o : Option _) => o.elim (lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) x ^ w) (z x)) y) k (t : Alg_100) (o : Option _) f =>
    cusp_norm_bounds D r M w z Δ hn hM E A M k (fun x => t * o.elim (lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) x ^ w) (z x)) y group_action_of_lie_data M0 dvd_rfl f
      (v.hol_100 1 (fun o' : Option _ => o'.elim (C t * X o) fun j => ∑ i, C ⟨_, matrix_relation_of_mem j i⟩ * X (some i)) 0 (by simp) v.1 fun x m =>
        ⟨m, by simp, fun o' => by
          cases o' <;> simp only [Option.elim_none, Option.elim_some, map_sum, map_mul, aeval_C, aeval_X, map_one, one_pow, div_one] <;> rfl⟩)
  have f1 : ∀ (t : ℂ) i, D.OrthogonalTripotentDecomposition M (w * 1) fun x => t * z x i := fun t i => tripotent_decomposition_const_mul_1 t ((mul_one w).symm ▸ E.exists_valuation_comparison_family i)
  have symmetric_shear_conjugation : ∀ y, complex_ideal_zero_locus D.X (fun x (o : Option _) => o.elim (lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) x ^ w) (z x)) y → lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) y ^ w ≠ 0 :=
    fun y v u => mul_ne_zero analytic_at_of_local_condition (pow_ne_zero w (weighted_idempotent_presentation _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients ▸ right_ne_zero_of_mul (closed_pair_orbit_bound _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients ▸ transpose_mul_form_eq_form_mul)))
      ((aeval_X _ none).symm.trans (v.2 (X none) ((aeval_X _ none).trans u) _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients))
  have := ValuedFieldIntegration.differential_coefficient_eval
  have := ValuedFieldIntegration.scaled_observable_family (Option (Fin r)) Alg_100
  obtain ⟨y₀, v₀⟩ : ∃ y, complex_ideal_zero_locus D.X (fun x (o : Option _) => o.elim (lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) x ^ w) (z x)) y :=
    cc.eq_of_power_products_eq _ (differentiable_germ_eval (algebraMap Alg_100 ℂ) fun o : Option _ => o.rec evaluate_relation_family.1.1 fun i => (E.exists_valuation_comparison_family i).1.1)
  obtain ⟨s0, ind, tendsto_inv_pow_at_top_zero⟩ := definable_coordinate_bounds y₀ v₀ _ ⟨_, rational_matrix_bound_of_similitude h_loc_9517⟩ none (tripotent_decomposition_const_mul_1 _ evaluate_relation_family)
  have al : ∀ i o, ArithmeticProjectorData Q (prepend_two_weights (coordinate_row_pairing z A y₀)) (smul_aeval_mem_of_integral w z β A lam d₁ d₂ i y₀ o) ∧ bounded_transcendence_basis_and_generators B₃ Q (smul_aeval_mem_of_integral w z β A lam d₁ d₂ i y₀ o) (prepend_two_weights (coordinate_row_pairing z A y₀)) := by
    rintro i (_ | _ | j)
    · have a := normalized_section_generator_condition h_le_6989 v₀.1 s0
      exact ⟨coordinate_estimate_bound (tendsto_inv_pow_at_top_zero (integral_of_generator_condition a)).1 (rho_sq_eq _ measure_normalization_constant), a.le le_rfl (measure_normalization_constant.trans h_loc_16070)⟩
    · have a := normalized_section_generator_condition (hypersurface_presentation_fst_snd i) v₀.1 s0
      have b := ((definable_coordinate_bounds y₀ v₀ 1 ⟨_, rational_matrix_bound_of_similitude h_loc_23538⟩ (some i) (f1 _ i)).2.2 (integral_of_generator_condition a)).1
      rw [pow_one] at a b
      exact ⟨coordinate_estimate_bound b (rho_sq_eq _ (Nat.le_add_left _ _)), a.le le_rfl ((Nat.le_add_left _ _).trans h_loc_16070)⟩
    · exact ⟨coordinate_estimate_bound (coordinate_projector_and_generator j).1 ((Nat.le_add_left _ _).trans h_loc_16070), (coordinate_projector_and_generator j).2.le exi_122 ((Nat.le_add_left _ _).trans h_loc_16070)⟩
  have zero_dependent_over_transport := div_ne_zero (mul_ne_zero h_loc_1718 (symmetric_shear_conjugation y₀ v₀)) (pow_ne_zero (w * (differential_anticommutes_with_action D + 1) + 1) s0)
  have commuting_span_involution_bound : IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • coordinate_row_pairing z A p.1) {x | eval (T.map Int.cast *ᵥ x) P ≠ 0} := by
    simp only [e1, ← mulVec_smul]
    exact local_orbit_comparison.homeomorph_comp ⟨⟨(T'.map Int.cast *ᵥ ·), (T.map Int.cast *ᵥ ·), ist_101, fun v => by
      beta_reduce; rw [mm, mul_eq_one_comm.1 t1, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]⟩,
      continuous_const.matrix_mulVec continuous_id, continuous_const.matrix_mulVec continuous_id⟩
  choose d d0 d1 d2 using fun i => eta_100 _ _ (smul_aeval_mem_of_integral w z β A lam d₁ d₂ i y₀) (some ∘ some) (some none) none q Q w B₃ (by simp)
    ⟨⟨Nat.succ_pos'.trans_le h_loc_16070, ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_of_succ_le measure_normalization_constant)).trans h_loc_16070, exi_122⟩, ⟨ind, zero_dependent_over_transport⟩, al i,
      fun j => ⟨sz j, specialize_integer_variables_ne_zero ind (hq j).1, fun v c u => by rw [(hq j).2.2.2, u]; fin_cases c <;> simp⟩,
      analytic_comp_along_curve bs exi_145 pr ana_103 cc E group_action_of_lie_data commuting_span_involution_bound (fun y m l u o => u (by
        rw [mulVec_smul, ← e2]
        exact (IntegralCoordinates_3.eval_two_scale_of_homogeneous (RingHom.id ℂ) p2 l _).trans (mul_eq_zero_of_right _ ((closed_pair_orbit_bound y m).trans (by rw [← weighted_idempotent_presentation y m, o, mul_zero]))))) (C := (Y + 2) ^ c₂ (differential_anticommutes_with_action D)) (fun x u => by
        obtain ⟨ρ, ψ, a, b, c, e, f⟩ := u4 x fun j => left_ne_zero_of_mul ((hq j).2.2.2 x ▸ u j)
        refine ⟨ρ - x, ψ, fun j => ?_, b, c, fun v m o => e v m ((eip_100 _).trans ((congrArg (eval · P) (integral_base_of_positive_level (Fin.cons 1 (ψ v))).symm).trans o)),
          by simpa only [norm_prod, Pi.sub_apply, norm_sub_rev (ρ _)] using f⟩
        rw [(hq j).2.2.2, show x + Pi.single j ((ρ - x) j) = Function.update x j (ρ j) from funext fun i => by
          by_cases y : i = j <;> simp [y], a, zero_mul]) (zero_locus_of_nonzero_pairing matrix_relation_of_mem (rational_matrix_bound_of_similitude h_loc_23538) (rational_matrix_bound_of_similitude h_loc_9517) v₀ s0) zero_dependent_over_transport fun o => (al i o).2⟩
  have par_102 : 0 ≤ (Q + B₃ + 2) ^ c₄ (differential_anticommutes_with_action D) := by positivity
  generalize (Q + B₃ + 2) ^ c₄ (differential_anticommutes_with_action D) = B₄ at *
  have auxiliary_height_bound := mul_nonneg pol_105 par_102
  have entry_condition : (0 : ℝ) ≤ Q := Q.cast_nonneg
  have d3 : ∀ I : Finset (Fin r), BoundedAlgebraicInteger (Y * B₄) (∏ i ∈ I, d i) := fun I => IntegralLinearIndependence.mono (IntegralLinearIndependence.witt_filtration_finset_prod I d _ fun i _ => d1 i) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (I.card_le_univ.trans_eq (Fintype.card_fin r))).trans card_root_scale) par_102)
  have li := fun j => (polynomial_differentiation_property _ _ _ D.X _ _ 1 1 _ s z one_pos (bounded_arithmetic_theta_congr (bounded_theta_of_linear_combination (T' j) fun i => (matrix_submodule_bound_combined j i).2) fun y _ =>
    congrFun (e1 y) j)).1 fun j => bounded_arithmetic_theta_congr (bounded_theta_of_linear_combination (A₀ j) (a1 j)) fun y _ => congrFun (a2 y) j
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_mul] at li
  have polynomial_matrix_data_1 : (0 : ℝ) ≤ differential_anticommutes_with_action D + 1 + (differential_anticommutes_with_action D + 1).factorial * ((Y + 2) ^ c₂ (differential_anticommutes_with_action D)) ^ (differential_anticommutes_with_action D + 1) := by positivity
  generalize (differential_anticommutes_with_action D + 1 + (differential_anticommutes_with_action D + 1).factorial * ((Y + 2) ^ c₂ (differential_anticommutes_with_action D)) ^ (differential_anticommutes_with_action D + 1) : ℝ) = h_loc_22802 at *
  refine ⟨Q, A, q, d₁ * (∏ i, d i) * d₂, ⟨mul_ne_zero (mul_ne_zero h_loc_17742 (Finset.prod_ne_zero_iff.2 fun i _ => d0 i)) h_loc_1718,
    IntegralLinearIndependence.mono (IntegralLinearIndependence.mul (IntegralLinearIndependence.mul h_loc_23538 (d3 _)) h_loc_9517) (by linarith), by linarith⟩, ⟨group_action_of_lie_data, matrix_relation_of_mem, fun j => bounded_arithmetic_theta_mono (li j) (by linarith)⟩,
    bounded_arithmetic_theta_mono (bounded_arithmetic_theta_congr (bounded_theta_mul_algebraic_integer h_le_6989 (IntegralLinearIndependence.mul h_loc_23538 (d3 _))) fun _ _ => mul_assoc _ _ _) (by linarith),
    fun j => ⟨(sz j).1, (hq j).2.2.1⟩, fun y v => ?_⟩
  obtain ⟨s1, bounded_decomposition_of_component_bounds, -⟩ := definable_coordinate_bounds y v _ 1 none (tripotent_decomposition_const_mul_1 _ evaluate_relation_family)
  have g1 := symmetric_shear_conjugation y v
  refine ⟨g1, s1, fun j => specialize_integer_variables_ne_zero bounded_decomposition_of_component_bounds (hq j).1, fun i => ⟨?_, ?_⟩⟩
  · have a := (isIntegral_algebraMap (x := (⟨_, le_sup_left (a := Alg_100) (inv_mem (rational_matrix_bound_of_similitude h_loc_23538))⟩ : exists_adic_lifting_threshold (prepend_two_weights (coordinate_row_pairing z A y))))).mul
      (integral_of_generator_condition (normalized_section_generator_condition (hypersurface_presentation_fst_snd i) v.1 s1))
    have b := ((definable_coordinate_bounds y v 1 1 (some i) (f1 _ i)).2.2 ((congrArg (IsIntegral _) (show d₁⁻¹ * (d₁ * z y i / _) = 1 * z y i / _ by
      rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ h_loc_17742])).mp a)).1
    rw [pow_one] at b
    exact coordinate_estimate_bound (one_mul (z y i) ▸ b :) (rho_sq_eq _ (Nat.le_add_left _ _))
  · obtain ⟨φ, h_loc_3617, h_mem_2215⟩ := v₀.algebraic_adjoin_of_dimension_gap v
    have h_loc_10952 : ∀ j, φ (coordinate_row_pairing z A y₀ j) = coordinate_row_pairing z A y j := fun j => (map_sum φ _ _).trans (Finset.sum_congr rfl fun k _ => by
      rw [map_mul, h_loc_3617 _ (matrix_relation_of_mem j k)]; exact congrArg _ (h_mem_2215 (some k)))
    have a := val_131 (rational_matrix_bounds_automorphism (d2 i) φ h_loc_3617) (IntegralLinearIndependence.mul (IntegralLinearIndependence.mul h_loc_9517 (d3 (Finset.univ.erase i))) h_loc_9517)
    rw [show φ ∘ smul_aeval_mem_of_integral w z β A lam d₁ d₂ i y₀ ∘ some ∘ some = prepend_two_weights (coordinate_row_pairing z A y) from funext fun j => (map_div₀ φ _ _).trans (congrArg₂ _ (h_loc_10952 _) (h_loc_10952 _))] at a
    refine multiplier_le_cubic ((congrArg (RationalMatrixFamilyBounds q _ _ w) ?_).mp a) (by linarith)
    change _ * φ (d i * (d₁ * z y₀ i / _ / (d₂ * _ / _ ^ _))) = _
    rw [map_mul, map_div₀, map_div₀, map_div₀, map_pow, map_mul, map_mul φ d₂, h_loc_10952, h_loc_3617 _ (rational_matrix_bound_of_similitude h_loc_23538), h_loc_3617 _ (rational_matrix_bound_of_similitude h_loc_9517), h_loc_3617 _ (rational_matrix_bound_of_similitude (d1 i)),
      show φ (z y₀ i) = z y i from h_mem_2215 (some i), show φ (lam * _) = lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) y ^ w from h_mem_2215 none,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    generalize lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) y ^ w = G, coordinate_row_pairing z A y 0 = t at g1 s1
    field_simp
    ring

end finite_scale_index.polynomial_differential_condition_15.H.differential_field_condition_11
