import P.HeightGrowthBoundsMono_M77963
import P.ExistsExpLowerBoundThetaHeight_M23213
import P.AlgebraicAdjoinOfDimensionGap_M05710
import P.MatrixBoundsOfEntrywiseApprox_M26085

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.AnalyticMatrixFunctions
open finite_scale_index finite_scale_index.Z Matrix
open analytic_on_complex_ball (sum_100)
open H (aeval_preserves_congruence)
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {R a b c d e k : ℕ} {x y : complex_coordinate_condition D.n ℝ}

def RationalBoxApproximation (a b : ℕ) : Prop := 9 ≤ a ∧ 4 * a + 4 ≤ b ∧ a * (a * a) ≤ b ∧ (a * (1 + a)) ^ a ≤ b ∧ a * a ^ a ≤ b
theorem smooth_coefficient_estimate (h : 9 ≤ a) : RationalBoxApproximation a (AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[2] a) := by
  have l1 : AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic a ≤ AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[2] a := AckermannBounds_1.translated_subobject_le _
  have exists_square_decomposition_of_quartic := AckermannBounds_1.reduced_gram_coordinate_bound a
  refine ⟨h, le_trans (le_trans (by nlinarith only) exists_square_decomposition_of_quartic) l1, le_trans ((pow_three a).ge.trans (AckermannBounds_1.pow_le_span_bounded_monomials (Nat.le_add_right _ _)
    (Nat.add_le_add_right (le_trans (by decide) h) 2))) l1, AckermannBounds_1.pow_le_span_bounded_monomials (x := AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic a) (le_trans (le_trans (by nlinarith only) exists_square_decomposition_of_quartic)
      (Nat.le_add_right _ _)) ((AckermannBounds_1.translated_subobject_le a).trans (Nat.le_add_right _ _)), le_trans ((pow_succ' a a).ge.trans
        (AckermannBounds_1.pow_le_span_bounded_monomials (Nat.le_add_right _ _) (Nat.le_succ _))) l1⟩
theorem RationalBoxApproximation.up (h : RationalBoxApproximation a b) (l : b ≤ c) : RationalBoxApproximation a c := ⟨h.1, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.trans l⟩
theorem optional_place_transition (g : GradedFractionGenerators F) (s : HeightGrowthBounds D R) (j : ℕ) : RationalBoxApproximation (F^[j] R) (F^[j + 1] R) :=
  have B := (height_growth_bounds_iterate g s j).1
  (smooth_coefficient_estimate (le_trans (by decide) B)).up ((AckermannBounds_1.special_linear_small_rank B).trans (iterate_mono_3 g R))
theorem filtered_independent_frame (g : GradedFractionGenerators F) (pow_100 : PolynomialMethods.valuation_reduction_principle F) (eventually_one_le_weighted_norm_sq : analytic_section_derivation_principle F) : matrix_norm_bound_1 (mem_succ_of_bounded_iteration F) := fun D R b s l y m =>
  let ⟨γ, p, q⟩ := (pow_100 D R s).1 y m; ⟨γ, p, eventually_one_le_weighted_norm_sq D _ b (height_growth_bounds_iterate g s 1) (iterate_le_of_le_ninety_nine (j := 2) g l) _ q⟩
theorem analytic_differential_of_matrix_data (g : GradedFractionGenerators F) (eventually_one_le_weighted_norm_sq : analytic_section_derivation_principle F) (cn : analytic_matrix_data F) : analytic_differential_data_3 (mem_succ_of_bounded_iteration F) := fun D R b s l y m γ p => by
  obtain ⟨a, q, r⟩ := eventually_one_le_weighted_norm_sq D R _ s le_rfl y m
  have := (cn D _ b (height_growth_bounds_iterate g s 1) (iterate_le_of_le_ninety_nine (j := 2) g l) a q).sys _ (analytic_on_complex_ball.P.matrix_action_mem_of_maps_le p (Moc_103.mem_domain_of_mem_compact r)) γ⁻¹
    (Moc_103.algebraic_adjoin_of_dimension_gap (M := 1) (inv_mem (Subgroup.subset_closure ⟨p, fun _ _ => by simp⟩)))
  rw [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, inv_mul_cancel, analytic_on_complex_ball.P.one_matrix_action] at this
  exact this r
theorem exp_bound_of_approximation (h : RationalBoxApproximation a b) (up : exists_compact_translate_with_exp_decay a C) : differential_estimate_condition b C := fun y m Y pol_105 e => by
  obtain ⟨γ, p, -, -, -, q⟩ := up y m
  have a1 : (9 : ℝ) ≤ a := by exact_mod_cast h.1
  have := (e.trans q).trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp] at this
  refine ⟨γ, p, ((div_le_iff₀' (by positivity)).1 (show _ / (a : ℝ) ≤ a + Y by linarith)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2.2.1) (by positivity)))⟩
  push_cast
  rw [mul_assoc]
  have : (1 : ℝ) ≤ a * a := by nlinarith
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
theorem scaled_det_eq_of_mem_span (g : GradedFractionGenerators F) (up : SubobjectUltraproduct F S) : signed_level_action_growth_bounds (mem_succ_of_bounded_iteration F) S := fun D R _ s l => exp_bound_of_approximation ((optional_place_transition g s 1).up (iterate_le_of_le_ninety_nine g l)) (up D R _ s le_rfl)
theorem analytic_bound_of_exponential_estimate (RationalAutomorphismLevel : R ≤ a) (h1 : RationalBoxApproximation a c) (h2 : RationalBoxApproximation d e) (ad : a ≤ d) (h3 : RationalBoxApproximation e k) (h4 : RationalBoxApproximation k b) (up : exists_compact_translate_with_exp_decay a C) (lo : valuation_witness_exp_lower_bound a C) (cn : analytic_chain_rule_condition D c d) :
    valuation_witness_power_comparison R b C := by
  obtain ⟨a1, a2, a3, -⟩ := h1
  obtain ⟨-, d1, -, -, d2⟩ := h2
  obtain ⟨-, e1, e2, -⟩ := h3
  obtain ⟨com_109, shifted_commutator_sandwich_eq_zero, -, -, mul_106⟩ := h4
  refine ⟨d.factorial, (d.factorial_le_pow.trans (Nat.le_mul_of_pos_left _ (by omega))).trans (d2.trans (by omega)), d.factorial_pos,
    fun m l y hy => ?_⟩
  obtain ⟨γ, p, u, q, r, t⟩ := up y hy
  obtain ⟨α, i, w⟩ := (cn u (bounded_projection_data_mono q (by omega))).exists_maximal_ideal_of_valuation
  refine ⟨α * inv_height_bound_iff_mul_mem γ, PolynomialDifferentials_2.bounded_polynomial_mul_transform ⟨i.1, fun j j' => let ⟨_, z, _, z', h_loc_21597⟩ := i.2 j j'; Nat.dvd_factorial (α j j').den_pos (K.ValuedSubfields_1.den z z' h_loc_21597)⟩
    (Moc_103.algebraic_adjoin_of_dimension_gap p), t.trans ?_⟩
  rw [PolynomialDifferentials_2.eval_mul_arithmetic_action]
  have analytic_growth_bound_of_local_estimates : a * Real.exp k ≤ b := by
    rw [← Real.exp_one_pow]
    exact (mul_le_mul (Nat.cast_le.2 (show a ≤ k by omega)) (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans
      (le_trans (by norm_num) (Nat.cast_le.2 com_109))) k) (by positivity) k.cast_nonneg).trans (by exact_mod_cast mul_106)
  refine le_trans ?_ (mul_le_mul analytic_growth_bound_of_local_estimates (pow_le_pow_left₀ (Real.exp_pos _).le (lo _ (i.1.2.2.2 _ (Moc_103.mem_domain_of_mem_compact r))) m) (by positivity) b.cast_nonneg)
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) a.cast_nonneg
  have v1 := mul_le_mul_of_nonneg_left (w _ r) (by positivity : (0 : ℝ) ≤ m * a)
  have v2 : (m : ℝ) * (a * (1 + d)) ≤ k := by
    exact_mod_cast (Nat.mul_le_mul (show m ≤ e by omega) (Nat.mul_le_mul (show a ≤ e by omega) (show 1 + d ≤ e by omega))).trans e2
  have v3 : (m : ℝ) * a * (‖arithmeticAction_1 γ y‖ / c) ≤ ‖arithmeticAction_1 γ y‖ / a := by
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega)), mul_right_comm, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mul_le_mul_right _ (l.trans RationalAutomorphismLevel)).trans a3) (norm_nonneg _)
  change _ ≤ k + m * -(a * (1 + ‖aeval_preserves_congruence D α (arithmeticAction_1 γ y)‖))
  linarith
theorem exists_polynomial_relation_of_finrank_lt (g : GradedFractionGenerators F) (up : SubobjectUltraproduct F S) (lo : galois_integral_coordinate F S) (cn : analytic_matrix_data F) : polynomial_condition_over_number_field (mem_succ_of_bounded_iteration F) S := fun D R _ s l =>
  analytic_bound_of_exponential_estimate (J.iterate_le_succ_level g zero_le_one R) (optional_place_transition g s 1) (optional_place_transition g s 3) (J.iterate_le_succ_level g (by omega) R) (optional_place_transition g s 4) ((optional_place_transition g s 5).up (iterate_le_of_le_ninety_nine g l)) (up D R _ s le_rfl)
    (lo D R _ s le_rfl) (cn.at g s 2 3)
variable (cn : analytic_on_complex_ball.smooth_continuity_condition_2)
include cn
theorem sqrt_error_le_log_bound (m : y ∈ D.X) : ‖C.θ 3 y‖ ^ 2 * sum_100 D y ^ k ≤ ‖C.θ 3 y‖ ^ 2 :=
  let ⟨_, _, g, _⟩ := (cn D).2.2.2.2; mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (g y m).1.le (g y m).2.1)
theorem weighted_theta_norm_invariant (f : ∀ i, D.OrthogonalTripotentDecomposition 3 k (C.θ 3 · i)) {γ : matrix_transformation_group D.n} (p : γ ∈ D.norm_kronecker_eq_mul 3) (m : y ∈ D.X) :
    ‖C.θ 3 (arithmeticAction_1 γ y)‖ ^ 2 * sum_100 D (arithmeticAction_1 γ y) ^ k = ‖C.θ 3 y‖ ^ 2 * sum_100 D y ^ k := by
  rw [show C.θ 3 (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) y ^ k • C.θ 3 y from funext fun i => (f i).2 γ p y m, ← (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn (Moc_103.algebraic_adjoin_of_dimension_gap p) m).2.2,
    norm_smul, norm_pow]
  ring
theorem analytic_bound_of_approximation (RationalAutomorphismLevel : R ≤ a) (h1 : RationalBoxApproximation a c) (h2 : RationalBoxApproximation c d) (h3 : RationalBoxApproximation d b) (up : exists_compact_translate_with_exp_decay a C) (nu : analytic_projection_condition a C) : analytic_extension_hypotheses R b C := fun k f y m => by
  obtain ⟨γ, p, -, -, -, q⟩ := up y m
  obtain ⟨a1, a2, a3, -⟩ := h1
  obtain ⟨-, c2, curve_point_vanishing_of_fiber_hypotheses, -⟩ := h2
  have m' := analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (Moc_103.algebraic_adjoin_of_dimension_gap p) m
  refine ⟨γ, p, ?_⟩
  rw [← weighted_theta_norm_invariant cn f p m]
  have symmetric_shear_conjugation : 0 ≤ sum_100 D (arithmeticAction_1 γ y) := norm_nonneg _
  have v1 := (sqrt_error_le_log_bound (C := C) (k := k) cn m').trans ((pow_le_pow_left₀ (norm_nonneg _) (nu _ m').1 2).trans ((sq _).trans_le (sum_compl_map_mul le_rfl)))
  generalize arithmeticAction_1 γ y = z at *
  have v2 : (1 + ‖z‖) * (1 + ‖C.θ 3 z‖ ^ 2 * sum_100 D z ^ k) ≤ exi_101 (2 + (a + a)) z := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (mul_one_add_norm_le_annihilator_bound one_le_two) annihilator_bound_pos.le).trans (sum_compl_map_mul le_rfl))
    rw [mul_comm (_ : ℝ) (1 + ‖z‖), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by push_cast; linarith [one_le_aeval_annihilator_bound (b := a + a) (y := z)]) (by positivity)
  have a0 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 (by omega)
  have c0 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 (by omega)
  have v3 : 1 + ‖z‖ ≤ a * c * Real.exp (‖z‖ / (a * c)) := le_trans (by rw [mul_add, mul_div_cancel₀ _ (by positivity)]; nlinarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  refine (mul_le_mul q ((pow_le_pow_left₀ (by positivity) v2 R).trans ((annihilator_pow_le (b := c) (le_trans (by nlinarith) a3)).trans
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left v3 c.cast_nonneg) c))) (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc (c : ℝ), mul_pow, ← Real.exp_nat_mul, mul_mul_mul_comm, ← Real.exp_add,
    show -(‖z‖ / a) + c * (‖z‖ / (a * c)) = 0 by field_simp; ring, Real.exp_zero, mul_one]
  exact_mod_cast (Nat.mul_le_mul (show a ≤ d by omega) ((Nat.pow_le_pow_left ((Nat.mul_le_mul_left c (Nat.mul_le_mul_right c
    (show a ≤ c by omega))).trans curve_point_vanishing_of_fiber_hypotheses) c).trans (Nat.pow_le_pow_right (by omega) (show c ≤ d by omega)))).trans h3.2.2.2.2
theorem analytic_step_of_ultraproduct (g : GradedFractionGenerators F) (up : SubobjectUltraproduct F S) (nu : nilpotent_period_map_det_norm_criterion F S) : number_field_valuation_bound (mem_succ_of_bounded_iteration F) S := fun D R _ s l =>
  analytic_bound_of_approximation cn (J.iterate_le_succ_level g zero_le_one R) (optional_place_transition g s 1) (optional_place_transition g s 2) ((optional_place_transition g s 3).up (iterate_le_of_le_ninety_nine g l)) (up D R _ s le_rfl) (nu D R _ s le_rfl)
omit cn in
theorem analytic_derivative_of_iterated_bounds (bs : analytic_matrix_data.AnalyticParametrization 3 k (C.θ 3)) (mem_level_three_of_related : k ≤ a) (h1 : RationalBoxApproximation a c) (h2 : RationalBoxApproximation c d) (h3 : RationalBoxApproximation d e) (matrix_transform_bound_mono_1 : global_norm_bound_of_tangent_bounds D a c) (hk : weighted_theta_norm_transform_bound c d C)
    (co : analytic_derivation_condition_1 D c) (m : x ∈ polar_bilinear_form D a) (n : y ∈ D.X) : ‖C.θ 3 y‖ ^ 2 ≤ e * (‖C.θ 3 x‖ ^ 2 * sum_100 D x ^ k) * exi_101 c y ^ 2 := by
  obtain ⟨a1, a2, -⟩ := h1
  obtain ⟨-, c2, -, curve_point_vanishing_of_fiber_hypotheses, -⟩ := h2
  have symmetric_shear_conjugation : ∀ x, 0 ≤ sum_100 D x := fun _ => norm_nonneg _
  have w : 0 ≤ ‖C.θ 3 x‖ ^ 2 * sum_100 D x ^ k := mul_nonneg (sq_nonneg _) (pow_nonneg (symmetric_shear_conjugation x) k)
  rw [← Real.sq_sqrt (mul_nonneg e.cast_nonneg w), ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) annihilator_bound_pos.le)).2 fun i =>
    matrix_transform_bound_mono_1 k mem_level_three_of_related _ _ (bs.2.2.1 i) x m (fun α p q => (norm_le_pi_norm _ i).trans (Real.le_sqrt_of_sq_le ?_)) y n) 2
  have v1 := hk α p k (by omega) bs x m.1
  have v2 := (co.1 _ (p.1.2.2.2 x m.1)).2.1
  have v3 : ‖aeval_preserves_congruence D α x‖ ≤ c := (norm_le_insert' _ x).trans ((add_le_add m.2 (q.trans (div_le_one_of_le₀ (Nat.one_le_cast.2 (by omega))
    a.cast_nonneg))).trans (by exact_mod_cast (show a + 1 ≤ c by omega)))
  have le_mul_pow_succ_of_div_le := one_le_pow₀ (n := k) (v2.trans (mul_le_mul_of_nonneg_right (valuation_entry_le_factor_mul_norm_sq v3 curve_point_vanishing_of_fiber_hypotheses) (symmetric_shear_conjugation _)))
  refine (le_mul_of_one_le_right (sq_nonneg _) le_mul_pow_succ_of_div_le).trans ?_
  rw [mul_pow, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left v1 (by positivity)).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right ?_ w))
  exact_mod_cast (mul_comm _ _).trans_le ((Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (show k ≤ d by omega))).trans h3.2.2.2.2)
theorem analytic_matrix_of_recurrence {r : ℕ → ℕ} (h : ∀ j, RationalBoxApproximation (r j) (r (j + 1))) (l : r 10 ≤ b) (nm : NormalizedWeightCoordinates C 3 (r 1)) (hk : ∀ j, weighted_theta_norm_transform_bound (r j) (r (j + 1)) C)
    (matrix_transform_bound_mono_1 : global_norm_bound_of_tangent_bounds D (r 5) (r 6)) (eventually_one_le_weighted_norm_sq : analytic_derivative_bounds D (r 1)) (c1 : ∀ j, analytic_chain_rule_condition D (r j) (r (j + 1))) (co : analytic_derivation_condition_1 D (r 6)) (frame_residual : ‖D.y₀‖ ≤ r 5) :
    analytic_projection_condition b C := fun y m => by
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, bs⟩ := nm.bs
  have o : ∀ j, 4 * r j + 4 ≤ r (j + 1) := fun j => (h j).2.1
  have def_101 : 4 * r 1 + 4 ≤ r 2 := o 1
  have ist_100 : 4 * r 2 + 4 ≤ r 3 := o 2
  have matrix_criterion_of_valuation_reduction : 4 * r 3 + 4 ≤ r 4 := o 3
  have parameter_product_le_1 : 4 * r 4 + 4 ≤ r 5 := o 4
  have cubic_threshold_le : 4 * r 5 + 4 ≤ r 6 := o 5
  have order_dvd_two_pow : 4 * r 6 + 4 ≤ r 7 := o 6
  have mul_count_le_two_pow_succ : 4 * r 7 + 4 ≤ r 8 := o 7
  have parameter_product_le_degree : 4 * r 8 + 4 ≤ r 9 := o 8
  have one_le_gamma : 4 * r 9 + 4 ≤ r 10 := o 9
  have s : ∀ x ∈ polar_bilinear_form D (r 5), ∀ y ∈ D.X, _ ≤ (r 8 : ℝ) * _ * _ := fun x p y q => analytic_derivative_of_iterated_bounds bs (by omega) (h 5) (h 6) (h 7) matrix_transform_bound_mono_1 (hk 6) co p q
  have w : ∀ x, 0 ≤ ‖C.θ 3 x‖ ^ 2 * sum_100 D x ^ k := fun x => mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) k)
  have ind : ∀ j : ℕ, ∀ y ∈ D.X, ‖y‖ ≤ 2 ^ j * r 5 → 1 ≤ r 9 * (r 5 ^ j * (‖C.θ 3 y‖ ^ 2 * sum_100 D y ^ k)) := fun j => by
    induction j with
    | zero =>
      intro y m q
      have := s y ⟨m, by simpa using q⟩ _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients
      rw [nm.sc, one_pow, mul_right_comm] at this
      rw [pow_zero, one_mul]
      refine this.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ annihilator_bound_pos.le (valuation_entry_le_factor_mul_norm_sq (b := r 8)
        (frame_residual.trans (Nat.cast_le.2 (show r 5 ≤ r 6 by omega))) ((h 6).2.2.2.1.trans (show r 7 ≤ r 8 by omega))) 2) (Nat.cast_nonneg _)).trans ?_) (w y))
      rw [sq]
      exact_mod_cast (h 8).2.2.1
    | succ j ih =>
      intro y m q
      obtain ⟨γ, p, u, t, v⟩ := eventually_one_le_weighted_norm_sq y m
      obtain ⟨α, i, z⟩ := (c1 3 u (bounded_projection_data_mono t (by omega))).exists_maximal_ideal_of_valuation
      have v1 : ‖arithmeticAction_1 γ y‖ / r 3 ≤ (1 + ‖y‖) / 4 := by
        rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) four_pos]
        refine (mul_le_mul_of_nonneg_right ((c1 1 u t).sys y m γ (Moc_103.algebraic_adjoin_of_dimension_gap p) v) zero_le_four).trans ?_
        rw [mul_right_comm, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show r 2 * 4 ≤ r 3 by omega)) (by positivity)
      have v2 : (4 : ℝ) * r 4 + 4 ≤ 2 ^ j * r 5 := le_trans (by exact_mod_cast parameter_product_le_1) (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))
      have v3 : ‖aeval_preserves_congruence D α (arithmeticAction_1 γ y)‖ ≤ r 4 + _ := z _ v
      have le_mul_pow_succ_of_div_le : (0 : ℝ) ≤ r 4 := Nat.cast_nonneg _
      rw [pow_succ, mul_right_comm] at q
      refine (ih (aeval_preserves_congruence D α (arithmeticAction_1 γ y)) (i.1.2.2.2 _ (Moc_103.mem_domain_of_mem_compact v)) (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [pow_succ _ j, mul_assoc, ← weighted_theta_norm_invariant cn bs.2.2.1 p m]
      exact mul_le_mul_of_nonneg_left (hk 4 α i k (by omega) bs _ (Moc_103.mem_domain_of_mem_compact v)) (pow_nonneg (Nat.cast_nonneg _) j)
  refine ⟨le_trans (le_of_sq_le_sq ((s _ ⟨analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, frame_residual⟩ y m).trans ?_) (mul_pos annihilator_bound_pos annihilator_bound_pos).le) (sum_compl_map_mul (a := r 8) (a' := r 6) (by omega)), ?_⟩
  · rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) ((sqrt_error_le_log_bound cn analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients).trans_eq (by rw [nm.sc, one_pow]))).trans
      ((le_annihilator_bound (by omega)).trans (le_self_pow₀ one_le_aeval_annihilator_bound two_ne_zero))) (sq_nonneg _)
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := exists_nat_pow_near (analytic_on_complex_ball.P.one_le_log_norm_discr_sum y) one_lt_two
  have v1 : (r 5 : ℝ) ^ j ≤ exi_101 (r 5) y := (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (r 5).lt_two_pow_self.le) j).trans
    ((pow_right_comm 2 (r 5) j).trans_le (pow_le_pow_left₀ (by positivity) (derivation_coordinate_eq_sum.trans (le_mul_of_one_le_left (zero_le_one.trans (analytic_on_complex_ball.P.one_le_log_norm_discr_sum y))
      (Nat.one_le_cast.2 (by omega)))) _))
  have v2 := (ind j y m ((le_add_of_nonneg_left zero_le_one).trans (deriv_eq_sub_base_value.le.trans ((pow_succ _ _).trans_le (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show 2 ≤ r 5 by omega)) (by positivity)))))).trans (mul_le_mul (le_annihilator_bound (y := y) (by omega))
      (mul_le_mul v1 (sqrt_error_le_log_bound cn m) (w y) annihilator_bound_pos.le) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) j) (w y)) annihilator_bound_pos.le)
  refine le_of_sq_le_sq ((one_pow 2).trans_le (v2.trans ?_)) (mul_nonneg annihilator_bound_pos.le (norm_nonneg _))
  rw [← mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right ((sum_compl_map_mul (by omega)).trans (le_self_pow₀ one_le_aeval_annihilator_bound two_ne_zero)) (sq_nonneg _)
theorem exists_fixed_tripotent_of_idempotent (g : GradedFractionGenerators F) (nm : ExplicitInequalities_1 F S) (hk : siegel_uniformization_of_galois_compatibility F S) (matrix_transform_bound_mono_1 : analytic_differential_criterion F) (eventually_one_le_weighted_norm_sq : matrix_norm_bound_1 F) (c1 : analytic_matrix_data F) (co : smooth_continuity_condition_2 F) (sz : normal_level_definability_and_projection F) : nilpotent_period_map_det_norm_criterion (mem_succ_of_bounded_iteration F) S :=
  fun D R _ s l => analytic_matrix_of_recurrence cn (r := fun j => F^[j] R) (optional_place_transition g s) (iterate_le_of_le_ninety_nine g l) (nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩)
    (fun j => valuation_derivation_principle.at hk g s j (j + 1)) (matrix_transform_bound_mono_1.at g s 5 6) (eventually_one_le_weighted_norm_sq D R _ s le_rfl) (fun j => c1.at g s j (j + 1)) (co.at g s 0 6) (sz.at g s 0 5).2.1
end PolynomialMethods.multivariate_polynomial_condition_29.AnalyticMatrixFunctions
