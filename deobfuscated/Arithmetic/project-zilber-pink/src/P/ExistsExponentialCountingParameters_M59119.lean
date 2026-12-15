import P.HeightGrowthBoundsMono_M77963
import P.ExistsQuarticDuplicationMatrix_M03552
import P.AnalyticRealEstimate_M06464

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.AnalyticMatrixFunctions
open finite_scale_index finite_scale_index.Z Matrix Filter Topology Metric
open analytic_on_complex_ball (differential_height_family_condition)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)

theorem exists_exponential_counting_parameters {a u : ℕ} {E μ b : ℝ} (a1 : 1 ≤ a) (inverse_matrix_relations : 0 ≤ E) (mu_ne_zero : 0 ≤ μ) (h : E ≤ a * Real.exp (-(μ / a))) (l : (u * (a * a) : ℕ) ≤ b) :
    E / b * (u * (1 + μ)) ≤ 1 := by
  have a2 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 a1
  have k : 1 + μ ≤ a * Real.exp (μ / a) := le_trans (by rw [mul_add, mul_div_cancel₀ _ (by positivity)]; linarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  have := mul_le_mul h k (by positivity) (by positivity)
  rw [mul_mul_mul_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  rw [div_mul_eq_mul_div, mul_left_comm]
  push_cast at l
  exact div_le_one_of_le₀ ((mul_le_mul_of_nonneg_left this u.cast_nonneg).trans l) (le_trans (by positivity) l)
theorem graded_analytic_family_bound (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {R a u b : ℕ} (n : D.n ≤ a) (RationalAutomorphismLevel : R ≤ a) (a1 : 1 ≤ a) (weighted_projectors_mul_inverse : a ≤ u)
    (u1 : a * (a * (1 + a) * (1 + a)) ≤ u) (mem_subfield_of_algebraic_sequence : (a * (1 + a)) ^ a ≤ u) (l : (a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) * (a * a) ≤ b)
    (jac : analytic_jacobian_condition R a C) (nu : analytic_projection_condition a C) (up : exists_compact_translate_with_exp_decay a C) (ch : differential_valuation_family_criterion D R a) (sz : domain_matrix_and_nilpotent_norm_bounds D a) : frame_jacobian_det_lower_bound R b C := fun c coordinate_transform x m t r bounded_relation_complexity_of_section_coordinate eval_append_rename_right => by
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨-, -, -, -, integral_of_derivation_valuation_bounds⟩ := dyadic_quadratic_valuation_bound D c
  obtain ⟨-, c1, -⟩ := (ch.2 c coordinate_transform).2.2 x m.1
  obtain ⟨x0, x1, -⟩ := c.bij.2 x m.1
  have xa : ‖x‖ ≤ a := m.2.trans (Nat.cast_le.2 RationalAutomorphismLevel)
  have y := bounded_relation_complexity_of_section_coordinate.2 _ m.1
  obtain ⟨γ, g, -, -, -, e⟩ := up _ y
  have g' := holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level g
  obtain ⟨s, derivation_residue_set, mv⟩ : ∃ s, differential_height_family_condition D s ∧ ∀ y, s *ᵥ y = arithmeticAction_1 γ (t *ᵥ y) := ⟨_, PolynomialDifferentials_2.finite_family_condition_mul (PolynomialDifferentials_2.lift_satisfies_family_condition g') bounded_relation_complexity_of_section_coordinate, fun y => (mulVec_mulVec _ _ _).symm⟩
  have par : ∀ z ∈ D.X, ∀ i, exists_intermediate_field_with_indep_generators (C.θ 3) i (t *ᵥ z) = exists_intermediate_field_with_indep_generators (C.θ 3) i (s *ᵥ z) ∧ (C.θ 3 (s *ᵥ z) i ≠ 0 → C.θ 3 (t *ᵥ z) i ≠ 0) := fun z w i => by
    obtain ⟨q, q0, e⟩ := (B.sep _ (bounded_relation_complexity_of_section_coordinate.2 _ w) _ (analytic_on_complex_ball.P.matrix_action_mem_of_maps_le g' (bounded_relation_complexity_of_section_coordinate.2 _ w))).2 ⟨γ, g, rfl⟩
    rw [mv]
    exact ⟨funext fun j => by simp only [exists_intermediate_field_with_indep_generators, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ q0],
      fun z o => z (by rw [e, Pi.smul_apply, o, smul_zero])⟩
  have ana_103 : ∀ t, differential_height_family_condition D t → ∀ i, ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => C.θ 3 (t *ᵥ c.pt v) i) v := fun t bounded_relation_complexity_of_section_coordinate i v wed_100 =>
    (((integral_of_derivation_valuation_bounds _).1 (B.integral_of_derivation_valuation_bounds i).1 _ (c.bij.2 _ (bounded_relation_complexity_of_section_coordinate.2 _ (c.bij.1 v wed_100).1)).1).comp (f := fun v => c.cd (t *ᵥ c.pt v)) (PolynomialDifferentials_2.analytic_real_estimate D c t bounded_relation_complexity_of_section_coordinate v wed_100).1).congr
      ((c.op.1.eventually_mem wed_100).mono fun v wed_100 => congrArg (C.θ 3 · i) (c.bij.2 _ (bounded_relation_complexity_of_section_coordinate.2 _ (c.bij.1 v wed_100).1)).2.1)
  rw [← mv] at e
  have y' := derivation_residue_set.2 _ m.1
  have ne := B.model.ne _ y'
  obtain ⟨i₀, -, homogeneous_relation_matrix⟩ := Finset.univ.exists_max_image (fun i => ‖C.θ 3 (s *ᵥ x) i‖) ((Function.ne_iff.1 ne).imp fun _ _ => Finset.mem_univ _)
  have h_loc_10280 := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => homogeneous_relation_matrix i (Finset.mem_univ _)
  have one : ∀ i, ‖exists_intermediate_field_with_indep_generators (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1 := fun i => by
    rw [(par x m.1 i₀).1]
    exact (norm_div _ _).trans_le (div_le_one_of_le₀ (homogeneous_relation_matrix i (Finset.mem_univ _)) (norm_nonneg _))
  obtain ⟨I, hI⟩ := jac c coordinate_transform x m t i₀ bounded_relation_complexity_of_section_coordinate one ((par x m.1 i₀).2 (norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le h_loc_10280)))
  have inverse_matrix_relations : 0 ≤ exists_valuation_witnesses C (t *ᵥ x) := Moc_103.valuation_witness_nonneg
  have w := exists_exponential_counting_parameters a1 inverse_matrix_relations (norm_nonneg _) e (Nat.cast_le.2 l)
  have l' := (Nat.le_mul_of_pos_right _ (Nat.mul_pos a1 a1)).trans l
  have wei_121 : 0 ≤ exists_valuation_witnesses C (t *ᵥ x) / b := by positivity
  have tez_100 := (le_mul_of_one_le_right wei_121 (one_le_mul_one_add_norm (a1.trans (Nat.le_add_right _ _)))).trans w
  have p1 : 0 < exi_101 a x := annihilator_bound_pos
  have p2 : 0 < exi_101 ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x) := annihilator_bound_pos
  have r1 : r ≤ ‖C.θ 3 (s *ᵥ x)‖ * (exi_101 a x)⁻¹ / (4 * exi_101 ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x)) := by
    have k := pow_le_one₀ (n := a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) (by positivity) w
    have shifted_commutator_sandwich_eq_zero : 4 * exi_101 a x ≤ exi_101 (4 * u) (s *ᵥ x) := le_trans (by push_cast; linarith [valuation_entry_le_factor_mul_norm_sq xa mem_subfield_of_algebraic_sequence]) (le_annihilator_bound (by omega))
    have mul_106 := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left shifted_commutator_sandwich_eq_zero p2.le).trans (sum_compl_map_mul le_rfl)) (annihilator_bound_pos (b := a) (y := s *ᵥ x)).le).trans
      (sum_compl_map_mul le_rfl)
    rw [mul_pow] at k
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := ((mul_le_mul (eval_append_rename_right.trans_le (pow_le_pow_of_le_one wei_121 tez_100 l')) mul_106 (mul_pos annihilator_bound_pos (by positivity)).le (by positivity)).trans k).trans
      (nu _ y').2
    rw [mul_left_comm] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    exact le_of_eq_of_le (by ring) (le_of_mul_le_mul_left ad_mul_vec_eq_inclusion_mul_ad_mul_projection annihilator_bound_pos)
  have shifted_commutator_sandwich_eq_zero := fun v (wed_100 : v ∈ ball (c.cd x) r) => Moc_103.analytic_comp_along_curve (F := fun v => C.θ 3 (s *ᵥ c.pt v)) (i₀ := i₀) (δ := (exi_101 a x)⁻¹)
    (P := exi_101 ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x)) (v₁ := c.cd x) (differentiableOn_pi.2 fun i v wed_100 =>
    (ana_103 s derivation_residue_set i v (c1 v (ball_subset_closedBall wed_100)).1).differentiableAt.differentiableWithinAt) (fun v wed_100 => by
      obtain ⟨v1, v2⟩ := c1 v (ball_subset_closedBall wed_100)
      have v3 : ‖c.pt v‖ ≤ 1 + a := (norm_le_insert' _ x).trans ((add_comm _ _).trans_le (add_le_add (v2.trans
        ((mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 wed_100).le p1.le).trans_eq (mul_inv_cancel₀ p1.ne'))) xa))
      refine (nu _ (derivation_residue_set.2 _ (c.bij.1 v v1).1)).1.trans (annihilator_bound_mono_1 (a := u) ((pi_norm_le_iff_of_nonneg annihilator_bound_pos.le).2 fun i =>
        (PolynomialDifferentials_2.abs_mul_vec_apply_le ((sz.1 x m.1).2.2 s derivation_residue_set.1) _ i).trans (le_trans ?_ ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 u1) (by positivity)).trans
          (mul_one_add_norm_le_annihilator_bound (y := s *ᵥ x) (a1.trans weighted_projectors_mul_inverse))))) le_rfl)
      refine (mul_le_mul (Nat.cast_le.2 n) (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl xa)
        (by positivity)) a.cast_nonneg) v3 (norm_nonneg _) (by positivity)) (by positivity) a.cast_nonneg).trans_eq ?_
      push_cast; ring) (inv_pos.2 p1) (by rwa [x1]) (by rwa [x1]) ((mem_ball.1 wed_100).trans_le (by rw [x1]; exact r1))
  have mul_106 : ∀ v ∈ ball (c.cd x) r, v ∈ c.Ω ∧ C.θ 3 (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖exists_intermediate_field_with_indep_generators (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3 := fun v wed_100 =>
    have o := (c1 v (ball_subset_closedBall (shifted_commutator_sandwich_eq_zero v wed_100).1)).1
    ⟨o, (par _ (c.bij.1 v o).1 i₀).2 (shifted_commutator_sandwich_eq_zero v wed_100).2.1, (congrArg norm (par _ (c.bij.1 v o).1 i₀).1).trans_le (shifted_commutator_sandwich_eq_zero v wed_100).2.2⟩
  have norm_bound_operator_action : a ≤ b := (Nat.le_add_right _ _).trans l'
  exact ⟨i₀, I, eval_append_rename_right.trans_le (pow_le_one₀ wei_121 tez_100), one, fun v wed_100 => analyticAt_pi_iff.2 fun p =>
    (ana_103 t bounded_relation_complexity_of_section_coordinate _ v (mul_106 v wed_100).1).div (ana_103 t bounded_relation_complexity_of_section_coordinate _ v (mul_106 v wed_100).1) (mul_106 v wed_100).2.1, mul_106, eval_append_rename_right.trans_le ((pow_le_pow_of_le_one wei_121 tez_100 norm_bound_operator_action).trans
      ((pow_le_pow_left₀ wei_121 (div_le_div_of_nonneg_left inverse_matrix_relations (Nat.cast_pos.2 a1) (Nat.cast_le.2 norm_bound_operator_action)) a).trans hI))⟩
theorem prod_pow_le_of_coordinate_bounds {a : ℕ} (h : 3 ≤ a) : ∃ u, a ≤ u ∧ a * (a * (1 + a) * (1 + a)) ≤ u ∧ (a * (1 + a)) ^ a ≤ u ∧
    (a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) * (a * a) ≤ AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[3] a := by
  have l := AckermannBounds_1.translated_subobject_le a
  have l1 := AckermannBounds_1.translated_subobject_le (AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic a)
  have exists_square_decomposition_of_quartic := AckermannBounds_1.reduced_gram_coordinate_bound a
  have exi_119 := AckermannBounds_1.pow_le_span_bounded_monomials (x := a) (a := a + 2) (b := 4) le_rfl (by omega)
  have exists_affine_fourth_power_repr := AckermannBounds_1.pow_le_span_bounded_monomials (x := AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic a) (a := a * (1 + a)) (b := a) (le_trans (Nat.mul_le_mul (by omega) (by omega))
    (exists_square_decomposition_of_quartic.trans (Nat.le_add_right _ _))) (l.trans (Nat.le_add_right _ _))
  have count_le_succ_height_mul_pi : _ ≤ AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[3] a := AckermannBounds_1.pow_le_span_bounded_monomials (x := AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic (AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic a)) (b := 5) le_rfl (Nat.add_le_add_right (h.trans (l.trans l1)) 2)
  refine ⟨_, l.trans l1, le_trans (le_trans ?_ exi_119) l1, exists_affine_fourth_power_repr, le_trans ?_ count_le_succ_height_mul_pi⟩
  · rw [show (a + 2) ^ 4 = (a + 2) * ((a + 2) * (a + 2) * (a + 2)) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  · have := l.trans l1
    generalize AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic (AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic a) = u at this
    exact (Nat.mul_le_mul (Nat.add_le_add this (Nat.add_le_add_right (Nat.mul_le_mul (show _ ≤ 3 * u + 1 by omega) (Nat.add_le_add_right this 1)) _))
      (Nat.mul_le_mul this this)).trans (Nat.le.intro (k := u ^ 5 + 7 * u ^ 4 + 31 * u ^ 3 + 79 * u ^ 2 + 80 * u + 32) (by ring))
theorem analytic_derivative_of_polynomial_condition (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (g : GradedFractionGenerators F) (jac : polynomial_boundedness F S) (nu : nilpotent_period_map_det_norm_criterion F S) (up : SubobjectUltraproduct F S) (ch : differential_continuity_condition_36 F) (sz : normal_level_definability_and_projection F) :
    chart_jacobian_lower_bound (mem_succ_of_bounded_iteration F) S := fun D R b s l => by
  have RationalAutomorphismLevel : R ≤ F R := J.iterate_le_succ_level g zero_le_one R
  have B : ContainsSpecialLinear_1 (F R) := s.1.trans RationalAutomorphismLevel
  obtain ⟨u, u0, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := prod_pow_le_of_coordinate_bounds (a := F R) (le_trans (by omega) B)
  exact graded_analytic_family_bound dyadic_quadratic_valuation_bound (s.2.1.1.trans RationalAutomorphismLevel) RationalAutomorphismLevel (le_trans (by omega) B) u0 u1 mem_subfield_of_algebraic_sequence (triple_sub_one_mul_eq_zero.trans ((AckermannBounds_1.special_linear_small_rank B).trans
    ((iterate_mono_3 (i := 1) (k := 2) g R).trans (iterate_le_of_le_ninety_nine g l)))) (jac D R _ s le_rfl) (nu D R _ s le_rfl) (up D R _ s le_rfl) (ch D R _ s le_rfl)
      (sz D R _ s le_rfl)
end PolynomialMethods.multivariate_polynomial_condition_29.AnalyticMatrixFunctions
