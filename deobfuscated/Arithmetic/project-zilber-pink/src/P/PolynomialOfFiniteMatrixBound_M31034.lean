import P.ImageSubspaceLeEvaluation_M30945

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N

theorem polynomial_of_finite_matrix_bound (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) (ju : coordinate_derivative_condition) (tendsto_diagonal_of_uniform : normalized_witness_ratio_conditions) : matrix_submodule_compatibility := fun g =>
    ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (b.analytic_number_field_condition g) (b.module_compatibility g)) (ju g)) (tendsto_diagonal_of_uniform g))
    fun M M0 ⟨⟨⟨⟨c, 𝒯, hg⟩, ha⟩, ju⟩, tendsto_diagonal_of_uniform⟩ r 𝔲 D g₁ r₁ V ε hV hε => by
  classical
  have combine_algebra_blocks := b.adm_100 g r M c 𝒯 hg
  have hs := (ha r 𝔲 D).1
  obtain ⟨c₁, _, hg₁⟩ := (b.analytic_number_field_condition g₁).choose_spec.2 _ (b.analytic_number_field_condition g₁).choose_spec.1 dvd_rfl
  have c0 := lt_min hg.red.1 hg₁.red.1
  obtain ⟨Γ, hΓ⟩ := combine_algebra_blocks.fin
  obtain ⟨⟨𝒮, s0, s1⟩, s2⟩ := b.matrix_admissibility g r M c 𝒯 hg 𝔲 D
  have := s0.fintype
  obtain ⟨N₀, weighted_projectors_mul_inverse⟩ := exists_uniform_expression_overhead G l D.symm g₁ r₁
  obtain ⟨B, hB⟩ : ∃ B, ∀ U (T : WittCoordinateLift (g₁ + g + (r₁ + r))), finite_evaluation_comparison U T < B ∧ matrix_comparison_of_valuative_condition U T < B := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  have h_loc_9411 : ∀ γ : Γ.filter laurent_series_compatible, laurent_series_compatible γ.1 := fun γ => (Finset.mem_filter.1 γ.2).2
  choose Z int_109 using fun (γ : Γ.filter laurent_series_compatible) (Z : 𝒮) => exists_filtered_rational_section G l combine_algebra_blocks Z.1 (h_loc_9411 γ)
  choose C hC using fun x : (Γ.filter laurent_series_compatible × 𝒮) × Fin B × Fin B => parametric_matrix_valuation_bound G l k b M0 hg (ha r 𝔲 D)
    (closed_of_laurent_compatible G b hg D (h_loc_9411 x.1.1) hV).1 (Z x.1.1 x.1.2) g₁ r₁ c0 hε x.2.1 x.2.2
  refine ⟨(∑ x, C x) * (1 + N₀ : ℕ) ^ ε, fun s hs' n N S exists_symplectic_action_with_shift h1 h2 h3 => ?_⟩
  obtain ⟨γ₁, r1, r2⟩ := (l.continuous_group_condition g₁ r₁).2.2.2.2.2.2 _ (fun τ h => (hg₁.red.2 τ h).imp fun _ => valuation_family_coefficient_transfer c0 (min_le_right _ _)) s hs'
  rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul] at h3
  obtain ⟨x, S', t1, t2, matrix_submodule_bound_combined⟩ := exists_fiber_sum_ge_div C (fun x p => ∃ q ∈ theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (D.θ p) (D.θ q) ∧ arithmeticAction_1 x.1.1.1.1 q ∈ (Z x.1.1 x.1.2).Pol_101 ∧
      period_matrix_bound_3 (min c c₁) (arithmeticAction_1 x.1.1.1.1 q) ∧ arithmeticAction_1 x.1.1.1.1 q ∈ arithmeticAction_1 x.1.1.1.1 '' V ∩ (Z x.1.1 x.1.2).Z ∧
      D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le (arithmeticAction_1 x.1.1.1.1 q)) = n ∧ ∃ 𝔥, SmallRangeSequence 𝔥 (polynomial_sum_bound (arithmeticAction_1 γ₁.1 s) (arithmeticAction_1 x.1.1.1.1 q)) ∧ PolynomialExpressionBound 𝔥 ((1 + N₀) * N) ∧
        finite_evaluation_comparison (exists_uniform_bound_of_small_sq_integral 𝔥) (polynomial_sum_bound (arithmeticAction_1 γ₁.1 s) (arithmeticAction_1 x.1.1.1.1 q)) = x.2.1 ∧ matrix_comparison_of_valuative_condition (exists_uniform_bound_of_small_sq_integral 𝔥) (polynomial_sum_bound (arithmeticAction_1 γ₁.1 s) (arithmeticAction_1 x.1.1.1.1 q)) = x.2.2 ∧
        ∀ T ∈ theta_coordinate_value_pow_four_transform g r, SmallRangeSequence 𝔥 (polynomial_sum_bound (arithmeticAction_1 γ₁.1 s) T) → T ∈ D.map_aeval_eq_zero_of_ker_le (arithmeticAction_1 x.1.1.1.1 q)) (fun p hp => by
    obtain ⟨a1, a2, 𝔥, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := h1 p hp
    have m := closed_subset hV a1
    obtain ⟨Y, evr_100, blm_100⟩ := s1 p m
    obtain ⟨def_100, -, -, _, -, par_102⟩ := s2 Y p blm_100
    obtain ⟨-, n1, -, power_growth_estimate_of_le_pow⟩ := ((l.module_condition_1 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ q ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p, q ∈ Y.Z :=
      ⟨_, power_growth_estimate_of_le_pow.ge ⟨_, (par_102.self_of_nhdsWithin m).1, rfl⟩, (par_102.self_of_nhdsWithin m).2⟩
    obtain ⟨γ, g1, g2⟩ := (l.continuous_group_condition g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => valuation_family_coefficient_transfer c0 (min_le_left _ _)) q bracket_quadratic_form_le.1
    obtain ⟨γ', lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := (hΓ γ g1).2
    have determinant_bounds_of_local_subgroups := matrix_action_mem_of_maps_le G l (germ_computable_of_mem l polynomial_bound_of_joint_filtration) bracket_quadratic_form_le.1
    have continuous_polynomial_of_lie_reduction : arithmeticAction_1 γ'.1 (arithmeticAction_1 (γ'⁻¹ * γ).1 q) = arithmeticAction_1 γ.1 q := by
      rw [← matrix_mul_action_eq_comp_apply G l (germ_computable_of_mem l polynomial_bound_of_joint_filtration) level_subgroup_of_matrix_and_polynomial bracket_quadratic_form_le.1, mul_inv_cancel_left]
    have matrix_bound_of_auxiliary_estimates := (D.sep p m _ determinant_bounds_of_local_subgroups).2 ⟨_, polynomial_bound_of_joint_filtration, q, bracket_quadratic_form_le, rfl⟩
    have local_valuation_bound_holds_2 := int_109 ⟨γ', Finset.mem_filter.2 ⟨lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩⟩ ⟨Y, evr_100⟩ _ polynomial_bound_of_joint_filtration q ⟨def_100 bracket_quadratic_form_le, definable_formula_exists_arrays⟩
    rw [mul_inv_cancel_left] at local_valuation_bound_holds_2
    have cl := (hs.sub _ (hs.least p m).1.1).1.1
    have e1 : D.map_aeval_eq_zero_of_ker_le (arithmeticAction_1 γ.1 q) = arithmeticAction_1 γ.1 '' D.map_aeval_eq_zero_of_ker_le p := by
      rw [((tendsto_diagonal_of_uniform r 𝔲 D V hV q bracket_quadratic_form_le.1).2 γ g1).2.1, ((tendsto_diagonal_of_uniform r 𝔲 D V hV p m).1 q bracket_quadratic_form_le.1 ((D.sep p m q bracket_quadratic_form_le.1).2 (mem_orbit_closure_of_mem _ bracket_quadratic_form_le))).1]
    obtain ⟨h_arg_3013, d1, d2⟩ := weighted_projectors_mul_inverse 𝔥 _ N a3 le_one_sub_inv_mul
    obtain ⟨δ, d3, -, analytic_complexity_bound⟩ := (l.analytic_continuity_1 g₁ r₁ g r).2.1 γ₁ γ r1 g1
    obtain ⟨h_arg_9682, valuation_bound_of_zero_free_polydisc⟩ := exists_rational_local_matrix_data G δ h_arg_3013
    have derivation_six_eq_zero := (d2 s hs' q bracket_quadratic_form_le.1).2 ⟨p, ((l.analytic_continuity_2 g r _ p n1).2.1 q bracket_quadratic_form_le).2.1.ge (mem_analytic_sequence_of_transform _ m), a3⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩⟩, ⟨Y, evr_100⟩), ⟨_, (hB (exists_uniform_bound_of_small_sq_integral h_arg_9682) (polynomial_sum_bound (arithmeticAction_1 γ₁.1 s) (arithmeticAction_1 γ.1 q))).1⟩,
      ⟨_, (hB (exists_uniform_bound_of_small_sq_integral h_arg_9682) (polynomial_sum_bound (arithmeticAction_1 γ₁.1 s) (arithmeticAction_1 γ.1 q))).2⟩), _, determinant_bounds_of_local_subgroups, matrix_bound_of_auxiliary_estimates, ?_⟩
    rw [continuous_polynomial_of_lie_reduction, e1]
    refine ⟨local_valuation_bound_holds_2.1, g2, ⟨⟨_, mem_of_closed_of_elimination hV a1 determinant_bounds_of_local_subgroups matrix_bound_of_auxiliary_estimates, continuous_polynomial_of_lie_reduction⟩, local_valuation_bound_holds_2.2⟩, (closed_of_laurent_compatible G b hg D g1 cl).2.2.trans a2, h_arg_9682,
      analytic_complexity_bound s hs' q bracket_quadratic_form_le.1 ▸ ((transfer_lie_bounds G l d3 valuation_bound_of_zero_free_polydisc).2.2 _ derivation_six_eq_zero.1).2.1 derivation_six_eq_zero, homogeneous_bound_prod_pow ((transfer_lie_bounds G l d3 valuation_bound_of_zero_free_polydisc).1 _ d1) (by nlinarith), rfl, rfl,
      fun T hT h => ?_⟩
    have f1 := matrix_action_mem_of_maps_le G l (admissible_inv l g1) hT
    have f2 := inverse_action_action G l (admissible_inv l g1) hT
    rw [inv_inv] at f2
    have map_ring_bifiltration_exp_mul_exp := ((transfer_lie_bounds G l (admissible_inv l d3) (rational_and_local_matrix_data_symm δ valuation_bound_of_zero_free_polydisc)).2.2 _ h.1).2.1 h
    rw [← f2, ← analytic_complexity_bound s hs' _ f1, inverse_action_action G l d3 (((l.analytic_continuity_1 g₁ r₁ g r).1 _ _).1.2 ⟨hs', f1⟩)] at map_ring_bifiltration_exp_mul_exp
    obtain ⟨T', lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩ := (d2 s hs' _ f1).1 map_ring_bifiltration_exp_mul_exp
    exact ⟨_, mem_of_closed_of_elimination cl (iterate_two_pow_le_ack T' lie_bracket_matrix_intertwine.1 bracket_eq_zero_of_fixed) f1 (polarization_symm ((D.sep _ f1 _ lie_bracket_matrix_intertwine.1).2 (mem_orbit_closure_of_mem _ lie_bracket_matrix_intertwine))), f2⟩) h3
  choose! q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data using t2
  obtain ⟨T, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248⟩ := hC x _ r2 n _ (S'.image fun p => arithmeticAction_1 x.1.1.1.1 (q p)) (Nat.mul_pos (by omega) exists_symplectic_action_with_shift)
    (Finset.forall_mem_image.2 definable_exists_finite_coefficient_data) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (t1 hp) p' (t1 hp') (by
        obtain ⟨a, a0, a1⟩ := definable_formula_exists_arrays p hp
        obtain ⟨a', a2, a3⟩ := polarization_symm (definable_formula_exists_arrays p' hp')
        rw [← inverse_action_action G l (h_loc_9411 x.1.1) (bracket_quadratic_form_le p' hp'), ← show _ = arithmeticAction_1 _ (q p') from e, inverse_action_action G l (h_loc_9411 x.1.1) (bracket_quadratic_form_le p hp), a1,
          smul_smul] at a3
        exact ⟨_, mul_ne_zero a2 a0, a3⟩)])
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 u1
  exact ⟨p, t1 hp, ((tendsto_diagonal_of_uniform r 𝔲 D V hV p (closed_subset hV (h1 p (t1 hp)).1)).1 _ (bracket_quadratic_form_le p hp) (definable_formula_exists_arrays p hp)).2 (((tendsto_diagonal_of_uniform r 𝔲 D V hV _ (bracket_quadratic_form_le p hp)).2
    _ (h_loc_9411 x.1.1)).2.2 (e ▸ ju r 𝔲 D _ _ T (closed_of_laurent_compatible G b hg D (h_loc_9411 x.1.1) hV).1 mem_subfield_of_algebraic_sequence (e ▸ eva_104 p hp) triple_sub_one_mul_eq_zero u4 h_loc_20248))⟩
end is_admissible_matrix
