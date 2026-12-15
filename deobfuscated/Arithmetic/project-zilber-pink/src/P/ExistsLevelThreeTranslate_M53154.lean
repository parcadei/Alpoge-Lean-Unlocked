import P.RelationFactorialBound_M79855

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S MvPolynomial
open ArithmeticMatrix hiding FiniteRelationWitnesses
open SiegelGeometry (WittCoordinateLift FiniteRelationWitnesses power_series_order_ideal exi_130 number_field_evaluation_estimate Sig_100 relation_witness_subsets)
open is_admissible_matrix (co theta_coordinate_value_pow_four_transform is_semisimple_ad_of_commuting local_component_lifting is_admissible_complex_matrix analytic_index_space)
open PolynomialMatrix_4 (E Le ContainsSpecialLinear_1 con_101 valuation_comparison_of_relations exists_alg_hom_of_relations)
open PolynomialMethods.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

theorem exists_level_three_translate (a : EmbeddingWeightHypotheses) (go : differentiable_function_integral_estimate.square_corner_number_field_polynomial_condition) (mu : square_corner_polynomial_reduction_condition) : analytic_locus_condition := fun g M r R lv exists_common_period_mod_ideal => by
  classical
  have G := go g M (lv.mono (by norm_num) le_rfl)
  have l := G.good.field_tower_polynomial_criterion
  have H : is_admissible_matrix.subfield_descent.WeightedAutomorphyFactor := ⟨a.G.f.matrix_nondegenerate, a.G.f.binary_map_property_1, a.l.scalar_field_condition, a.l.group_field_condition, a.l.continuous_group_condition, a.l.analytic_matrix_condition_20⟩
  have combine_algebra_blocks := a.b.adm_100 g r M _ _ G.good
  have c0 := fun (T : WittCoordinateLift (g + r)) t => is_admissible_matrix.subfield_descent.coeff_none_eq_eval (M := M) a.b.hB1 (T := T) t
  have m : M ≤ R := (PolynomialMatrix_4.le_expansion 95 M).trans exists_common_period_mod_ideal.1
  have h_loc_15100 : ContainsSpecialLinear_1 R := lv.indexed_integral_expression.mono m
  have g1 : g ≤ R := le_self_add.trans exists_common_period_mod_ideal.2
  have r1 : r ≤ R := le_add_self.trans exists_common_period_mod_ideal.2
  have M0 := lv.1
  have d0 : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, 0 < lift_radius T := fun T t => t.2.2.det_pos
  refine ⟨_, valuation_comparison_of_relations h_loc_15100 (relation_factorial_bound g1 m).mono, ⟨by positivity, fun β h => ?_⟩, ?_, fun T₁ t₁ => ?_, fun T₁ t₁ => ?_⟩
  · obtain ⟨matrix_family_bilinear_form, p⟩ := (combine_algebra_blocks.mem β).1 h
    obtain ⟨γ₀, b, c, d⟩ := H.exists_approx_of_decomposition_invariant matrix_family_bilinear_form
    have k : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ s : ℂ, co M (SiegelGeometry.arithmeticAction_1 β.1 T) = s • co M T → number_field_evaluation_estimate M (SiegelGeometry.arithmeticAction_1 γ₀.1 (local_component_lifting T)) = s • number_field_evaluation_estimate M (local_component_lifting T) :=
      fun T t s hs => funext fun x => by rw [← H.local_lift_equivariant d t, ← c0 _ (H.aeval_mem_valuation_subring_2 matrix_family_bilinear_form t), hs, Pi.smul_apply, c0 T t]; rfl
    refine ⟨matrix_family_bilinear_form, fun T t => (p T t).imp fun s u => ⟨u.2, ?_⟩⟩
    rw [(H.ad_cube_apply_eq_ad_apply g r).2.2.1 β matrix_family_bilinear_form, H.projection_eq_of_decomposition d]
    refine (mu g M _ l).1 γ₀ s _ t.2 (((H.a2 g M _ l).1 γ₀).2 fun τ hτ => ?_) (k T t s u.2)
    obtain ⟨s, x, y⟩ := p _ (H.pow_mul_mem_of_span_mul_le hτ 0 isSymm_zero)
    have := k _ (H.pow_mul_mem_of_span_mul_le hτ 0 isSymm_zero) s y
    rw [H.local_component_lifting_recover hτ 0 isSymm_zero] at this
    exact ⟨s, x, this⟩
  · obtain ⟨C, _, _, _, p, -, -, -, s⟩ := large_degree_power_bounds l
    exact ⟨C, fun T t => (s _ t.2).1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (congrArg _ (c0 T t i)).ge.trans (norm_le_pi_norm _ _)) 4) (d0 T t).le) p)⟩
  · obtain ⟨⟨U, hU, u⟩, w⟩ := combine_algebra_blocks.off T₁ t₁
    choose c hc using w
    have transfer_invariant_valuation_predicate := is_admissible_matrix.B.BlockMatrixModel.denominator_bound_of_uniform_card (r := r) ⟨a.G.f.matrix_nondegenerate, a.G.f.binary_map_property_1, a.G.f.siegel_integral_data, a.l.scalar_field_condition, a.l.group_field_condition, a.l.continuous_group_condition, a.l.analytic_matrix_condition_20, a.b.integral_polynomial_condition_33, a.b.hB1,
      a.b.admissible_rational_data⟩ G
    have cd := G.good.base.card U hU
    obtain ⟨is_compatible_lie_extension, exists_symplectic_action_with_shift⟩ := bounded_analytic_chart_at_prime g1 exists_common_period_mod_ideal.1
    generalize is_admissible_matrix.AnalyticFieldExtensions.bounded_analytic_chart_of_prime g (E 95 M) = N at transfer_invariant_valuation_predicate is_compatible_lie_extension exists_symplectic_action_with_shift
    refine ⟨(4 ^ g + Fintype.card (analytic_index_space r)) * N, valuation_comparison_of_relations h_loc_15100 (.mul (.add (.pow .exists_exponential_counting_parameters (.measure_singleton_eq_zero g1)) (.hei_100 (b := r * r + 1) ?_
      (.add (.mul (.measure_singleton_eq_zero r1) (.measure_singleton_eq_zero r1)) .exists_exponential_counting_parameters))) exists_symplectic_action_with_shift.mono), ((∏ x ∈ U, X (none, x)) * ∏ o, X (o, c o)) ^ N, .pow (.mul ?_ ?_) N, ?_,
      2 ^ N, fun T t i j => ?_⟩
    · rw [Fintype.card_option]
      exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp))
    · simpa [cd] using IsHomogeneous.prod U _ (fun _ => 1) fun x _ => isHomogeneous_X ℂ ((none, x) : is_admissible_complex_matrix g r M)
    · simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun o _ => isHomogeneous_X ℂ ((o, c o) : is_admissible_complex_matrix g r M)
    · simpa only [map_pow, map_mul, map_prod, eval_X] using pow_ne_zero N (mul_ne_zero u (Finset.prod_ne_zero_iff.2 fun o _ => hc o))
    simp only [map_pow, map_mul, map_prod, eval_X, norm_pow, norm_mul]
    rw [norm_prod Finset.univ]
    have p1 : ‖∏ x ∈ U, co M T (none, x)‖ ≤ ‖co M T‖ ^ 4 ^ g := by
      rw [norm_prod, ← cd, ← Finset.prod_const]
      gcongr
      exact norm_le_pi_norm _ _
    have p0 := norm_nonneg (∏ x ∈ U, co M T (none, x))
    replace transfer_invariant_valuation_predicate := fun Y y k k' => transfer_invariant_valuation_predicate T t U hU Y y k k' i j
    generalize ‖∏ x ∈ U, co M T (none, x)‖ = p at *
    by_cases z : p * ∏ o, ‖co M T (o, c o)‖ = 0
    · rw [z, zero_pow is_compatible_lie_extension, mul_zero]; positivity
    replace p0 := p0.lt_of_ne' (left_ne_zero_of_mul z)
    have z0 := fun o => (norm_nonneg _).lt_of_ne' (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul z) o (Finset.mem_univ o))
    have A := (one_le_div p0).2 p1
    have B := fun o => (one_le_div (z0 o)).2 (norm_le_pi_norm (co M T) (o, c o))
    have vector_submodule_of_matrix := one_le_finset_product Finset.univ B
    have y2 : 2 ≤ 2 * (‖co M T‖ ^ 4 ^ g / p) * ∏ o, ‖co M T‖ / ‖co M T (o, c o)‖ := by nlinarith
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (transfer_invariant_valuation_predicate _ y2 ((div_le_iff₀ p0).1 (by nlinarith)) fun o =>
      ((div_le_iff₀ (z0 o)).1 ?_).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun c => co M T (o, c)) _) (by linarith))))
      (by positivity)).trans_eq ?_
    · refine le_trans ?_ (le_mul_of_one_le_left (by linarith) (by linarith))
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
      exact le_mul_of_one_le_right (by linarith [B o]) (one_le_finset_product _ B)
    · rw [Real.exp_nat_mul, Real.exp_log (by linarith), ← mul_pow, pow_mul, ← mul_pow, mul_mul_mul_comm, ← Finset.prod_mul_distrib,
        mul_assoc 2, div_mul_cancel₀ _ p0.ne', Finset.prod_congr rfl fun o _ => div_mul_cancel₀ _ (z0 o).ne', Finset.prod_const, pow_add,
        mul_assoc, Finset.card_univ]
  · obtain ⟨⟨U, hU, u⟩, -⟩ := combine_algebra_blocks.off T₁ t₁
    have cd := G.good.base.card U hU
    refine ⟨U, cd.trans_le (valuation_comparison_of_relations h_loc_15100 (.pow .exists_exponential_counting_parameters (.measure_singleton_eq_zero g1))), u, fun k A => ?_⟩
    obtain ⟨K, hK⟩ := exists_nilpotent_stabilizer l hU k
    choose C C0 hC using fun x => (is_admissible_matrix.subfield_descent.fourier_jacobi_of_coordinates H a.b.hB1 G.good combine_algebra_blocks x).norm_sq_mul_pow_le_sum_of_squares
    obtain ⟨K', com_109, shifted_commutator_sandwich_eq_zero⟩ : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ x, C x * Real.exp (2 * Real.pi * (∑ i, ∑ j, |(is_admissible_matrix.subfield_descent.exists_bounded_conjugate_cocharacter x.1 i j : ℝ)|) * A) ≤ K' :=
      have := fun x (_ : x ∈ Finset.univ) => mul_nonneg (C0 x) (Real.exp_pos (2 * Real.pi * (∑ i, ∑ j, |(is_admissible_matrix.subfield_descent.exists_bounded_conjugate_cocharacter x.1 i j : ℝ)|) * A)).le
      ⟨_, Finset.sum_nonneg this, fun x => Finset.single_le_sum this (Finset.mem_univ x)⟩
    refine ⟨(K' ^ k) ^ 4 * K, fun T t b => le_trans ?_ (mul_le_mul_of_nonneg_left (hK _ t.2) (by positivity))⟩
    have : ‖co M T‖ ≤ K' * ‖number_field_evaluation_estimate M (local_component_lifting T)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => (hC x T t).trans (by
      rw [pow_one, mul_right_comm]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (is_admissible_matrix.subfield_descent.norm_equivariant_injection_le _ _ b) (C0 x)).trans (shifted_commutator_sandwich_eq_zero x)) (norm_nonneg _))
    rw [← mul_assoc, ← mul_pow, mul_left_comm, ← mul_pow, cd]
    simp only [c0 T t]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) this _) (norm_nonneg _)) 4) (pow_pos (d0 T t) _).le

end ArithmeticAlgebra.DirectSumDecomposition
