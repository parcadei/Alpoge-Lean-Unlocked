import P.PrimeTransformCondition_M19091
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.AbsoluteValueComparisonOfExtensionTest_M86979
import P.OperatorFamilyLipschitzBound_M84225

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix Complex Metric finite_scale_index.L finite_scale_index.Z.PolynomialDifferentials_2
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.polynomial_differentiation_condition_1 (com_124)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
local notation "log_growth_profile" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
variable {D : IsHypersurfacePresentation}
theorem norm_bound_of_entry_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (c : HomogeneousConePresentation D) (_ : D.n ≤ valuation_filtration_piece) (_ : c.N ≤ valuation_filtration_piece) (permuted_coordinate_valuation_gap : PolynomialMethods.ArithmeticLinearRelations.cone_reduction_condition D valuation_filtration_piece c) (hS : ∀ g, differential_height_family_condition D g → ∀ i j,
    |g i j| ≤ valuation_filtration_piece * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ valuation_filtration_piece * (1 + ‖g *ᵥ D.y₀‖)) (hB : ∀ i j, ‖c.B i j‖ ≤ valuation_filtration_piece) :
    ∃ k ≤ PolynomialMethods.A 30 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares (fun _ : True => exists_uniform_cone_exponent c) k := by
  obtain ⟨Φ, T, ε0, K0, fderiv_coordinate_map, h_arg_737, h_loc_15118, h_arg_10000⟩ := permuted_coordinate_valuation_gap
  have : valuation_filtration_piece ≤ valuation_filtration_piece := le_rfl
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, hk⟩ := PolynomialMethods.NumberFieldPolynomials_5.exists_power_dominating_polynomial (4 * log_growth_profile ^ 2 + 2 * (D.n * (valuation_filtration_piece * log_growth_profile) * (D.n * (D.n * (2 * log_growth_profile ^ 2) + 1) ^ D.n * (valuation_filtration_piece * log_growth_profile))) *
    (4 * log_growth_profile ^ 2) * (valuation_filtration_piece + valuation_filtration_piece * log_growth_profile) + D.n * (D.n.factorial * log_growth_profile ^ D.n) * (D.n * (valuation_filtration_piece * log_growth_profile) * (c.N * valuation_filtration_piece *
      (log_growth_profile * (c.N * (c.N.factorial * (6 * log_growth_profile) ^ c.N) * D.n)))))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hk
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at shifted_commutator_sandwich_eq_zero
  refine ⟨k, shifted_commutator_sandwich_eq_zero.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun κ _ θ V y E Y m a E2 h mixed_anticommutator_eq_scaled_delta AnalyticPolynomials_1 exi_136 ha li sp hu => ?_⟩
  replace hk := hk E E2
  have decode_assignment : 1 ≤ E := one_le_two.trans E2
  have inverse_matrix_relations : 0 < E := one_pos.trans_le decode_assignment
  have eventually_zero_of_wronskian_eq_zero : 0 < E ^ k := pow_pos inverse_matrix_relations k
  generalize E ^ k = W at hk eventually_zero_of_wronskian_eq_zero ⊢
  obtain ⟨g, g', bounded_relation_complexity_of_section_coordinate, ra', e, hg⟩ := exists_matrix_transport h.1
  have e' := mul_eq_one_comm.1 e
  have gb : ∀ i j, ‖g.map ofReal i j‖ ≤ (valuation_filtration_piece : ℝ) * E ∧ ‖g'.map ofReal i j‖ ≤ (valuation_filtration_piece : ℝ) * E := fun i j => by
    have s := hS g bounded_relation_complexity_of_section_coordinate i j
    have t := mul_le_mul (le_refl (valuation_filtration_piece : ℝ)) mixed_anticommutator_eq_scaled_delta (by positivity) K0.le
    rw [hg, inv_eq_right_inv e] at s
    exact ⟨(norm_real _).trans_le (s.1.trans t), (norm_real _).trans_le (s.2.trans t)⟩
  choose G q μ hc using fun l => (ha l).2.2
  have hT : ((Y : ℝ) + 1) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) AnalyticPolynomials_1 2
  obtain ⟨P, semiring_polynomial, h_loc_4849⟩ := exists_invariant_siegel_sum (V := V) (y := y) (fun l => exists_paired_siegel_actions_and_conjugation_sum (hc l) hT l) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at semiring_polynomial h_loc_4849
  have bounded_degree_functions := (Inv_100.const (by positivity) fun i j => (gb i j).2).mul ((semiring_polynomial.mono (K' := (D.n * (2 * E ^ 2) + 1) ^ D.n)
    ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) m).trans (pow_le_pow_right₀
      (le_add_of_nonneg_left (by positivity)) exi_136))).mul (Inv_100.const (by positivity) fun i j => (gb i j).1))
  have eA : ∀ w : Fin m → ℂ, g'.map ofReal * ((∑ l, (w l * μ l) • ad D.L ℂ fun i => (a l i : ℂ)) * g.map ofReal) =
      ad D.L ℂ (g'.map ofReal *ᵥ ∑ l, (w l * μ l) • fun i => (a l i : ℂ)) := fun w => by
    rw [SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq (product_automorphism_of_real_1 ra'.1).2 (map_of_real_mul_eq_one e'), ad_sum_1, mul_assoc]
    simp only [ad_smul_of_comm_ring]
  simp only [one_mul, zero_mul, mul_zero, zero_add, add_zero, map_of_real_mul_eq_one e', eA] at bounded_degree_functions
  have local_pair_relation := bounded_degree_functions.norm_sq_mul_pow_le_sum_of_squares.1
  generalize D.n * ((valuation_filtration_piece : ℝ) * E) * (D.n * (D.n * (2 * E ^ 2) + 1) ^ D.n * ((valuation_filtration_piece : ℝ) * E)) = R at bounded_degree_functions hk local_pair_relation
  obtain ⟨i₀, I₀, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := hu g bounded_relation_complexity_of_section_coordinate hg
  obtain ⟨U, hU⟩ : ∃ U, U = fun v => exists_intermediate_field_with_indep_generators θ i₀ (g *ᵥ c.pt v) ∘ I₀ := ⟨_, rfl⟩
  rw [← hU] at u1 triple_sub_one_mul_eq_zero
  have ub : ∀ v ∈ ball (c.cd D.y₀) E⁻¹, ‖U v‖ ≤ 3 := fun v wed_100 => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i => by
    rw [hU]; exact (norm_le_pi_norm (exists_intermediate_field_with_indep_generators θ i₀ (g *ᵥ c.pt v)) (I₀ i)).trans (mem_subfield_of_algebraic_sequence v wed_100).2
  have t1 : 0 ≤ E ^ 2 := by positivity
  have t2 : 0 ≤ 2 * R * (4 * E ^ 2) * (valuation_filtration_piece : ℝ)⁻¹⁻¹ := by positivity
  have matrix_submodule_bound_combined : 0 ≤ (valuation_filtration_piece : ℝ) * (2 * R * (4 * E ^ 2)) * E := by positivity
  obtain ⟨J, blo_104⟩ : ∃ J : ℝ, J = D.n * ((valuation_filtration_piece : ℝ) * E) * (c.N * (valuation_filtration_piece : ℝ) * (E * (c.N * (c.N.factorial * (6 * E) ^ c.N)))) := ⟨_, rfl⟩
  have complex_block_matrix : 0 ≤ J := by rw [blo_104]; positivity
  have integral_base_of_positive_level : 0 ≤ D.n * (D.n.factorial * E ^ D.n) * (J * D.n) := by positivity
  replace hk : 4 * E ^ 2 + 2 * R * (4 * E ^ 2) * (valuation_filtration_piece : ℝ)⁻¹⁻¹ + (valuation_filtration_piece : ℝ) * (2 * R * (4 * E ^ 2)) * E + D.n * (D.n.factorial * E ^ D.n) * (J * D.n) ≤ W :=
    le_of_eq_of_le (by rw [blo_104, inv_inv]; ring) hk
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := power_series_map_of_derivations bounded_degree_functions (by positivity) ε0 K0 fderiv_coordinate_map h_arg_737 (inv_pos.2 inverse_matrix_relations) u1.differentiableOn eventually_zero_of_wronskian_eq_zero (by rw [inv_inv]; linarith only [hk, t2, matrix_submodule_bound_combined, integral_base_of_positive_level])
    (by rw [div_inv_eq_mul]; linarith only [hk, t1, matrix_submodule_bound_combined, integral_base_of_positive_level]) (by rw [div_inv_eq_mul, inv_inv]; linarith only [hk, t1, t2, integral_base_of_positive_level])
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, ∀ ξ, fderiv ℂ U (c.cd D.y₀) (T (g'.map ofReal *ᵥ ξ)) = Λ ξ :=
    ⟨(fderiv ℂ U (c.cd D.y₀)).toLinearMap ∘ₗ T ∘ₗ (g'.map ofReal).mulVecLin, fun _ => rfl⟩
  simp only [(h_loc_15118 _).1, hΛ] at curve_point_vanishing_of_fiber_hypotheses
  have lb : ∀ ξ ∈ D.slice V y, ‖ξ‖ ≤ J * ‖Λ ξ‖ := fun ξ ⟨_, x, hx⟩ => by
    have p1 : D.pm y *ᵥ ξ = ξ := by rw [← hx]; exact fib_100.Ab.projection_mul_vec_idempotent h.1 x
    have p2 := fib_100.Ab.automorphism_intertwines_projection ra'.1 y
    rw [← hg, mulVec_mulVec, e', one_mulVec, hg] at p2
    have projection_eq_of_bracket_eq_zero : g.map ofReal *ᵥ c.B *ᵥ T (g'.map ofReal *ᵥ ξ) = ξ := by
      rw [(h_loc_15118 _).2, mulVec_mulVec ξ, ← p2, ← mulVec_mulVec, p1, mulVec_mulVec, map_of_real_mul_eq_one e, one_mulVec]
    have evr_100 := norm_mul_vec_le_card_mul (by positivity) (fun i j => (gb i j).1) (c.B *ᵥ T (g'.map ofReal *ᵥ ξ))
    have blm_100 := norm_mul_vec_le_card_mul K0.le hB (T (g'.map ofReal *ᵥ ξ))
    have def_100 := norm_le_of_derivative_det_lower_bound decode_assignment u1.differentiableOn ub triple_sub_one_mul_eq_zero (T (g'.map ofReal *ᵥ ξ))
    rw [projection_eq_of_bracket_eq_zero, Fintype.card_fin] at evr_100
    rw [Fintype.card_fin] at blm_100
    rw [hΛ] at def_100
    exact (evr_100.trans (mul_le_mul_of_nonneg_left (blm_100.trans (mul_le_mul_of_nonneg_left def_100 (by positivity))) (by positivity))).trans_eq
      (by rw [blo_104]; ring)
  obtain ⟨I', hI⟩ := exists_interpolating_coordinates _ (slice_finrank_eq h) Λ fun ξ m z => norm_le_zero_iff.1 ((lb ξ m).trans_eq (by rw [z, norm_zero, mul_zero]))
  have en : (D.dyadic_quadratic_valuation_bound V y : ℝ) ≤ D.n := Nat.cast_le.2 ((slice_finrank_eq h).symm.trans_le ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)))
  refine ⟨m, Fin.cons i₀ (I₀ ∘ I'), fun z => U (Φ (fif_100 (g'.map ofReal * (P z * g.map ofReal)))) ∘ I', exi_136,
    differentiableOn_pi.2 fun i => differentiableOn_pi.1 c2 (I' i), fun z hz => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i =>
      (norm_le_pi_norm _ (I' i)).trans (ub _ (c1 z hz).2.2), fun τ => ?_, fun ν Q entry_condition hz => ?_⟩
  · obtain ⟨ξ, x1, deformed_anticommutator, cubic_parameter_bound⟩ := hI τ
    obtain ⟨w, tez_100, twm_100⟩ := exists_embedding_tensor_retraction decode_assignment exi_136 (fun l => (ha l).2.1) li sp (fun l => (hc l).sz.1) x1.1
    have d := ((ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (I' i) : (Fin c.N → ℂ) →L[ℂ] ℂ)).hasFDerivAt.comp 0
      (c2.differentiableAt (ball_mem_nhds _ (inv_pos.2 eventually_zero_of_wronskian_eq_zero))).hasFDerivAt).fderiv
    refine ⟨w, (congrArg (· w) d).trans ((congrArg (· ∘ I') ((curve_point_vanishing_of_fiber_hypotheses w).trans (congrArg Λ tez_100))).trans deformed_anticommutator), twm_100.trans
      ((mul_le_mul_of_nonneg_left ((lb ξ x1).trans (mul_le_mul_of_nonneg_left (cubic_parameter_bound.trans (mul_le_mul_of_nonneg_right en
        (norm_nonneg τ))) complex_block_matrix)) (by positivity)).trans ?_)⟩
    rw [← mul_assoc J, ← mul_assoc _ (J * _)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk, t1, t2, matrix_submodule_bound_combined]) (norm_nonneg τ)
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := c1 _ hz
  obtain ⟨α, N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := h_loc_4849 _ _ fun l => addition_law_at_rescaled_level (hc l) hT h (ha l).1 (ν l) entry_condition
    ((norm_le_pi_norm (fun l => (ν l : ℂ) / Q) l).trans_lt map_zeta_ratio_inv_action)
  have common_divisor_coordinates : (g' * (exists_positive_trace_ratio α * g)).map ofReal = g'.map ofReal * (P (fun l => (ν l : ℂ) / Q) * g.map ofReal) := by
    rw [real_matrix_cast_mul, real_matrix_cast_mul, ← polynomial_bound_by_sixth_power, show (exists_positive_trace_ratio α).map ofReal = com_124 α from Matrix.ext fun i j => ofReal_ratCast _]
  have p := congrArg (g *ᵥ ·) (h_arg_10000 _ (finite_family_condition_mul ra' (finite_family_condition_mul power_growth_estimate_of_le_pow.bounded_relation_complexity_of_section_coordinate bounded_relation_complexity_of_section_coordinate)) (by rwa [common_divisor_coordinates]))
  beta_reduce at p
  rw [common_divisor_coordinates, mulVec_mulVec, ← mul_assoc g, e, one_mul, ← mulVec_mulVec D.y₀, hg] at p
  have nz := (mem_subfield_of_algebraic_sequence _ unit_equation_ratio_height_le).1
  have has_maximal_galois_displacement : (1 : ℝ) ≤ Q ^ Y := one_le_pow₀ (Nat.one_le_cast.2 entry_condition)
  refine ⟨α, N, n1.trans ((pow_le_pow_right₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le has_maximal_galois_displacement (one_le_pow₀ decode_assignment))) exi_136).trans
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (by linarith only [hk, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level]) (by positivity)) 2) _)), power_growth_estimate_of_le_pow, eight_mul_sq_le_add_three_cube y (by rw [sub_self]; exact zero_mem _), ?_⟩
  rw [hU, ← p]
  exact ⟨_, inv_ne_zero nz, funext (Fin.cases (inv_mul_cancel₀ nz).symm fun i => div_eq_inv_mul _ _)⟩
end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open MvPolynomial Metric
set_option maxSynthPendingDepth 3
theorem polynomial_norm_bound_1 {m c : ℕ} (transfer_invariant_valuation_predicate : PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares (fun h : scaled_integrality_and_embedding_bounds => h m) c) : PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares (fun h : scaled_integrality_and_embedding_bounds => bounded_differentiable_ball_estimate h m) c := by
  refine fun e j Q W Ψ Φ singleton_height_bound_iff d b r h hQ z => eq_zero_of_eventually_val_zero h fun τ => ?_
  have eventually_zero_of_wronskian_eq_zero : 0 < W := one_pos.trans_le singleton_height_bound_iff
  have entry_condition : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQ
  have has_maximal_galois_displacement : (Q : ℂ) ≠ 0 := by exact_mod_cast entry_condition.ne'
  choose ρ r1 r2 using r
  have ev : ∀ w : Fin m → ℂ, eval ((Q : ℂ) • w) (vanishing_of_homogeneous_saturation (Fin.cons 1 (Ψ 0)) (fun l => (Q : ℂ)⁻¹ • Fin.cons 0 (fderiv ℂ Ψ 0 (Pi.single l 1))) Φ) =
      eval (Fin.cons 1 (Ψ 0 + fderiv ℂ Ψ 0 w)) Φ := fun w => by
    rw [eval_affine_substitution_1]
    refine congrArg (eval · Φ) (_root_.funext (Fin.cases (by simp [Finset.sum_apply]) fun i => ?_))
    have e1 : ∀ l, ((Q : ℂ) • w) l * (Q : ℂ)⁻¹ = w l := fun l => by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ has_maximal_galois_displacement, one_mul]
    have e2 : fderiv ℂ Ψ 0 w = ∑ l, w l • fderiv ℂ Ψ 0 (Pi.single l 1) := by
      rw [(congrArg (fderiv ℂ Ψ 0) (pi_eq_sum_univ' w)).trans (map_sum _ _ _)]
      exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
    simp only [smul_smul, e1]
    simp only [e2, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_succ]
  have nz : ∀ ν : Fin m → Fin (j + 1), ‖fun l => ((ν l : ℕ) : ℂ) / Q‖ ≤ j / Q := fun ν =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.lt_succ_iff.1 (ν l).2)) entry_condition.le
  have decode_assignment : 1 ≤ Real.exp ((j + 2) ^ c) := Real.one_le_exp (by positivity)
  have eventually_eq_of_equal_invariants : (0 : ℝ) ≤ j := j.cast_nonneg
  have mem : ∀ ν : Fin m → Fin (j + 1), (fun l => ((ν l : ℕ) : ℂ) / Q) ∈ ball (0 : Fin m → ℂ) W⁻¹ := fun ν =>
    mem_ball_zero_iff.2 ((nz ν).trans_lt (by
      rw [div_lt_iff₀ entry_condition, inv_mul_eq_div, lt_div_iff₀ eventually_zero_of_wronskian_eq_zero]
      refine lt_of_lt_of_le ?_ ((le_mul_of_one_le_right (by positivity) decode_assignment).trans hQ)
      have a1 : W ≤ 12 * W ^ 3 := by linarith [le_self_pow₀ singleton_height_bound_iff three_ne_zero]
      have a2 : (j : ℝ) < (j + 1) ^ 2 := by linarith [sq_nonneg (j : ℝ)]
      rw [mul_comm]
      exact mul_lt_mul' a1 a2 eventually_eq_of_equal_invariants (by positivity)))
  have P0 := transfer_invariant_valuation_predicate j (fun ν => (Q : ℂ) • ((fun l => ((ν l : ℕ) : ℂ) / Q) +
    ρ (Ψ (fun l => ((ν l : ℕ) : ℂ) / Q) - Ψ 0 - fderiv ℂ Ψ 0 fun l => ((ν l : ℕ) : ℂ) / Q))) _ (fun ν i => ?_)
      ((total_degree_transform_le_1 _ _ Φ).trans h.totalDegree_le) fun ν => (ev _).trans (by
        rw [map_add, r1, add_sub_cancel, add_sub_cancel]; exact z _ (mem ν))
  · have := ev (ρ (τ - Ψ 0))
    rw [P0, map_zero, r1, add_sub_cancel] at this
    exact this.symm
  have s := norm_sub_linearization_le (inv_pos.2 eventually_zero_of_wronskian_eq_zero) d b (mem ν)
  rw [sub_zero, div_inv_eq_mul] at s
  have s2 := ((norm_le_pi_norm _ i).trans (r2 _)).trans (mul_le_mul_of_nonneg_left (s.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (nz ν) eventually_zero_of_wronskian_eq_zero.le) 2) (by norm_num))) eventually_zero_of_wronskian_eq_zero.le)
  rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, mul_div_cancel₀ _ has_maximal_galois_displacement, add_sub_cancel_left, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left s2 entry_condition.le).trans ?_
  rw [show Q * (W * (4 * 3 * (j / Q * W) ^ 2)) = 12 * W ^ 3 * j ^ 2 / Q by field_simp <;> ring, Real.exp_neg, div_le_iff₀ entry_condition,
    inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ eventually_eq_of_equal_invariants (by linarith) 2) (by positivity))
    (Real.exp_pos _).le) hQ
end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix MvPolynomial Metric
local notation "log_growth_profile" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
variable {D : IsHypersurfacePresentation}
theorem exists_bounded_filtration_index_1 {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (transfer_invariant_valuation_predicate : ∀ e, PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares (fun h : scaled_integrality_and_embedding_bounds => h e) (2 * e + 3)) (k₀ : ℕ) (_ : k₀ ≤ valuation_filtration_piece) (_ : D.n ≤ valuation_filtration_piece) :
    ∃ c ≤ PolynomialMethods.A 30 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares (fun h : scaled_integrality_and_embedding_bounds => exists_indices_of_prime_presentation (D := D) h k₀) c := by
  have h0 := fun m => polynomial_norm_bound_1 (transfer_invariant_valuation_predicate m)
  obtain ⟨c, shifted_commutator_sandwich_eq_zero, hc⟩ := PolynomialMethods.NumberFieldPolynomials_5.exists_power_dominating_polynomial (k₀ + D.n * (2 * (log_growth_profile * (12 + 3 * log_growth_profile + 2 * log_growth_profile + log_growth_profile ^ (2 * D.n + 3) + 1) + log_growth_profile)))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hc
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at shifted_commutator_sandwich_eq_zero
  refine ⟨c, shifted_commutator_sandwich_eq_zero.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun κ θ V y e X W Y log_product_ratio_le_matrix_bound h_loc_3287 singleton_height_bound_iff h_arg_11824 ⟨m, I, Ψ, exi_136, d, b, r, p⟩ => ⟨I, fun j Φ hΦ z => ?_⟩⟩
  have eventually_eq_of_equal_invariants : (0 : ℝ) ≤ j := j.cast_nonneg
  have eval_int_mv_polynomial : (j : ℝ) + 2 ≤ X + j := by linarith
  replace h_loc_3287 : Y ≤ X + j := by linarith
  replace h_arg_11824 : W ≤ Real.exp (X + j) := h_arg_11824.trans (Real.exp_le_exp.2 (by linarith))
  replace hc := hc (X + j) (by linarith)
  generalize X + j = Z at eval_int_mv_polynomial h_loc_3287 h_arg_11824 hc z
  have ScaledDerivationConditions : 0 ≤ Z := by linarith
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have l1 : 12 * W ^ 3 * (j + 1) ^ 2 * Real.exp ((j + 2) ^ (2 * m + 3)) ≤ Real.exp (12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    refine mul_le_mul (mul_le_mul (mul_le_mul (ex 12) ((pow_le_pow_left₀ (by linarith) h_arg_11824 3).trans_eq (Real.exp_nat_mul Z 3).symm)
      (by positivity) (by positivity)) ((pow_le_pow_left₀ (by positivity) (le_trans (by linarith) (ex Z)) 2).trans_eq
        (Real.exp_nat_mul Z 2).symm) (by positivity) (by positivity)) (Real.exp_le_exp.2 ((pow_le_pow_left₀ (by positivity) eval_int_mv_polynomial _).trans
          (pow_le_pow_right₀ (by linarith) (by omega)))) (by positivity) (by positivity)
  have u0 : 0 ≤ 12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3) := by positivity
  generalize 12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3) = u at l1 u0 hc
  have exists_square_decomposition_of_quartic : (⌈Real.exp u⌉₊ : ℝ) ≤ Real.exp (u + 1) := by
    have a1 := Nat.ceil_lt_add_one (Real.exp_pos u).le
    have a2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos u).le
    rw [Real.exp_add]
    linarith [Real.one_le_exp u0]
  refine h0 m e j ⌈Real.exp u⌉₊ W Ψ Φ singleton_height_bound_iff d b r hΦ (l1.trans (Nat.le_ceil _)) fun ν hν => ?_
  obtain ⟨α, N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, s, -, eight_mul_sq_le_add_three_cube⟩ := p ν _ (Nat.ceil_pos.2 (Real.exp_pos u)) hν
  rw [eight_mul_sq_le_add_three_cube, ev_algebra_map_mul hΦ, z α N power_growth_estimate_of_le_pow (le_trans ?_ (Real.exp_le_exp.2 hc)) polynomial_bound_by_sixth_power, mul_zero]
  have exi_119 : (⌈Real.exp u⌉₊ : ℝ) ^ Y * W ≤ Real.exp (Z * (u + 1) + Z) := by
    rw [Real.exp_add]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) exists_square_decomposition_of_quartic Y).trans ((Real.exp_nat_mul _ Y).symm.trans_le (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right h_loc_3287 (by positivity))))) h_arg_11824 (by linarith) (by positivity)
  rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (ex _) (n1.trans (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) exi_119 2).trans_eq
    (Real.exp_nat_mul _ 2).symm) _)) (by positivity) (by positivity)
end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix MvPolynomial finite_scale_index.L finite_scale_index.fib_100
set_option maxSynthPendingDepth 3
variable {D : IsHypersurfacePresentation}
theorem hypersurface_norm_bound_of_product {c₁ c₂ : ℕ} (h1 : PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares (fun h : finite_matrix_compatibility => h D) c₁) (h2 : PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares (fun h : hypersurface_size_condition_1 => h D) c₂) :
    PolynomialMethods.NumberFieldPolynomials_5.norm_bound_high_imaginary (fun h : hypersurface_size_condition_1 => exists_bounded_integral_vectors (D := D) h) c₁ c₂ := by
  refine fun V y B o sp => is_transcendence_basis_sum_elim (fun t => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ V ∧ (∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧
    ∃ G q μ, BoundedPolynomialMatrixData D t (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) fun x hx => by_contra fun n => ?_
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have e : ∀ w, eval w (vanishing_of_homogeneous_saturation (0 : Unit → ℚ) (fun i _ => f fun j => if i = j then 1 else 0) (X ())) = f w := fun w => by
    rw [eval_affine_substitution_1, eval_X, zero_add, Finset.sum_apply]
    exact (f.pi_apply_eq_sum_univ w).symm
  obtain ⟨t, p, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := h1 V y B 1 _ o sp ((total_degree_transform_le_1 _ _ _).trans (totalDegree_X _).le) ⟨x, hx, (e x).trans_ne f1⟩
  have s : ∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ) := fun i => (transpose_mul_form_eq_form_mul i).trans_eq (by push_cast; ring)
  exact projection_eq_of_bracket_eq_zero ((e _).trans (f2.le (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨t, ⟨p2.1, s, (h2 p p1.1 t _ (p2.2 _ p2.1 (ad_mul_vec_self_1 _))).1 s⟩, rfl⟩))))
end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix Filter finite_scale_index.L finite_scale_index.H
open Module (finrank)
local notation "log_growth_profile" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
def polynomial_witness_bound {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (k k₁ b : ℕ) : Prop := ∀ y V (B : ℕ) (X : ℝ), ‖y‖ ≤ b * (1 + X) → D.lie_subspace_compatible V y → D.subalgebra_compatibility V B → 2 ≤ X → B ≤ X →
  Real.exp (-X) ≤ theta_family_height D (C.θ 3) (C.𝒯 3) y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ GeometricallyPrimeLinearPresentation (C.θ 3) V y (D.dyadic_quadratic_valuation_bound V y) (Real.exp (X ^ k₁) ^ k) Y
theorem theta_hypersurface_degree_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) (transfer_invariant_valuation_predicate : ∀ e, PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares (fun h : scaled_integrality_and_embedding_bounds => h e) (2 * e + 3)) {S : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation} {k k₁ map_polynomial_family_comp : ℕ} (_ : k ≤ valuation_filtration_piece)
    (_ : k₁ ≤ valuation_filtration_piece) (shifted_commutator_sandwich_eq_zero : 1 ≤ k₁) (exi_145 : D.n ≤ valuation_filtration_piece) (mul_ad_eq_zero_of_weights : (scaled_mul_mem_filtration D.L ℤ).det.natAbs ^ 2 ≤ valuation_filtration_piece) (_ : (S.C D).r 3 ≤ valuation_filtration_piece) (scaled_det_eq_of_mem_span : PolynomialMethods.multivariate_polynomial_condition_29.differential_estimate_condition map_polynomial_family_comp (S.C D))
    (h1 : polynomial_witness_bound (S.C D) k k₁ map_polynomial_family_comp) : ∃ c ≤ PolynomialMethods.A 40 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares (fun h : absolute_value_height_condition S => h D) c := by
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨c₁, _, h2⟩ := exists_bounded_filtration_index_1 (D := D) definable_vector_combination transfer_invariant_valuation_predicate _ mul_ad_eq_zero_of_weights exi_145
  obtain ⟨e, e1, he⟩ := PolynomialMethods.NumberFieldPolynomials_5.exists_power_dominating_polynomial (((k + 1) * ((S.C D).r 3 * (log_growth_profile * log_growth_profile) + log_growth_profile) ^ k₁ + log_growth_profile) ^ c₁)
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at e1
  refine ⟨e, e1.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun y F η V B hi ho o d => ?_⟩
  obtain ⟨γ, hγ, r⟩ := scaled_det_eq_of_mem_span y hi.1 _ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ho.1)) (depth weighted_projectors_mul_inverse hi ho)
  have g := holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level hγ
  obtain ⟨o', ws', md'⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials canonical_heights group_module_condition_2 g o
  have eta_pos := ho.1
  have d0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have constantZero_1 : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨X₀, hX⟩ : ∃ X₀ : ℝ, X₀ = finrank ℚ F + η + B + 2 := ⟨_, rfl⟩
  have log_product_ratio_le_matrix_bound : 2 ≤ X₀ := by linarith
  have tendsto_inv_pow_at_top_zero : 0 ≤ ((S.C D).r 3 : ℝ) * (X₀ * X₀) := by positivity
  have r1 : ((S.C D).r 3 : ℝ) * (finrank ℚ F * η) ≤ (S.C D).r 3 * (X₀ * X₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) eta_pos (by linarith)) (Nat.cast_nonneg _)
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, mul_le_small_rpow⟩ := h1 _ _ B ((S.C D).r 3 * (X₀ * X₀) + X₀) (r.trans (mul_le_mul_of_nonneg_left (by linarith) map_polynomial_family_comp.cast_nonneg)) o' (local_approximation_bound.matrix_condition_map g d) (by linarith) (by linarith) (by
    rw [Z.PolynomialDifferentials_2.theta_height_invariant b hi.1 hγ]
    exact (Real.exp_le_exp.2 (by linarith)).trans (depth weighted_projectors_mul_inverse hi ho))
  rw [md'] at mul_le_small_rpow
  have polynomial_identity_property_1 : 2 ≤ ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have mono : ∀ j : ℕ, ((k + 1) * ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ + j) ^ c₁ ≤ (finrank ℚ F + η + B + j + 2) ^ e := fun j => by
    have eventually_eq_of_equal_invariants : (0 : ℝ) ≤ j := j.cast_nonneg
    refine le_trans ?_ (he _ (by linarith))
    have a1 : X₀ ≤ finrank ℚ F + η + B + j + 2 := by linarith
    have a2 : (j : ℝ) ≤ finrank ℚ F + η + B + j + 2 := by linarith
    generalize (finrank ℚ F + η + B + j + 2 : ℝ) = X₁ at a1 a2
    have a3 : 0 ≤ X₁ := by linarith
    gcongr
  generalize ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ = Z at mixed_anticommutator_eq_scaled_delta mul_le_small_rpow polynomial_identity_property_1 mono
  have h_loc_1966 : 0 ≤ k * Z := by positivity
  obtain ⟨I, hI⟩ := h2 _ _ _ _ _ ((k + 1) * Z) _ Y (by linarith) (by linarith) (one_le_pow₀ (Real.one_le_exp (by linarith)))
    ((Real.exp_nat_mul Z k).symm.trans_le (Real.exp_le_exp.2 (by linarith))) mul_le_small_rpow
  refine ⟨I, fun j Φ hΦ z => hI j Φ hΦ fun α N bounded_relation_complexity_of_section_coordinate n m => ?_⟩
  obtain ⟨x, x1, deformed_anticommutator⟩ := ws'.ge ⟨bounded_relation_complexity_of_section_coordinate.hom.2 _ o'.1, m⟩
  replace deformed_anticommutator : arithmeticAction_1 γ x = exists_positive_trace_ratio α *ᵥ arithmeticAction_1 γ y := deformed_anticommutator
  have norm_leading_coeff_mul_le := (RationalAutomorphismLevel.inv_height_bound_iff_mul_mem (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level (inv_mem hγ))).mul (bounded_relation_complexity_of_section_coordinate.mul (RationalAutomorphismLevel.inv_height_bound_iff_mul_mem g))
  rw [one_mul, mul_one] at norm_leading_coeff_mul_le
  have ex : W.aeval_eq_zero_iff_of_prime_relation (inv_height_bound_iff_mul_mem γ⁻¹ * (α * inv_height_bound_iff_mul_mem γ)) y = x := by
    show exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ⁻¹ * (α * inv_height_bound_iff_mul_mem γ)) *ᵥ y = x
    rw [matrix_transform_mul_1, matrix_transform_mul_1, ← mulVec_mulVec, ← mulVec_mulVec, local_approximation_bound.action_matrix_mul_vec, local_approximation_bound.action_matrix_mul_vec, ← deformed_anticommutator, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action]
  have map_zeta_ratio_inv_action := z _ _ norm_leading_coeff_mul_le.hom norm_leading_coeff_mul_le.exi_145 (((Real.log_le_iff_le_exp (Nat.cast_pos.2 norm_leading_coeff_mul_le.exi_145.1)).2 n).trans (mono j)) (by rwa [ex])
  obtain ⟨s, -, eval_sum_smul_basis⟩ := (b.sep x x1.1 _ (local_approximation_bound.aeval_mem_valuation_subring_2 g x1.1)).2 ⟨γ, hγ, rfl⟩
  rw [ex] at map_zeta_ratio_inv_action
  rw [← deformed_anticommutator, eval_sum_smul_basis]
  exact (ev_algebra_map_mul hΦ s ((S.C D).θ 3 x ∘ I)).trans (by rw [map_zeta_ratio_inv_action, mul_zero])
end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
