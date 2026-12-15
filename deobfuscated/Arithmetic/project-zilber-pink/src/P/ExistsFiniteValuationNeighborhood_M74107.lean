import P.EstimateOfSingleDepthWeight_M24278
import P.OrthogonalMatrixSplitting_M54230
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.MatrixTopology
open Matrix Filter Topology finite_scale_index.L NormedSpace
theorem analytic_condition_of_polynomial_estimate_1 (e : orthogonal_splitting_polynomial_estimate) : adjoint_dilate_cover := exists_ball_differentiable_scaled_chart fun D y m =>
  closure_mono (Set.image_mono fun _ m => (Exists.choose_spec m).2.1) (((e D).1 y m).2.2 _)
theorem exists_finite_valuation_neighborhood {n : ℕ} {Q T : transform_compatible n ℝ} (h : Q.PosDef) (s : Tᵀ * Q = Q * T) (v : complex_coordinate_condition n ℝ) :
    (T *ᵥ v) ⬝ᵥ Q *ᵥ T *ᵥ v ≤ (T * T).trace * v ⬝ᵥ Q *ᵥ v := by
  obtain ⟨P, P', d, e, rfl, rfl⟩ := exists_quadratic_lie_separator h s
  have e' := mul_eq_one_comm.1 e
  have k : ∀ w, w ⬝ᵥ (P'ᵀ * P') *ᵥ w = (P' *ᵥ w) ⬝ᵥ P' *ᵥ w := fun w => by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [k, k, mulVec_mulVec, ← mul_assoc, ← mul_assoc, e', one_mul, ← mulVec_mulVec, ← mul_assoc, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, e', one_mul, mul_assoc _ P', e', mul_one, diagonal_mul_diagonal, trace_diagonal,
    dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => d i * d i) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)) (mul_self_nonneg _)
theorem analytic_matrix_of_smooth_continuity (cn : analytic_on_complex_ball.smooth_continuity_condition_2) : analytic_polynomial_hypothesis_8 := fun D c h ρ => by
  have h0 := mem_homogeneous_system_1 h
  refine ⟨fun x m => ⟨m.1, mem_of_superset (inter_mem_nhdsWithin _ (((continuous_bilinear_form c).tendsto x).eventually_lt_const
    ((mem_of_block_diagonal_mem h).1 m).2)) fun _ i => (mem_of_block_diagonal_mem h).2 i⟩, fun l => ⟨(mem_of_block_diagonal_mem h).2 ⟨h, (bilinear_form_self_eq_dimension h0).trans_lt l⟩, contractible_block_domain h l⟩,
    fun g r => ?_,
    fun ρ' l => ⟨_, is_compact_sublevel h ρ, fun _ m => ⟨m.1, ((mem_of_block_diagonal_mem h).1 m).2.le⟩, fun _ m => (mem_of_block_diagonal_mem h).2 ⟨m.1, m.2.trans_lt l⟩⟩,
    fun y hy => by rw [mem_of_block_diagonal_mem h, mem_of_block_diagonal_mem hy, generated_degree_symmetric, and_iff_right h, and_iff_right hy], ?_⟩
  · have u := mul_nonsing_inv _ r.1.1
    have k : ∀ w, generated_degree_bound_one D.L (g *ᵥ c) (g *ᵥ w) = generated_degree_bound_one D.L c w := fun w => by
      rw [generated_degree_bound_one, SurjectiveParabolicLieEndomorphism.affine_map_intertwines r.1.2 u, SurjectiveParabolicLieEndomorphism.affine_map_intertwines r.1.2 u, mul_assoc, ← mul_assoc g⁻¹, ← mul_assoc g⁻¹, mul_eq_one_comm.1 u,
        one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 u, one_mul, generated_degree_bound_one]
    refine Set.ext fun y => ⟨?_, fun m => ?_⟩
    · rintro ⟨w, m, rfl⟩
      exact (mem_of_block_diagonal_mem (r.2 c h)).2 ⟨r.2 w m.1, k w ▸ ((mem_of_block_diagonal_mem h).1 m).2⟩
    · have e : g *ᵥ g⁻¹ *ᵥ y = y := by rw [mulVec_mulVec, u, one_mulVec]
      exact ⟨_, (mem_of_block_diagonal_mem h).2 ⟨((cn D).2.1 g r).1.2 y m.1, by rw [← k, e]; exact ((mem_of_block_diagonal_mem (r.2 c h)).1 m).2⟩, e⟩
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : complex_coordinate_condition D.n ℝ) 1).image
    (continuous_const.mul ((N.ContinuousMatrix.matrix_relation_combine D).pow 2)).matrix_trace (f := fun y => (affine_map_intertwines D.L c * ad D.L ℝ y ^ 2).trace)).bddAbove
  obtain ⟨a, a0, ha⟩ := N.ContinuousMatrix.exists_exponential_summability D {c} (Set.singleton_subset_iff.2 h) isCompact_singleton
  obtain ⟨C, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ : ∃ C, |(affine_map_intertwines D.L c).trace| + 2 * B < C ∧ c ⬝ᵥ finite_type_of_open_fiber_point D.L c *ᵥ c / a ≤ C ∧ 1 ≤ C :=
    ((eventually_gt_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))).exists
  refine ⟨C, fun y hy => ⟨(mem_of_block_diagonal_mem h).2 ⟨hy, ?_⟩, fun t m => ?_⟩⟩
  · have s1 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    have s0 := zero_lt_one.trans_le s1
    have := hB ⟨(1 + ‖y‖)⁻¹ • y, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg s0.le, inv_mul_le_iff₀ s0]
      linarith), rfl⟩
    beta_reduce at this
    rw [ad_smul_of_comm_ring, smul_pow, mul_smul_comm, trace_smul, smul_eq_mul, inv_pow, inv_mul_le_iff₀ (pow_pos s0 2)] at this
    rw [generated_degree_bound_one, show affine_map_intertwines D.L y = 1 + (2 : ℝ) • ad D.L ℝ y ^ 2 from rfl, mul_add, mul_one, mul_smul_comm, trace_add, trace_smul,
      smul_eq_mul]
    linarith [mul_lt_mul_of_pos_right c1 (pow_pos s0 2), le_abs_self (affine_map_intertwines D.L c).trace,
      le_mul_of_one_le_right (abs_nonneg (affine_map_intertwines D.L c).trace) (one_le_pow₀ (n := 2) s1)]
  obtain ⟨Y, p, rfl⟩ := cont_diff_and_polynomial_of_linear_generators h hy
  have l1 := ((mem_of_block_diagonal_mem h).1 m).2
  have exists_square_decomposition_of_quartic := ((le_add_of_nonneg_right ((fiber_matrix_pos_def h0).posSemidef.dotProduct_mulVec_nonneg Y)).trans (low h0 p)).trans l1.le
  have exi_119 : a * ‖finrank_le_sum_local_contributions D.L c Y‖ ^ 2 ≤ generated_degree_bound_one D.L c (finrank_le_sum_local_contributions D.L c Y) * c ⬝ᵥ finite_type_of_open_fiber_point D.L c *ᵥ c := by
    obtain ⟨d⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h0) (p.sym h0)
    refine (ha c rfl _).trans ((exists_finite_valuation_neighborhood (fiber_matrix_pos_def h0) (by rw [(exp_ad_and_neg_eq d).1, d.sym]) c).trans_eq (congrArg (· * _) ?_))
    rw [generated_degree_symmetric, generated_degree_bound_one, finrank_le_sum_local_contributions, (p.ex h0).1.affine_map_intertwines (exp_neg_mul_exp _), mul_assoc (exp _), ← (p.ex h0).2.1, ← mul_assoc, mul_assoc,
      intertwiner_mul_self h0.1, mul_one]
  have t0 := (Nat.cast_nonneg _).trans exists_square_decomposition_of_quartic
  have C0 := zero_le_one.trans curve_point_vanishing_of_fiber_hypotheses
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg C0 t0)).2 fun i => (norm_le_pi_norm _ i).trans
    (abs_le_of_sq_le_sq' (le_trans (le_of_mul_le_mul_left (exi_119.trans ?_) a0) (le_self_pow₀
      (one_le_mul_of_one_le_of_one_le curve_point_vanishing_of_fiber_hypotheses ((Nat.one_le_cast.2 i.pos).trans exists_square_decomposition_of_quartic)) two_ne_zero)) (mul_nonneg C0 t0)).2
  exact (mul_le_mul l1.le ((div_le_iff₀' a0).1 c2) ((fiber_matrix_pos_def h0).posSemidef.dotProduct_mulVec_nonneg c) t0).trans_eq (by ring)
end finite_scale_index.analytic_matrix_data.MatrixTopology
