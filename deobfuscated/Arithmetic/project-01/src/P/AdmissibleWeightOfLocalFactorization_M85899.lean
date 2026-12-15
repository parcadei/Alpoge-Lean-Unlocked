import P.SmallRangeSequence_M91970
import P.NonproportionalOfDistinctUnitResidues_M10852
set_option autoImplicit false

open Metric Filter Topology w_arith.Hyperbolic_1

namespace ProjectiveVarieties_1

theorem ContinuousMeasure_13.admissible_weight_of_local_factorization (z : SmoothHypersurfaceEstimates) {n : ℕ} (m : ℕ) {Z : SeparatingFormFamily n} {W : Space_1 n × ℂ → ℝ} (h : SmallRangeSequence Z W) {ε : ℝ} (hε : 0 < ε) :
    Z.differential_weight_condition fun q => m * Real.log (max (W q) ε) := fun U t s => by
  have c := ContinuousMeasure_13.exists_bounded_analytic_order (h.2.2.1 U t s) m hε
  have wt : analytic_weight_condition_2 U fun ξ => m * Real.log (max (W (ξ, t ξ)) ε) := ⟨c.upperSemicontinuousOn, fun y hy =>
    ⟨_, (c.continuousAt (s.1.mem_nhds hy)).eventually (le_mem_nhds (sub_one_lt _))⟩⟩
  have p := h.2.2.2 ε hε U t s
  refine ⟨wt, (z.structural_condition_22 n U _ s.1 wt).2 ⟨wt, fun y v wed_100 => ?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (((z.structural_condition_22 n U _ s.1 p.1).1 p.2).2 y v wed_100) m.cast_nonneg).trans_eq
    (Real.circleAverage_fun_smul (a := (m : ℝ))).symm

theorem log_estimate_of_smooth_hypersurface : SmoothHypersurfaceEstimates → continuous_polynomial_condition → mv_polynomial_continuity_condition_1 → small_range_integral_bound := fun z T M n m Z W h => by
  obtain ⟨q, hq, pos⟩ := h.2.1
  obtain ⟨a₀, ha₀⟩ := (z.local_trivialization_of_constant_fibers n 0 0 Z Fin.elim0).2.2.exists
  obtain ⟨-, -, t, sh, e, -⟩ := ha₀ q hq
  have hy : q.1 ∈ ball q.1 (Z.field_tower_derivation_property_of_uniformity a₀ q.1) := mem_ball_self (ContinuousMeasure_13.normalized_eval_pow_pos a₀ hq.2)
  have pos' : 0 < W (q.1, t q.1) := by
    rw [e]
    exact pos
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (ContinuousMeasure_13.low (ρ := fun ξ => W (ξ, t ξ)) sh.1 (h.2.2.1 _ t sh) hy pos')
  obtain ⟨a, ha⟩ := T n Z
  obtain ⟨C, hC⟩ := ha _ t q.1 r sh fun ξ k => (hr k).1
  obtain ⟨g, symmetric_shear_conjugation, g1, g2⟩ := ContinuousMeasure_13.exists_smooth_cutoff_ball q.1 tendsto_inv_pow_at_top_zero
  have add_le_mul_add_div : 0 < r / 3 := by linarith
  refine ⟨a, ContinuousMeasure_13.exists_quartic_duplication_matrix (HomogeneousMonomialCircuit := Z.evaluation_chart_condition) (DifferentiablePointGerm := Z.complex_kernel_condition) (P := Z.homogeneous_system_of_integral_extension) (γ := Z.field_tower_derivation_property_of_uniformity a)
    (L := fun ξ => Real.log (1 + exists_bounded_radical_certificate (ξ - q.1))) (L₀ := fun ξ => Real.log (1 + exists_bounded_radical_certificate ξ))
    (D := fun ξ => exists_bounded_radical_certificate fun j => directional_derivative g ξ (drop_nonpos_of_zero_direction j)) (g := g) (t := t) (w := fun ε q => m * Real.log (max (W q) ε))
    (c := m * Real.log (W (q.1, t q.1) / 2)) (b := Real.log (1 + (r / 3) ^ 2)) (r := r) (C := C)
    (fun U t s => ⟨s.1, fun ξ k => ⟨s.2.2 ξ k, ContinuousMeasure_13.normalized_eval_pow_pos a (s.2.2 ξ k).2⟩, fun ε hε => ContinuousMeasure_13.exists_bounded_analytic_order (h.2.2.1 U t s) m hε,
      fun f hf => (hf U t s).continuousOn⟩)
    (ContinuousMeasure_13.continuous_weighted_polynomial_norm Z.scaled_ball_mean_le_integral a) (ContinuousMeasure_13.continuous_log_one_add_dist_sq_sum q.1) ContinuousMeasure_13.continuous_log_one_add_norm_sq_sum (ContinuousMeasure_13.antiholomorphic_derivative_norm_sum symmetric_shear_conjugation.1 drop_nonpos_of_zero_direction) sh hy
    (fun ε hε ε' k q => mul_le_mul_of_nonneg_left
      (Real.log_le_log (lt_max_of_lt_right hε) (max_le_max le_rfl k)) m.cast_nonneg)
    (fun ε ξ k => mul_le_mul_of_nonneg_left (Real.log_le_log (half_pos pos')
      (le_max_of_le_left (hr (ball_subset_closedBall k)).2)) m.cast_nonneg)
    (fun ξ => ⟨g1 ξ, fun k => image_eq_zero_of_notMem_tsupport fun u => k (symmetric_shear_conjugation.2.2 u)⟩)
    (Eventually.mono (ball_mem_nhds q.1 add_le_mul_add_div) fun ξ k => (g2 ξ k).1) (Real.log_pos (lt_add_of_pos_right 1 (pow_pos add_le_mul_add_div 2)))
    (fun ξ => ?_) ?_ (ContinuousMeasure_13.shift q.1) (fun ε hε l hl => hC _ l g (ContinuousMeasure_13.admissible_weight_of_local_factorization z m h hε) hl symmetric_shear_conjugation) (M n Z)⟩
  · by_cases k : ξ ∈ ball q.1 (r / 3)
    · exact Or.inl (by simp [exists_bounded_radical_certificate, directional_derivative, (g2 ξ k).2])
    · exact Or.inr (ContinuousMeasure_13.nonproportional_of_distinct_unit_residues add_le_mul_add_div k)
  · simp [exists_bounded_radical_certificate]

end ProjectiveVarieties_1
