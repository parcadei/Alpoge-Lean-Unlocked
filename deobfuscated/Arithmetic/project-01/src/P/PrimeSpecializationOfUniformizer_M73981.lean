import P.DifferentialHeightData_M94968

open Filter Topology
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem vanishing_of_many_curve_points_2.prime_specialization_of_uniformizer (adjoint_commutator_estimate : ∀ {r : ℕ} (T R N : Matrix (Fin r) (Fin r) ℂ) (s : ℂ) {b : ℝ}, ‖exi_110 N‖ = 1 → ‖exi_110 R‖ ≤ b * ‖s‖ ^ 2 →
      ‖exi_110 (Tᴴ * N - N * Tᴴ)‖ ^ 2 * ‖s‖ ^ 2 - 4 * b * ‖exi_110 (Tᴴ * N - N * Tᴴ)‖ * ‖s‖ ^ 3 ≤ ‖exi_110 ((s • T + R)ᴴ * N - N * (s • T + R)ᴴ)‖ ^ 2)
    (eigenvalue_valuation_eq_of_integral_left_mul : bounded_reduction_derivative_condition) (gp : exists_spanning_family_with_det_norm_sq) (eta_100 : bounded_reduction_analytic_differentiability) (derivative_transformed_section : local_reduction_derivative_condition) (gc : analytic_differentiation_principle_1) : analytic_vector_family_local_growth := by
  intro B _ _ _ n r O θ 𝓗 hg p Φ ξ t₀ analytic_at_of_det_ne_zero m h_mem_1044 symmetric_shear_conjugation
  obtain ⟨y, on, sp, e0⟩ := (gp _ p _).2.2.2.2.2 symmetric_shear_conjugation
  have k : ∀ a, ∃ v, exi_110 (θ (Φ t₀) v) = y a := fun a => by
    have : Submodule.span ℂ (Set.range y) ≤ LinearMap.range (exi_110 ∘ₗ θ (Φ t₀)) := sp.trans_le (Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact ⟨_, rfl⟩))
    exact this (Submodule.subset_span ⟨a, rfl⟩)
  choose v wed_100 using k
  obtain rfl : y = fun a => exi_110 (θ (Φ t₀) (v a)) := funext fun a => (wed_100 a).symm
  suffices h : ∀ κ ≤ ∑ a, ‖exi_110 ((θ (Φ t₀) (deriv Φ t₀))ᴴ * θ (Φ t₀) (v a) - θ (Φ t₀) (v a) * (θ (Φ t₀) (deriv Φ t₀))ᴴ)‖ ^ 2,
      local_growth_condition (fun t => vector_family_size fun a => exi_110 (θ (Φ t) (ξ a t))) t₀ κ by
    refine ⟨h 0 (Finset.sum_nonneg fun _ _ => sq_nonneg _), fun q => h _ ?_⟩
    obtain ⟨N, a, b, c⟩ := hg.transfer_invariant_valuation_predicate _ m
    refine gc n r p N _ _ a b (c _) on ?_
    have := Submodule.apply_mem_span_image_of_mem_span exi_110 q
    rwa [← Set.range_comp, Function.comp_def, ← sp] at this
  intro κ hκ
  obtain ⟨C, A, Y, C0, A1, AnalyticPolynomials_1, du, ho, -⟩ := hg.frame _ m
  obtain ⟨C₀, padic_field_derivation, h₀⟩ := analytic_at_of_det_ne_zero.choose_spec.has_fpower_series_dslope_fslope.analyticAt.differentiableAt.isBigO_sub.exists_nonneg
  rw [dslope_same] at h₀
  generalize deriv Φ t₀ = η at hκ h₀
  obtain ⟨c, c0, hc⟩ : ∃ c ≥ (0 : ℝ), ∀ w, ‖exi_110 (θ (Φ t₀) w)‖ ≤ c * ‖w‖ := ⟨_, norm_nonneg _, (exi_110 ∘ₗ θ (Φ t₀)).toContinuousLinearMap.le_opNorm⟩
  obtain ⟨K, hK⟩ : ∃ K, K = C₀ + ‖η‖ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ a, 4 * (c * C₀) * ‖exi_110 ((θ (Φ t₀) η)ᴴ * θ (Φ t₀) (v a) - θ (Φ t₀) (v a) * (θ (Φ t₀) η)ᴴ)‖ := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have entry_condition : 0 ≤ Q := hQ ▸ Finset.sum_nonneg fun _ _ => by positivity
  have ev : ∀ M : ℝ, ∀ᶠ t in 𝓝 t₀, M * ‖t - t₀‖ < 1 := fun M =>
    (Continuous.tendsto' (f := fun t => M * ‖t - t₀‖) (by fun_prop) t₀ 0 (by simp)).eventually_lt_const one_pos
  refine derivative_transformed_section p (fun t => Matrix.of fun a b => ⟪exi_110 (θ (Φ t₀) (v a)), exi_110 ((Y (Φ t))ᴴ * θ (Φ t) (ξ b t) * A (Φ t))⟫_ℂ) _ t₀ κ
    (Q + p * (6 * (C * K ^ 3) + 2 * (c * K) ^ 4)) (fun a b => ?_) symmetric_shear_conjugation (by simpa only [A1, AnalyticPolynomials_1, conjTranspose_one, one_mul, mul_one] using e0) ?_
  · let e := Module.finBasis ℂ B
    have z : ∀ i j, AnalyticAt ℂ (fun t => ((Y (Φ t))ᴴ * θ (Φ t) (ξ b t) * A (Φ t)) i j) t₀ := fun i j => by
      have q : ∀ t, ((Y (Φ t))ᴴ * θ (Φ t) (ξ b t) * A (Φ t)) i j = ∑ l, e.coord l (ξ b t) * ((Y (Φ t))ᴴ * θ (Φ t) (e l) * A (Φ t)) i j := fun t => by
        conv_lhs => rw [← e.sum_repr (ξ b t)]
        simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Module.Basis.coord_apply]
      simp only [q]
      refine Finset.analyticAt_fun_sum _ fun l _ => (((e.coord l).toContinuousLinearMap.analyticAt _).comp (h_mem_1044 b)).mul ?_
      refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
      filter_upwards [analytic_at_of_det_ne_zero.continuousAt.eventually (ho (e l) i j), analytic_at_of_det_ne_zero.eventually_analyticAt] with t h h'
      exact h.comp t h'.differentiableAt
    simp only [Matrix.of_apply, ((eigenvalue_valuation_eq_of_integral_left_mul r).2 _ _).1, trace, diag_apply, Matrix.mul_apply (M := (θ (Φ t₀) (v a))ᴴ)]
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (z j i)
  filter_upwards [h₀.bound, analytic_at_of_det_ne_zero.continuousAt.eventually du, ev 1, ev (C * K ^ 3), ev (c * K)] with t a1 a2 le_one_sub_inv_mul iterate_ack_le_higher_ack a7
  refine ⟨_, fun a b => by rw [sub_self, norm_zero]; positivity, ?_⟩
  rw [← sub_smul_dslope] at a2
  obtain ⟨δ, hδ⟩ : ∃ δ, dslope Φ t₀ t = η + δ := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [hδ] at a1 a2
  rw [add_sub_cancel_left] at a1
  generalize t - t₀ = s at *
  have u0 := norm_nonneg s
  rw [one_mul] at le_one_sub_inv_mul
  have h_le_8508 : ‖s • (η + δ)‖ ≤ K * ‖s‖ := by
    rw [norm_smul, mul_comm, hK]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith [mul_le_of_le_one_right padic_field_derivation le_one_sub_inv_mul.le])) u0
  have unit_equation_ratio_height_le : C * ‖s • (η + δ)‖ ^ 3 ≤ C * K ^ 3 * ‖s‖ ^ 3 := by
    rw [mul_assoc, ← mul_pow]
    gcongr
  have conjugate_field_at : ‖exi_110 (θ (Φ t₀) (s • (η + δ)))‖ ≤ c * K * ‖s‖ := (hc _).trans ((mul_le_mul_of_nonneg_left h_le_8508 c0).trans_eq (mul_assoc _ _ _).symm)
  have integral_base_of_positive_level : ‖exi_110 (θ (Φ t₀) (s • (η + δ)))‖ ^ 4 ≤ (c * K) ^ 4 * ‖s‖ ^ 3 := (pow_le_pow_left₀ (norm_nonneg _) conjugate_field_at 4).trans (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one u0 le_one_sub_inv_mul.le (by norm_num)) (by positivity))
  have R : ‖exi_110 (θ (Φ t₀) (s • δ))‖ ≤ c * C₀ * ‖s‖ ^ 2 := (hc _).trans (by
    rw [norm_smul, mul_assoc, sq, ← mul_assoc C₀, mul_comm ‖s‖ ‖δ‖]
    gcongr)
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)) (eta_100 r p _ _ _ (fun a => θ (Φ t₀) (v a)) (fun b => θ (Φ t) (ξ b t)) _ a2
    (fun a => ⟨hg.comm _ m _ _, on.1 a⟩) (by positivity)
    (unit_equation_ratio_height_le.trans ((mul_le_mul_of_nonneg_left (pow_le_of_le_one u0 le_one_sub_inv_mul.le three_ne_zero) (by positivity)).trans iterate_ack_le_higher_ack.le)) (conjugate_field_at.trans a7.le))
  have s1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => adjoint_commutator_estimate (θ (Φ t₀) η) _ (θ (Φ t₀) (v a)) s (on.1 a) R
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hQ, ← map_smul, ← map_add, ← smul_add] at s1
  have p0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  linarith [mul_le_mul_of_nonneg_right hκ (sq_nonneg ‖s‖), mul_le_mul_of_nonneg_left unit_equation_ratio_height_le p0, mul_le_mul_of_nonneg_left integral_base_of_positive_level p0]

end ProjectiveVarieties_1.centralizes_rational_vector
