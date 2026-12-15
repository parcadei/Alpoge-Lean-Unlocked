import P.MatrixMeasureMulLe_M94434
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.ExistsUniformTraceBound_M45529
import P.MatrixBoundsOfEntrywiseApprox_M26085

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AnalyticCoordinates
open Matrix MvPolynomial finite_scale_index finite_scale_index.IsHypersurfacePresentation adjoint_mem_and_neg_eigenvalue Filter Topology
variable {D : IsHypersurfacePresentation} {r b : ℕ}

theorem absolute_value_comparison_of_extension_tests {Q : MvPolynomial (Fin r) ℂ} {x : V r} (h : ZeroFreePolydisc b Q) (l : ‖x‖ ≤ 1) : ‖eval x Q‖ ≤ ((b + 1) ^ r * (b + 1) : ℕ) := by
  classical
  have c : Q.support.card ≤ (b + 1) ^ r := (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (b + 1)) (⇑)
    (fun m u => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2
      ((monomial_le_degreeOf i u).trans ((degreeOf_le_totalDegree _ _).trans h.1)))) DFunLike.coe_injective.injOn).trans_eq (by simp)
  rw [eval_eq, Nat.cast_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ((b + 1 : ℕ) : ℝ) fun m _ => ?_).trans
    ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (Nat.cast_nonneg _))))
  rw [norm_mul, norm_prod, Nat.cast_succ]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm x i).trans l)))).trans (K.box_parametrization_principle.arithmetic_valuation_condition_holds b _ (h.2 m)).1
theorem auxiliary_polynomial_cons (c : holds_after_finite_extension.HomogeneousConePresentation D) {θ : complex_coordinate_condition D.n ℝ → V r} (m : ∀ i, D.DifferentiablePointGerm (θ · i)) {y} (u : y ∈ D.X) {i} (h : θ y i ≠ 0) (I : Fin c.N → Fin r) :
    fib_100.exists_auxiliary_polynomial_degree_bound c (fun l x => θ x ((Fin.cons i I : Fin (c.N + 1) → Fin r) l)) y =
      θ y i ^ (c.N + 1) * (fderiv ℂ (fun v => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ i (c.pt v) ∘ I) (c.cd y)).det := by
  obtain ⟨a, e, -⟩ := c.bij.2 y u
  have d := fun l => ((analytic_on_complex_ball.P.pull_differentiable_germ_iff c).1 (m l)).differentiableAt (c.op.1.mem_nhds a)
  have h' : θ (c.pt (c.cd y)) i ≠ 0 := e.symm ▸ h
  have n := (d i).continuousAt.eventually_ne h'
  have d' : ∀ l, DifferentiableAt ℂ (fun v => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ i (c.pt v) l) (c.cd y) := fun l => (d l).mul ((d i).inv h')
  have k := holds_after_finite_extension.AnalyticContinuation_1.wronskian_mul_common_factor (x' := fun l => θ y ((Fin.cons i I : Fin (c.N + 1) → Fin r) l)) (M := 1) (s := θ y i)
    (x := fun l => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ i y ((Fin.cons i I : Fin (c.N + 1) → Fin r) l))
    (l' := fun l => fderiv ℂ (fun v => θ (c.pt v) ((Fin.cons i I : Fin (c.N + 1) → Fin r) l)) (c.cd y))
    (l := fun l => fderiv ℂ (fun v => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ i (c.pt v) ((Fin.cons i I : Fin (c.N + 1) → Fin r) l)) (c.cd y))
    (μ := fderiv ℂ (fun v => θ (c.pt v) i) (c.cd y)) (fun l => (mul_div_cancel₀ _ h).symm) fun l w => by
      rw [one_mulVec, EventuallyEq.fderiv_eq (n.mono fun v q => (mul_div_cancel₀ _ q).symm)]
      refine (congrArg (· w) ((d i).hasFDerivAt.mul (d' _).hasFDerivAt).fderiv).trans ?_
      rw [e]; rfl
  rw [det_one, mul_one] at k
  refine k.trans (congrArg _ ?_)
  have z : fderiv ℂ (fun v => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ i (c.pt v) i) (c.cd y) = 0 :=
    (EventuallyEq.fderiv_eq (n.mono fun v q => div_self q)).trans (fderiv_const_apply 1)
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun p _ => mul_eq_zero_of_left (mul_eq_zero_of_right _
    (by exact congrArg (· (Pi.single p 1)) z)) _, add_zero, ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
    (hasFDerivAt_pi.2 fun l => (d' (I l)).hasFDerivAt : HasFDerivAt (fun v => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ i (c.pt v) ∘ I) _ _).fderiv]
  exact (congrArg (· * _) ((one_mul _).trans (div_self h))).trans ((one_mul _).trans (congrArg det (Matrix.ext fun p q => by
    rw [LinearMap.toMatrix'_apply]; rfl)))

theorem bounded_sum_combined_index : one_le_mul_norm_of_eval_identity := fun D C c R b k t Q B l r1 shifted_commutator_sandwich_eq_zero mixed_anticommutator_eq_scaled_delta c1 n1 eval_complexity_bound lo h => by
  have block_matrix_data := (C.base 3 three_pos dvd_rfl).1
  replace B : ContainsSpecialLinear_1 b := B.trans l
  obtain ⟨i, ist_101⟩ : ∃ i, ‖C.θ 3 D.y₀ i‖ = 1 := by
    by_contra! q
    exact ((pi_norm_lt_iff one_pos).2 fun i => ((norm_le_pi_norm _ i).trans n1.le).lt_of_ne (q i)).ne n1
  have i0 := norm_ne_zero_iff.1 (ist_101.trans_ne one_ne_zero)
  have := eval_complexity_bound c c1 D.y₀ ⟨analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, mixed_anticommutator_eq_scaled_delta⟩ 1 i ⟨⟨by simp, fun x => by simp⟩, fun y u => by rwa [one_mulVec]⟩
  simp only [one_mulVec] at this
  obtain ⟨I, q⟩ := this (fun l => by rw [SiegelGeometry.F.exists_intermediate_field_with_indep_generators, norm_div, ist_101, div_one]; exact (norm_le_pi_norm _ l).trans n1.le) i0
  obtain ⟨p, e⟩ := h (Fin.cons i I)
  replace e := congrArg norm e
  rw [cone_coordinate_coefficient, auxiliary_polynomial_cons c (fun l => (block_matrix_data.integral_of_derivation_valuation_bounds l).1) analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients i0, norm_pow, norm_mul, norm_pow, ist_101, one_pow, one_mul, norm_mul] at e
  have exi_122 : (0 : ℝ) < b := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)
  have w : ((3 ^ (b * (1 + b)) * b : ℕ) : ℝ)⁻¹ ≤ multivariate_polynomial_condition_29.exists_valuation_witnesses C D.y₀ / b := by
    rw [Nat.cast_mul, mul_inv, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right (le_trans ?_ (lo _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)) exi_122.le
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.2 (show _ ≤ ((b * (1 + b) : ℕ) : ℝ) * 1 by
      push_cast; nlinarith [(Nat.cast_le (α := ℝ)).2 l])).trans ?_)
    rw [Real.exp_nat_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) Real.exp_one_lt_three.le _
  have v := ((pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) w b).trans q) k).trans_eq e).trans
    (mul_le_mul_of_nonneg_left (absolute_value_comparison_of_extension_tests p n1.le) (norm_nonneg t))
  have o : ∀ {j}, 1 ≤ A j b := NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)
  have s : ∀ {j}, b ≤ A j b := NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl
  rw [← pow_mul, inv_pow, ← Nat.cast_pow, inv_le_iff_one_le_mul₀ (Nat.cast_pos.2 (by have := Nat.cast_pos.1 exi_122; positivity)),
    mul_assoc, mul_comm, ← Nat.cast_mul] at v
  exact v.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.ad B s o) (NumberFieldPolynomials_5.polynomial_sum_range_bound r1)) (NumberFieldPolynomials_5.ad B s o))
    (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B s (NumberFieldPolynomials_5.ad B o s))) s) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B s (NumberFieldPolynomials_5.polynomial_sum_range_bound shifted_commutator_sandwich_eq_zero))))) (norm_nonneg t))

end PolynomialMethods.AnalyticCoordinates
