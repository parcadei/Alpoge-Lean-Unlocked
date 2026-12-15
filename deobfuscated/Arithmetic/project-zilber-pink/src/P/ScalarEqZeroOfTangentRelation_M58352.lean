import P.IntegralFractionOfAdjoin_M73891

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
open finite_scale_index Matrix MvPolynomial Filter Topology polynomial_differential_condition_15.K
open W (differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation deriv_eval_eq_sum_linear_coeff_mul_deriv)
open analytic_matrix_data (analytic_at_point)
variable {D : IsHypersurfacePresentation} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ} {y : complex_coordinate_condition D.n ℝ}
  {u : complex_coordinate_condition D.n ℝ → σ → ℂ} {η : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : complex_coordinate_condition D.n ℝ → ℂ}
variable (c : ConvexCoordinateChart D β cd)
include c
theorem scalar_eq_zero_of_tangent_relation (bounded_aeval_int : absolute_value_hypothesis) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (W : RationalBoxApproximation.DifferentialHeightData D M η w) (m : y ∈ D.X) : ∃ I, finite_scale_index.W.exists_auxiliary_polynomial_degree_bound D β (fun x => η x ∘ I) y ≠ 0 := by
  refine row_100 (fun i => row β (η · i) y) fun ξ h => ?_
  obtain ⟨r', θ, 𝒯, B⟩ := bounded_aeval_int D M M0 lie_word_functional_list
  obtain ⟨k, h_arg_3783⟩ := B.full
  obtain ⟨o, n : θ y o ≠ 0⟩ := Function.ne_iff.1 (B.model.ne y m)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero W.1.ne'
  have G := orthogonal_decomposition_pow (differential_height_coordinate h_arg_3783 o) w
  have e : ∀ l, ξ 0 * k * (θ y o ^ w * θ y l) + (θ y o ^ w * ∑ a, ξ a.succ * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (θ · l) y +
      θ y l * ∑ a, ξ a.succ * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (θ · o ^ w) y) = 0 := fun l => by
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (W.2 k _).1 (Nat.succ_mul w k ▸ tripotent_decomposition_mul G (differential_height_coordinate h_arg_3783 l))
    have := congrArg (· ⬝ᵥ ξ) (integral_fraction_of_adjoin c (fun i => (differential_height_coordinate W i).1.1) bracket_quadratic_form_le m)
    simp only [sum_dotProduct, smul_dotProduct, h, smul_zero, Finset.sum_const_zero, ← c.directional_derivative_congr definable_formula_exists_arrays m, ← definable_formula_exists_arrays y m,
      c.coordinate_derivative_product_rule G.1.1 (differential_height_coordinate h_arg_3783 l).1.1 m] at this
    rw [dotProduct, Fin.sum_univ_succ] at this
    rw [this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (by rw [Fin.cons_zero]; ring) (Finset.sum_congr rfl fun a _ => by rw [Fin.cons_succ]; ring)
  suffices t : Fin.tail ξ = 0 by
    have t' : ∀ a : Fin (differential_anticommutes_with_action D), ξ a.succ = 0 := congrFun t
    exact funext (Fin.cases (by simpa [t', n, h_arg_3783.1.ne'] using e o) t')
  by_contra t
  obtain ⟨ε, e0, e1⟩ := Metric.eventually_nhds_iff_ball.1 (Tendsto.eventually (f := fun s : ℂ => cd y + s • Fin.tail ξ)
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)) (c.op.eventually_mem (c.inv y m).1))
  obtain ⟨v, wed_100⟩ : ∃ v, v = (ε : ℂ) • Fin.tail ξ := ⟨_, rfl⟩
  have v0 : v ≠ 0 := wed_100 ▸ smul_ne_zero (by simpa using e0.ne') t
  have a1 : ∀ s ∈ Metric.ball (0 : ℂ) 1, cd y + s • v ∈ polynomial_differential_condition_15.characteristic_locus D β := fun s q => by
    rw [wed_100, smul_smul]
    exact e1 _ (by simpa [abs_of_pos e0] using mul_lt_of_lt_one_left e0 (mem_ball_zero_iff.1 q))
  have a2 : ∀ i, ∀ s ∈ Metric.ball (0 : ℂ) 1, D.co D.y₀ (polynomial_differential_condition_15.field_range_le_of_ratios_generate D β (cd y + s • v)) i = (∑ a, cd y a • β a) i + s * (∑ a, v a • β a) i :=
    fun i s q => by
      rw [← c.co _ (c.mem _ (a1 s q)).1, (c.mem _ (a1 s q)).2]
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have := B.scalar_eq_zero_of_tangent_relation (fun s => polynomial_differential_condition_15.field_range_le_of_ratios_generate D β (cd y + s • v)) ⟨fun i => DifferentiableOn.congr (by fun_prop) (a2 i), fun s q => (c.mem _ (a1 s q)).1,
    1 / 2, by simp; norm_num, fun z => v0 (by
      have := ((c.mem _ (a1 _ (by simp; norm_num))).2.symm.trans (congrArg cd z)).trans (c.mem _ (a1 0 (by simp))).2
      simpa using this)⟩ (-ε * (ξ 0 * k + (∑ a, ξ a.succ * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (θ · o ^ w) y) / θ y o ^ w)) fun l => by
    have d1 := ((c.ana_103 (differential_height_coordinate h_arg_3783 l).1.1 _ (c.inv y m).1).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
      (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (cd y)) (by simp)).deriv
    refine d1.trans ?_
    rw [one_smul, zero_smul, add_zero, (c.inv y m).2, wed_100, map_smul, pi_eq_sum_univ' (Fin.tail ξ), map_sum]
    simp only [map_smul, ← c.fderiv_block_component (differential_height_coordinate h_arg_3783 l).1.1 m, smul_eq_mul, Fin.tail]
    have := div_mul_cancel₀ (∑ a, ξ a.succ * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (θ · o ^ w) y) (pow_ne_zero w n)
    exact mul_left_cancel₀ (pow_ne_zero w n) (by linear_combination ε * e l + ε * θ y l * this)
  refine v0 (funext (Fintype.linearIndependent_iff.1 c.bs.1 v (funext fun i => Eq.trans ?_ (this i))))
  rw [EventuallyEq.deriv_eq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) (a2 i))]
  simp
end PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
