import P.ExistsBoundedLocalIdealExpansion_M64586

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple MvPolynomial Matrix

theorem aeval_along_affine_line {σ : Type} [Fintype σ] {x : ℝ → σ → ℂ} {x' : σ → ℂ} {t : ℝ}
    (hx : ∀ v, HasDerivAt (fun s => x s v) (x' v) t) (Q : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (∑ v, eval (x t) (pderiv v Q) * x' v) t := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p v hp =>
    simp only [map_mul, eval_X]
    convert hp.fun_mul (hx v) using 1
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul]
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu.symm]) (by simp), add_comm]
    simp only [Pi.single_eq_same, map_one, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun u _ => by ring)

theorem eval_smul_of_homogeneous_ternary {σ : Type} {k : ℕ} {Q : MvPolynomial σ ℂ} (hQ : Q.IsHomogeneous k) (c : ℂ)
    (x : σ → ℂ) : eval (c • x) Q = c ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ v ∈ d.support, d v = k := by simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (mem_support_iff.1 hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem adjoint_orbit_dot_product_identity (h : Adj_101 Ω) (a : V ν) (i : ν) :
    HasDerivAt (fun s : ℂ => ∑' l : ν → ℤ, ex ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ complex_of_rooted_direction_system a.2 + 2 * ((l i : ℂ) + a.1 i) * s))
      (2 * Real.pi * Complex.I * exists_glued_residue_data Ω a (some i)) 0 := by
  obtain ⟨c, c₀, hc⟩ := exists_pos_lower_bound_of_pos_def h.2
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun s => ex (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a + 2 * a.1 i * s))
    (differentiable_ex_2.continuous.comp (by fun_prop)).continuousOn
  set f : (ν → ℤ) → ℂ → ℂ := fun l s => ex ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ complex_of_rooted_direction_system a.2 + 2 * ((l i : ℂ) + a.1 i) * s) with hf
  have d : ∀ l s, HasDerivAt (f l) (Real.pi * Complex.I * (2 * ((l i : ℂ) + a.1 i) * 1) * f l s) s := fun l s =>
    AnalyticDifferentials.has_deriv_at_phase_comp (((hasDerivAt_id s).const_mul _).const_add _)
  have hu := (summable_lattice_exp_neg (n := ν)).mul_left
    (B * Real.exp (Real.pi * ((2 * (‖eve_101 Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))))
  have bound : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f l s‖ ≤ B * Real.exp (Real.pi *
      ((2 * (‖eve_101 Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) * Real.exp (-∑ i, |(l i : ℝ)|) := fun l s hs => by
    have e : f l s = ex (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a + 2 * a.1 i * s) *
        ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • (eve_101 Ω a + Pi.single i s))) := by
      rw [hf, ← determinant_product_equations_add]
      simp only [period_quadratic_expansion h.1 a fun i => l i, two_smul, dotProduct_add, dotProduct_single]
      congr 1
      ring
    have hs' := hB s (Metric.ball_subset_closedBall hs)
    rw [e, norm_mul, mul_assoc B]
    refine mul_le_mul hs' (theta_exponential_norm_le (Y := Ω.map Complex.im) (by positivity) (fun y => ?_) (fun u v => ?_)
      (fun u => ?_) l) (norm_nonneg _) ((norm_nonneg _).trans hs')
    · rw [show 2 * (c / 2) = c by ring]
      exact hc y
    · simpa using (half_pos c₀).le
    · refine (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm _ u).trans ((norm_add_le _ _).trans ?_))
      rw [Pi.norm_single]
      exact add_le_add_right (mem_ball_zero_iff.1 hs).le _
  have d' : ∀ l, DifferentiableOn ℂ (f l) (Metric.ball 0 1) := fun l s _ =>
    (d l s).differentiableAt.differentiableWithinAt
  have m : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  convert ((Complex.differentiableOn_tsum_of_summable_norm hu d' Metric.isOpen_ball bound).differentiableAt
    (Metric.isOpen_ball.mem_nhds m)).hasDerivAt using 1
  rw [← (Complex.hasSum_deriv_of_summable_norm hu d' Metric.isOpen_ball bound m).tsum_eq, exists_glued_residue_data, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [(d l 0).deriv, hf]
  simp only [Option.elim, mul_zero, add_zero]
  ring

theorem exists_eventual_residue_bound (h : Adj_101 Ω) (N : ℕ) (a : V ν) (j : Option ν) : ∃ (κ : ℂ) (c : ℝ → ℂ) (γ : ℝ → V ν), κ ≠ 0 ∧
    c 0 = 1 ∧ γ 0 = a ∧ ∀ b, HasDerivAt (fun s => c s * exi_109 N Ω (γ s) b) (κ * valuation_comparison_of_linear_forms N Ω a b j) 0 := by
  obtain _ | i := j
  · exact ⟨1, fun s => 1 + s, fun _ => a, one_ne_zero, by simp, rfl, fun b =>
      ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const _⟩
  refine ⟨2 * Real.pi * Complex.I, fun s => ex (a.1 i * s), fun s => a + (0, Pi.single i s),
    Complex.two_pi_I_ne_zero, by simp [ex_zero_2], by simp, fun b => ?_⟩
  have d := adjoint_orbit_dot_product_identity h (a + field_range_le_of_ratios_generate b) i
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal.const_mul (ex (sym (field_range_le_of_ratios_generate b) a)) using 1
  · funext s
    have e : complex_of_rooted_direction_system (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [complex_of_rooted_direction_system, Pi.single_apply]
      split_ifs <;> simp
    simp only [exi_109, valuation_comparison_of_linear_forms, of_apply, exists_glued_residue_data, Option.elim, one_mul, ← tsum_mul_left, ← determinant_product_equations_add]
    refine tsum_congr fun l => congrArg ex ?_
    simp only [sym, Prod.fst_add, Prod.snd_add, add_zero, transcendence_estimate_add, e, dotProduct_add, dotProduct_single,
      Pi.add_apply]
    push_cast
    ring
  · simp only [valuation_comparison_of_linear_forms, of_apply]
    ring

theorem mv_polynomial_property_holds : arithmetic_polynomial_condition_8 := by
  intro g N k Ω Q h hQ Q₀ a j
  obtain ⟨κ, c, γ, infinite_place_bounds_1, c₀, γ₀, d⟩ := exists_eventual_residue_bound h N a j
  have e := aeval_along_affine_line (x := fun s => c s • exi_109 N Ω (γ s)) d Q
  simp only [eval_smul_of_homogeneous_ternary hQ, Q₀, mul_zero, c₀, γ₀, one_smul] at e
  refine mul_left_cancel₀ infinite_place_bounds_1 ?_
  rw [mul_zero, ← e.unique (hasDerivAt_const _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end NumberFieldEmbeddings_1
