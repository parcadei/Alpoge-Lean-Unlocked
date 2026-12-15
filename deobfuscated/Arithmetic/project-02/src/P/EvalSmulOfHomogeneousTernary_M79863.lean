import P.ExistsBoundedLocalIdealExpansion_M16529

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open MvPolynomial Matrix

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
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib,
      Finset.sum_mul]
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu.symm]) (by simp), add_comm]
    simp only [Pi.single_eq_same, map_one, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun u _ => by ring)

theorem eval_smul_of_homogeneous_ternary {σ : Type} {k : ℕ} {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (c : ℂ)
    (x : σ → ℂ) : eval (c • x) Q = c ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ v ∈ d.support, d v = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (mem_support_iff.1 hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, e]
  ring

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem adjoint_orbit_dot_product_identity (h : is_period_matrix Ω) (a : period_coordinate_space ν) (i : ν) :
    HasDerivAt (fun s : ℂ => ∑' l : ν → ℤ, complex_phase ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i =>
      (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ complexify_vector_1 a.2 + 2 * ((l i : ℂ) + a.1 i) * s))
      (2 * Real.pi * Complex.I * period_coordinate_2 Ω a (some i)) 0 := by
  obtain ⟨c, c₀, hc⟩ := pos_def_lower_bound h.2
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun s => complex_phase (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a + 2 * a.1 i * s))
    (differentiable_complex_phase.continuous.comp (by fun_prop)).continuousOn
  set f : (ν → ℤ) → ℂ → ℂ :=
    fun l s => complex_phase ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ complexify_vector_1 a.2 + 2 * ((l i : ℂ) + a.1 i) * s) with hf
  have d : ∀ l s, HasDerivAt (f l) (Real.pi * Complex.I * (2 * ((l i : ℂ) + a.1 i) * 1) * f l s)
    s := fun l s =>
    has_deriv_at_complex_phase (((hasDerivAt_id s).const_mul _).const_add _)
  have hu := (summable_exp_neg_sum_abs_1 (n := ν)).mul_left
    (B * Real.exp (Real.pi * ((2 * (‖period_vector Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))))
  have bound : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f l s‖ ≤ B * Real.exp (Real.pi *
      ((2 * (‖period_vector Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) * Real.exp (-∑ i, |(l i : ℝ)|) :=
        fun l s hs => by
    have e : f l s = complex_phase (complexify_vector_1 a.1 ⬝ᵥ period_vector Ω a + 2 * a.1 i * s) *
        complex_phase ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i =>
          (l i : ℂ)) + 2 • (period_vector Ω a + Pi.single i s))) := by
      rw [hf, ← complex_phase_add]
      simp only [period_quadratic_expansion h.1 a fun i => l i, two_smul, dotProduct_add, dotProduct_single]
      congr 1
      ring
    have hs' := hB s (Metric.ball_subset_closedBall hs)
    rw [e, norm_mul, mul_assoc B]
    refine mul_le_mul hs' (norm_theta_term_le_prod (Y := Ω.map Complex.im) (by
      positivity) (fun y => ?_) (fun u v => ?_)
      (fun u => ?_) l) (norm_nonneg _) ((norm_nonneg _).trans hs')
    · rw [show 2 * (c / 2) = c by ring]
      exact hc y
    · simpa using (half_pos c₀).le
    · refine (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm _ u).trans
        ((norm_add_le _ _).trans ?_))
      rw [Pi.norm_single]
      exact add_le_add_right (mem_ball_zero_iff.1 hs).le _
  have d' : ∀ l, DifferentiableOn ℂ (f l) (Metric.ball 0 1) := fun l s _ =>
    (d l s).differentiableAt.differentiableWithinAt
  have m : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  convert ((Complex.differentiableOn_tsum_of_summable_norm hu d' Metric.isOpen_ball
    bound).differentiableAt
    (Metric.isOpen_ball.mem_nhds m)).hasDerivAt using 1
  rw [← (Complex.hasSum_deriv_of_summable_norm hu d' Metric.isOpen_ball bound m).tsum_eq, period_coordinate_2,
    ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [(d l 0).deriv, hf]
  simp only [Option.elim, mul_zero, add_zero]
  ring

theorem exists_eventual_residue_bound (h : is_period_matrix Ω) (N : ℕ) (a : period_coordinate_space ν) (j : Option ν) :
    ∃ (κ : ℂ) (c : ℝ → ℂ) (γ : ℝ → period_coordinate_space ν), κ ≠ 0 ∧
    c 0 = 1 ∧ γ 0 = a ∧ ∀ b, HasDerivAt (fun s =>
      c s * exi_109 N Ω (γ s) b) (κ * valuation_comparison_of_linear_forms N Ω a b j) 0 := by
  obtain _ | i := j
  · exact ⟨1, fun s => 1 + s, fun _ => a, one_ne_zero, by simp, rfl, fun b =>
      ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const _⟩
  refine ⟨2 * Real.pi * Complex.I, fun s => complex_phase (a.1 i * s), fun s => a + (0, Pi.single i s),
    Complex.two_pi_I_ne_zero, by simp [complex_phase_zero], by simp, fun b => ?_⟩
  have d := adjoint_orbit_dot_product_identity h (a + residue_period_coordinates b) i
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal.const_mul (complex_phase (real_pairing (residue_period_coordinates b) a)) using 1
  · funext s
    have e : complexify_vector_1 (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [complexify_vector_1, Pi.single_apply]
      split_ifs <;> simp
    simp only [exi_109, valuation_comparison_of_linear_forms, of_apply, period_coordinate_2, Option.elim, one_mul, ← tsum_mul_left,
      ← complex_phase_add]
    refine tsum_congr fun l => congrArg complex_phase ?_
    simp only [real_pairing, Prod.fst_add, Prod.snd_add, add_zero, complexify_add_1, e,
      dotProduct_add, dotProduct_single,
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

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Height

theorem log_height_congr_abs {L ι : Type} [Field L] [NumberField L] {x y : ι → L}
    (h : ∀ (v : AbsoluteValue L ℝ) i, v (x i) = v (y i)) : logHeight x = logHeight y := by
  classical
  have e : x = 0 ↔ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, ← (AbsoluteValue.trivial (R := L) (S := ℝ)).eq_zero, h]
  by_cases hx : x = 0
  · rw [hx, e.1 hx]
  · simp only [logHeight_eq_log_mulHeight, mulHeight_eq hx, mulHeight_eq (mt e.2 hx), h]

theorem phase_int_mul (n : ℤ) (t : ℂ) : complex_phase (n * t) = complex_phase t ^ n := by
  rw [complex_phase, complex_phase, ← Complex.exp_int_mul, mul_left_comm]

theorem normalized_generic_point_eq_exp {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}
    (h : is_period_matrix Ω) {N M : ℕ} (M₀ : M ≠ 0)
    (hM : N ∣ M) (l : (ν → ℤ) × (ν → ℤ)) (b : paired_residue_indices ν N) :
    ∃ (n : ℤ) (r : paired_residue_indices ν M),
      exi_109 N Ω (torsion_card_le_degree_pow M l) b = complex_phase (1 / M ^ 2) ^ n * theta_coefficient M Ω r := by
  have := NeZero.mk M₀
  obtain ⟨j, hj⟩ := hM
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨u, hu⟩ : ∃ u, residue_period_coordinates b = (M : ℝ)⁻¹ • period_lattice_vector u :=
    ⟨(j : ℤ) • integer_series_to_laurent b, by
    rw [residue_vector_eq_inv_smul_period, period_lattice_vector_zsmul, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  obtain ⟨r, hr⟩ := exists_laurent_congruence (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show integer_series_to_laurent (0 : paired_residue_indices ν M) = 0 from rfl, zero_add, zero_add] at hq
  have e : torsion_card_le_degree_pow M l + residue_period_coordinates b = residue_period_coordinates r + period_lattice_vector q := by
    rw [torsion_card_le_degree_pow, hu, ← smul_add, ← period_lattice_vector_add, hq, period_lattice_vector_add, period_lattice_vector_zsmul,
      smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← residue_vector_eq_inv_smul_period]
  refine ⟨u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q.1 ⬝ᵥ q.2) - M * (q.1 ⬝ᵥ (integer_series_to_laurent r).2 - q.2 ⬝ᵥ
    (integer_series_to_laurent r).1), r, ?_⟩
  rw [period_coordinate_eval_eq h, stable_of_integral_pairing, e, theta_period_translation_2 h,
    ← complex_phase_eq_neg_one_pow, ← complex_phase_add, ← mul_assoc, ← complex_phase_add, ← phase_int_mul, theta_coefficient]
  congr 2
  rw [hu, residue_vector_eq_inv_smul_period r, torsion_card_le_degree_pow, real_pairing_smul_left_1,
    real_pairing_smul_right_2, real_pairing_smul_right_2, real_pairing_period_vectors,
    real_pairing_period_vectors]
  push_cast
  field_simp
  ring

theorem polynomial_specialization_condition_holds_9 : etale_presentation_with_log_height_bound := by
  intro g N M L _ _ z M₀ hM l
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := z.torsion_subgroup_reduction
  choose n r hr using normalized_generic_point_eq_exp z.exi_130 M₀ hM l
  have ζ₁ : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← phase_int_mul, complex_phase_eq_of_even_shift_1 (t := 0) 1 (by
      push_cast; field_simp; ring),
      complex_phase_zero])
  refine ⟨fun b => ζ ^ n b * z.y (r b), ⟨κ, infinite_place_bounds_1, funext fun b => ?_⟩, ?_⟩
  · simp only [hr, hκ, Pi.smul_apply, Function.comp_apply, map_mul, map_zpow₀, hζ, smul_eq_mul]
    ring
  · refine (log_height_congr_abs fun v b => ?_).trans_le (logHeight_comp_le r z.y)
    have : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 2 * M ^ 2) (by positivity)).1 (by
      rw [← v.map_pow, ζ₁, v.map_one])
    simp [this]

end NumberFieldEmbeddings_1

end
