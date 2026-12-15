import P.SumPullbackEqOfBilinearFormEq_M29184

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w_arith.Hyperbolic_1.SmoothMap_1

open w_arith.Hyperbolic_1

variable {E : Type} [NormedAddCommGroup E]

private lemma exists_lipschitz_remainder {f : ℂ → E} (hf : ContinuousOn f (closedBall 0 1)) :
    ∃ M, 0 ≤ M ∧ ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  exact ⟨max M 0, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩

private lemma integrable_on_norm_deriv_sq [NormedSpace ℂ E] [CompleteSpace E] {h : ℂ → E} {b : ℂ → ℝ} (hb : IntegrableOn b (ball 0 1))
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ ^ 2 ≤ b z) :
    IntegrableOn (fun z => ‖deriv h z‖ ^ 2) (ball 0 1) := by
  refine Integrable.mono' hb (((aestronglyMeasurable_deriv h _).norm).pow 2) ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hle z hz

private lemma differentiable_at_of_mem_ball [NormedSpace ℂ E] {f : ℂ → E} (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : DifferentiableAt ℂ f z :=
  hf.differentiableAt (isOpen_ball.mem_nhds hz)

theorem meromorphic_unit_at_cusp_const [NormedSpace ℂ E] (c : E) : IsMeromorphicUnitAtCusp (fun _ : ℂ => c) := by
  refine ⟨continuousOn_const, differentiableOn_const _, ?_⟩
  simp

theorem meromorphic_unit_at_cusp_add [NormedSpace ℂ E] [CompleteSpace E] {f g : ℂ → E} (hf : IsMeromorphicUnitAtCusp f) (hg : IsMeromorphicUnitAtCusp g) : IsMeromorphicUnitAtCusp (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  refine integrable_on_norm_deriv_sq ((hf.2.2.const_mul 2).add (hg.2.2.const_mul 2)) fun z hz => ?_
  rw [Pi.add_apply]
  rw [deriv_fun_add (differentiable_at_of_mem_ball hf.2.1 hz) (differentiable_at_of_mem_ball hg.2.1 hz)]
  have h1 := norm_add_le (deriv f z) (deriv g z)
  have h2 := norm_nonneg (deriv f z + deriv g z)
  nlinarith [sq_nonneg (‖deriv f z‖ - ‖deriv g z‖)]

theorem meromorphic_unit_at_cusp_sub [NormedSpace ℂ E] [CompleteSpace E] {f g : ℂ → E} (hf : IsMeromorphicUnitAtCusp f) (hg : IsMeromorphicUnitAtCusp g) : IsMeromorphicUnitAtCusp (fun z => f z - g z) := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, ?_⟩
  refine integrable_on_norm_deriv_sq ((hf.2.2.const_mul 2).add (hg.2.2.const_mul 2)) fun z hz => ?_
  rw [Pi.add_apply]
  rw [deriv_fun_sub (differentiable_at_of_mem_ball hf.2.1 hz) (differentiable_at_of_mem_ball hg.2.1 hz)]
  have h1 := norm_sub_le (deriv f z) (deriv g z)
  have h2 := norm_nonneg (deriv f z - deriv g z)
  nlinarith [sq_nonneg (‖deriv f z‖ - ‖deriv g z‖)]

theorem meromorphic_unit_at_cusp_mul {f g : ℂ → ℂ} (hf : IsMeromorphicUnitAtCusp f) (hg : IsMeromorphicUnitAtCusp g) : IsMeromorphicUnitAtCusp (fun z => f z * g z) := by
  obtain ⟨Mf, h_le_2825, hMf⟩ := exists_lipschitz_remainder hf.1
  obtain ⟨preserves_invariant_tensors, h_le_8146, hMg⟩ := exists_lipschitz_remainder hg.1
  refine ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, ?_⟩
  refine integrable_on_norm_deriv_sq
    ((hf.2.2.const_mul (2 * preserves_invariant_tensors ^ 2)).add (hg.2.2.const_mul (2 * Mf ^ 2))) fun z hz => ?_
  show _ ≤ 2 * preserves_invariant_tensors ^ 2 * _ + 2 * Mf ^ 2 * _
  rw [deriv_fun_mul (differentiable_at_of_mem_ball hf.2.1 hz) (differentiable_at_of_mem_ball hg.2.1 hz)]
  have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have hA : ‖deriv f z * g z‖ ≤ ‖deriv f z‖ * preserves_invariant_tensors := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hMg z hz') (norm_nonneg _)
  have hB : ‖f z * deriv g z‖ ≤ Mf * ‖deriv g z‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMf z hz') (norm_nonneg _)
  have h1 := norm_add_le (deriv f z * g z) (f z * deriv g z)
  have h2 := norm_nonneg (deriv f z * g z + f z * deriv g z)
  have h3 : ‖deriv f z * g z + f z * deriv g z‖ ≤ ‖deriv f z‖ * preserves_invariant_tensors + Mf * ‖deriv g z‖ := by linarith
  have h4 : 0 ≤ ‖deriv f z‖ * preserves_invariant_tensors := mul_nonneg (norm_nonneg _) h_le_8146
  have h5 : 0 ≤ Mf * ‖deriv g z‖ := mul_nonneg h_le_2825 (norm_nonneg _)
  calc ‖deriv f z * g z + f z * deriv g z‖ ^ 2 ≤ (‖deriv f z‖ * preserves_invariant_tensors + Mf * ‖deriv g z‖) ^ 2 :=
        pow_le_pow_left₀ h2 h3 2
    _ ≤ 2 * preserves_invariant_tensors ^ 2 * ‖deriv f z‖ ^ 2 + 2 * Mf ^ 2 * ‖deriv g z‖ ^ 2 := by
        nlinarith [sq_nonneg (‖deriv f z‖ * preserves_invariant_tensors - Mf * ‖deriv g z‖)]

theorem meromorphic_at_cusp_apply [NormedSpace ℂ E] [CompleteSpace E] {ι : Type} [Fintype ι] {f : ℂ → ι → E} (hf : IsMeromorphicUnitAtCusp f) (i : ι) :
    IsMeromorphicUnitAtCusp (fun z => f z i) := by
  refine ⟨(continuous_apply i).comp_continuousOn hf.1, differentiableOn_pi.1 hf.2.1 i, ?_⟩
  refine integrable_on_norm_deriv_sq hf.2.2 fun z hz => ?_
  have hd := (differentiable_at_of_mem_ball hf.2.1 hz).hasDerivAt
  rw [(hasDerivAt_pi.1 hd i).deriv]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2

theorem meromorphic_unit_at_cusp_pi [NormedSpace ℂ E] [CompleteSpace E] {ι : Type} [Fintype ι] {f : ℂ → ι → E} (hf : ∀ i, IsMeromorphicUnitAtCusp (fun z => f z i)) : IsMeromorphicUnitAtCusp f := by
  refine ⟨continuousOn_pi.2 fun i => (hf i).1, differentiableOn_pi.2 fun i => (hf i).2.1, ?_⟩
  refine integrable_on_norm_deriv_sq
    ((integrable_finsetSum Finset.univ fun i _ => (hf i).2.2).const_mul (Fintype.card ι)) fun z hz => ?_
  have hd : HasDerivAt f (fun i => deriv (fun z => f z i) z) z :=
    hasDerivAt_pi.2 fun i => (differentiable_at_of_mem_ball (hf i).2.1 hz).hasDerivAt
  rw [hd.deriv]
  set x : ι → E := fun i => deriv (fun z => f z i) z
  have hsum : ‖x‖ ≤ ∑ i, ‖x i‖ :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).2
      fun i => Finset.single_le_sum (f := fun i => ‖x i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  calc ‖x‖ ^ 2 ≤ (∑ i, ‖x i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ ≤ (Finset.univ : Finset ι).card * ∑ i, ‖x i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = (Fintype.card ι : ℝ) * ∑ i, ‖deriv (fun z => f z i) z‖ ^ 2 := by
        rw [Finset.card_univ]

theorem meromorphic_at_cusp_sum [NormedSpace ℂ E] [CompleteSpace E] {ι : Type} (s : Finset ι) {f : ι → ℂ → E} (hf : ∀ i ∈ s, IsMeromorphicUnitAtCusp (f i)) :
    IsMeromorphicUnitAtCusp (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using meromorphic_unit_at_cusp_const (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact meromorphic_unit_at_cusp_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem meromorphic_unit_at_cusp_eval {N : ℕ} {X : ℂ → Space_1 N} (hX : IsMeromorphicUnitAtCusp X) (p : MvPolynomial (Fin N) ℂ) :
    IsMeromorphicUnitAtCusp (fun z => MvPolynomial.eval (X z) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using meromorphic_unit_at_cusp_const a
  | add p q hp hq => simpa using meromorphic_unit_at_cusp_add hp hq
  | mul_X p i hp => simpa using meromorphic_unit_at_cusp_mul hp (meromorphic_at_cusp_apply hX i)

theorem growth_bound_mono [NormedSpace ℂ E] {T T' : ℝ} {f : ℂ → E} (h : analytic_growth_bound T f) (hT : T ≤ T') : analytic_growth_bound T' f :=
  ⟨h.1, fun z hz => (h.2.1 z hz).trans hT, h.2.2.trans hT⟩

theorem exists_uniform_radial_growth_bound [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} (hf : IsMeromorphicUnitAtCusp f) :
    ∃ T, ∀ r ∈ Set.Ioo (0 : ℝ) 1, analytic_growth_bound T (fun z => f (r * z)) := by
  obtain ⟨M, first_period_eq, hM⟩ := exists_lipschitz_remainder hf.1
  set D := ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2
  refine ⟨max M D, fun r hr => ⟨?_, ?_, ?_⟩⟩
  · intro z hz
    have hmem : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
      exact (mul_le_of_le_one_right hr.1.le this).trans_lt hr.2
    exact (hf.2.1.analyticAt (isOpen_ball.mem_nhds hmem)).comp (analyticAt_const.mul analyticAt_id)
  · intro z hz
    have hmem : (r : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
      exact (mul_le_of_le_one_right hr.1.le this).trans hr.2.le
    exact (hM _ hmem).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hderiv : ∀ z : ℂ, ‖deriv (fun z => f (r * z)) z‖ ^ 2 = r ^ 2 * ‖deriv f (r • z)‖ ^ 2 := by
      intro z
      rw [show (fun z => f (r * z)) = (f <| (r : ℂ) * ·) from rfl, deriv_comp_mul_left, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, Complex.real_smul]
      ring
    simp_rw [hderiv]
    rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume (fun w => ‖deriv f w‖ ^ 2) (ball (0 : ℂ) 1) hr.1, smul_unitBall_of_pos hr.1,
      Complex.finrank_real_complex, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr.1.ne'), one_mul]
    refine setIntegral_mono_set hf.2.2 (Eventually.of_forall fun z => by positivity)
      (ball_subset_ball hr.2.le).eventuallyLE

end w_arith.Hyperbolic_1.SmoothMap_1
