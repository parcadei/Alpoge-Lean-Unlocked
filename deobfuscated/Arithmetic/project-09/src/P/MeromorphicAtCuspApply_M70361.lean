import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Polynomial

namespace w_arith.Hyperbolic_1

private lemma integrable_on_derivative_norm_sq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {u : ℂ → E} {b : ℂ → ℝ} (hb : IntegrableOn b (ball 0 1))
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv u z‖ ^ 2 ≤ b z) :
    IntegrableOn (fun z => ‖deriv u z‖ ^ 2) (ball 0 1) :=
  Integrable.mono' hb ((stronglyMeasurable_deriv u).aestronglyMeasurable.norm.pow 2)
    (ae_restrict_of_forall_mem measurableSet_ball fun z hz => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle z hz)

private lemma meromorphic_unit_at_cusp_const (c : ℂ) : IsMeromorphicUnitAtCusp (fun _ : ℂ => c) := by
  refine ⟨continuousOn_const, differentiableOn_const c, ?_⟩
  simp

private lemma meromorphic_unit_at_cusp_add {f g : ℂ → ℂ} (hf : IsMeromorphicUnitAtCusp f) (hg : IsMeromorphicUnitAtCusp g) :
    IsMeromorphicUnitAtCusp (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, integrable_on_derivative_norm_sq ((hf.2.2.const_mul 2).add
    (hg.2.2.const_mul 2)) fun z hz => ?_⟩
  have hz' := isOpen_ball.mem_nhds hz
  rw [((hf.2.1.differentiableAt hz').hasDerivAt.fun_add (hg.2.1.differentiableAt hz').hasDerivAt).deriv,
    Pi.add_apply]
  have := norm_add_le (deriv f z) (deriv g z)
  nlinarith [norm_nonneg (deriv f z + deriv g z), norm_nonneg (deriv f z), norm_nonneg (deriv g z),
    sq_nonneg (‖deriv f z‖ - ‖deriv g z‖)]

private lemma meromorphic_unit_at_cusp_mul {f g : ℂ → ℂ} (hf : IsMeromorphicUnitAtCusp f) (hg : IsMeromorphicUnitAtCusp g) :
    IsMeromorphicUnitAtCusp (fun z => f z * g z) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.1
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.1
  refine ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, integrable_on_derivative_norm_sq ((hf.2.2.const_mul (2 * N ^ 2)).add
    (hg.2.2.const_mul (2 * M ^ 2))) fun z hz => ?_⟩
  have hz' := isOpen_ball.mem_nhds hz
  rw [((hf.2.1.differentiableAt hz').hasDerivAt.fun_mul (hg.2.1.differentiableAt hz').hasDerivAt).deriv,
    Pi.add_apply]
  have hfz := hM z (ball_subset_closedBall hz)
  have h_ne_zero_105 := hN z (ball_subset_closedBall hz)
  have h1 := norm_add_le (deriv f z * g z) (f z * deriv g z)
  rw [norm_mul, norm_mul] at h1
  have ha : ‖deriv f z‖ * ‖g z‖ ≤ ‖deriv f z‖ * N := mul_le_mul_of_nonneg_left h_ne_zero_105 (norm_nonneg _)
  have hb : ‖f z‖ * ‖deriv g z‖ ≤ M * ‖deriv g z‖ := mul_le_mul_of_nonneg_right hfz (norm_nonneg _)
  have lie_103 : 0 ≤ N := (norm_nonneg _).trans h_ne_zero_105
  have first_period_eq : 0 ≤ M := (norm_nonneg _).trans hfz
  have hs : ‖deriv f z * g z + f z * deriv g z‖ ≤ ‖deriv f z‖ * N + M * ‖deriv g z‖ := by linarith
  have hs0 := norm_nonneg (deriv f z * g z + f z * deriv g z)
  nlinarith [mul_nonneg (norm_nonneg (deriv f z)) lie_103, mul_nonneg first_period_eq (norm_nonneg (deriv g z)),
    sq_nonneg (‖deriv f z‖ * N - M * ‖deriv g z‖)]

private lemma meromorphic_at_cusp_sum_1 {κ : Type} (s : Finset κ) {F : κ → ℂ → ℂ} (hF : ∀ i, IsMeromorphicUnitAtCusp (F i)) :
    IsMeromorphicUnitAtCusp (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using meromorphic_unit_at_cusp_const 0
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using meromorphic_unit_at_cusp_add (hF a) ih

private lemma meromorphic_unit_at_cusp_eval (q : ℂ[X]) : IsMeromorphicUnitAtCusp (fun z => q.eval z) := by
  refine ⟨q.continuous.continuousOn, q.differentiable.differentiableOn, ?_⟩
  have : (fun z => ‖deriv (fun z => q.eval z) z‖ ^ 2) = fun z => ‖(derivative q).eval z‖ ^ 2 := by
    funext z; rw [Polynomial.deriv]
  rw [this]
  exact ((derivative q).continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    |>.mono_set ball_subset_closedBall

private lemma meromorphic_at_cusp_inv {h : ℂ → ℂ} (hh : IsMeromorphicUnitAtCusp h)
    (hei_109 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖h z‖) : IsMeromorphicUnitAtCusp (fun z => (h z)⁻¹) := by
  have eva_108 : ∀ z ∈ closedBall (0 : ℂ) 1, h z ≠ 0 := fun z hz h0 => by
    have := hei_109 z hz; rw [h0, norm_zero] at this; norm_num at this
  refine ⟨hh.1.inv₀ eva_108, hh.2.1.inv fun z hz => eva_108 z (ball_subset_closedBall hz),
    integrable_on_derivative_norm_sq (hh.2.2.const_mul 16) fun z hz => ?_⟩
  have hz' := isOpen_ball.mem_nhds hz
  have hd := hh.2.1.differentiableAt hz'
  have h_loc_8439 := eva_108 z (ball_subset_closedBall hz)
  rw [(hd.hasDerivAt.fun_inv h_loc_8439).deriv, norm_div, norm_neg, norm_pow]
  have hl := hei_109 z (ball_subset_closedBall hz)
  have hq : 1 / 4 ≤ ‖h z‖ ^ 2 := by nlinarith
  have hpos : 0 < ‖h z‖ ^ 2 := by positivity
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h4 : (1 / 4) ^ 2 ≤ (‖h z‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hq 2
  nlinarith [sq_nonneg ‖deriv h z‖]

private lemma meromorphic_at_cusp_apply {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} (hf : IsMeromorphicUnitAtCusp f) (i : ι) :
    IsMeromorphicUnitAtCusp (fun z => f z i) := by
  refine ⟨(continuous_apply i).comp_continuousOn hf.1, differentiableOn_pi.1 hf.2.1 i,
    integrable_on_derivative_norm_sq hf.2.2 fun z hz => ?_⟩
  have hz' := isOpen_ball.mem_nhds hz
  have hd : ∀ j, DifferentiableAt ℂ (fun z => f z j) z := fun j =>
    (differentiableOn_pi.1 hf.2.1 j).differentiableAt hz'
  have : deriv (fun z => f z i) z = deriv f z i := by rw [deriv_pi hd]
  rw [this]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (deriv f z) i) 2

private lemma meromorphic_unit_at_cusp_pi {ι : Type} [Fintype ι] {g : ℂ → ι → ℂ} (hg : ∀ i, IsMeromorphicUnitAtCusp (fun z => g z i)) :
    IsMeromorphicUnitAtCusp g := by
  refine ⟨continuousOn_pi.2 fun i => (hg i).1, differentiableOn_pi.2 fun i => (hg i).2.1,
    integrable_on_derivative_norm_sq (integrable_finsetSum Finset.univ fun i _ => (hg i).2.2) fun z hz => ?_⟩
  have hz' := isOpen_ball.mem_nhds hz
  rw [deriv_pi fun j => ((hg j).2.1).differentiableAt hz']
  set v : ι → ℂ := fun i => deriv (fun z => g z i) z
  have hS : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have hle : ‖v‖ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun i => Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ i))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ∑ i, ‖v i‖ ^ 2 := Real.sq_sqrt hS

private lemma exists_polynomial_approx_on_unit_ball {h : ℂ → ℂ} (hc : ContinuousOn h (closedBall 0 1))
    (hd : DifferentiableOn ℂ h (ball 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℂ[X], ∀ z ∈ closedBall (0 : ℂ) 1, ‖h z - q.eval z‖ < ε := by
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hc) (ε / 2) (by positivity)
  set r : ℝ := 1 - min (δ / 2) (1 / 2) with hr
  have hm0 : 0 < min (δ / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
  have hm1 : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have h_loc_17929 : min (δ / 2) (1 / 2) < δ := (min_le_left _ _).trans_lt (by linarith)
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  set R : NNReal := Real.toNNReal (2 / (1 + r)) with hR
  have h_le_2290 : (R : ℝ) = 2 / (1 + r) := Real.coe_toNNReal _ (by positivity)
  have hR1 : 1 < (R : ℝ) := by rw [h_le_2290, lt_div_iff₀ (by linarith)]; linarith
  have hrR : r * R < 1 := by
    rw [h_le_2290, mul_div_assoc', div_lt_one (by linarith)]; linarith
  have h_loc_23220 : DifferentiableOn ℂ (fun z => h (r * z)) (closedBall 0 R) := by
    intro z hz
    have hz' : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      rw [mem_closedBall_zero_iff] at hz
      calc r * ‖z‖ ≤ r * R := by gcongr
        _ < 1 := hrR
    exact ((hd.differentiableAt (isOpen_ball.mem_nhds hz')).comp z
      ((differentiable_id.const_mul (r : ℂ)) z)).differentiableWithinAt
  have hps := h_loc_23220.hasFPowerSeriesOnBall (by exact_mod_cast (zero_lt_one.trans hR1))
  set ρ : NNReal := (1 + R) / 2 with hρ
  have h_le_7878 : (ρ : ENNReal) < R := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, hρ, NNReal.coe_div, NNReal.coe_add]
    push_cast; linarith
  have h_le_5827 : (1 : ℝ) < ρ := by
    rw [hρ, NNReal.coe_div, NNReal.coe_add]; push_cast; linarith
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 (hps.tendstoUniformlyOn h_le_7878) (ε / 2)
    (by positivity)).exists
  refine ⟨∑ k ∈ Finset.range N, C ((cauchyPowerSeries (fun z => h (r * z)) 0 R).coeff k) * X ^ k,
    fun z hz => ?_⟩
  have hzρ : z ∈ ball (0 : ℂ) ρ := by
    rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; linarith
  have h1 := hN z hzρ
  have h_ne_zero_640 : (r : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    rw [mem_closedBall_zero_iff] at hz; nlinarith [norm_nonneg z]
  have h2 := hunif z hz _ h_ne_zero_640 (by
    rw [dist_eq_norm, show z - (r : ℂ) * z = ((1 - r : ℝ) : ℂ) * z by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [mem_closedBall_zero_iff] at hz
    calc (1 - r) * ‖z‖ ≤ (1 - r) * 1 := by gcongr
      _ < δ := by rw [hr]; linarith)
  have heval : eval z (∑ k ∈ Finset.range N,
      C ((cauchyPowerSeries (fun z => h (r * z)) 0 R).coeff k) * X ^ k) =
      (cauchyPowerSeries (fun z => h (r * z)) 0 R).partialSum N z := by
    rw [eval_finsetSum, FormalMultilinearSeries.partialSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, eval_mul, eval_C, eval_pow, eval_X,
      mul_comm]
  rw [zero_add, dist_eq_norm] at h1
  rw [heval]
  rw [dist_eq_norm] at h2
  calc ‖h z - (cauchyPowerSeries (fun z => h (r * z)) 0 R).partialSum N z‖
      ≤ ‖h z - h (r * z)‖ + ‖h (r * z) - (cauchyPowerSeries (fun z => h (r * z)) 0 R).partialSum N z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := by ring

private abbrev unit_disc_subalgebra : Subalgebra ℂ C(closedBall (0 : ℂ) 1, ℂ) :=
  (polynomialFunctions (closedBall (0 : ℂ) 1)).topologicalClosure

private theorem complete_unit_disc_algebra : CompleteSpace unit_disc_subalgebra :=
  (Subalgebra.isClosed_topologicalClosure _).completeSpace_coe

attribute [local instance] complete_unit_disc_algebra

private lemma character_eq_evaluation (φ : WeakDual.characterSpace ℂ unit_disc_subalgebra) :
    ∃ w : closedBall (0 : ℂ) 1, ∀ a : unit_disc_subalgebra, φ a = (a : C(closedBall (0 : ℂ) 1, ℂ)) w := by
  set K := closedBall (0 : ℂ) 1
  have hmem : ∀ q : ℂ[X], q.toContinuousMapOn K ∈ unit_disc_subalgebra := fun q =>
    (polynomialFunctions K).le_topologicalClosure ⟨q, trivial, rfl⟩
  let coord : unit_disc_subalgebra := ⟨(X : ℂ[X]).toContinuousMapOn K, hmem X⟩
  have hbound : ∀ a : unit_disc_subalgebra, ‖φ a‖ ≤ ‖a‖ := by
    intro a
    have bounded_field_representation_one : ‖(1 : unit_disc_subalgebra)‖ ≤ 1 :=
      (ContinuousMap.norm_le (1 : C(K, ℂ)) zero_le_one).2 fun x => by simp
    calc ‖φ a‖ ≤ ‖a‖ * ‖(1 : unit_disc_subalgebra)‖ := AlgHom.norm_apply_le_self_mul_norm_one φ a
      _ ≤ ‖a‖ * 1 := by gcongr
      _ = ‖a‖ := mul_one _
  have hw : φ coord ∈ K := by
    rw [mem_closedBall, dist_zero_right]
    refine (hbound coord).trans ?_
    refine (ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_
    have hx : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    show ‖((X : ℂ[X]).toContinuousMapOn K) x‖ ≤ 1
    simpa using hx
  have exists_mvpolynomial_of_bivariate : ∀ q : ℂ[X], φ ⟨q.toContinuousMapOn K, hmem q⟩ = q.eval (φ coord) := by
    intro q
    have : (⟨q.toContinuousMapOn K, hmem q⟩ : unit_disc_subalgebra) = Polynomial.aeval coord q := by
      apply Subtype.ext
      ext x
      rw [Polynomial.aeval_subalgebra_coe, Polynomial.aeval_continuousMap_apply]
      simp [coord]
    rw [this, ← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]
  refine ⟨⟨φ coord, hw⟩, fun a => ?_⟩
  refine eq_of_forall_dist_le fun ε hε => ?_
  have ha : (a : C(K, ℂ)) ∈ closure (polynomialFunctions K : Set C(K, ℂ)) := a.2
  obtain ⟨b, ⟨q, -, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 ha (ε / 2) (by positivity)
  have h1 : ‖φ a - φ ⟨q.toContinuousMapOn K, hmem q⟩‖ ≤ ε / 2 := by
    rw [← map_sub]
    refine (hbound _).trans ?_
    rw [← dist_eq_norm]
    exact hb.le
  have h2 : ‖(q.toContinuousMapOn K) ⟨φ coord, hw⟩ - (a : C(K, ℂ)) ⟨φ coord, hw⟩‖ ≤ ε / 2 := by
    rw [← ContinuousMap.sub_apply]
    refine (ContinuousMap.norm_coe_le_norm _ _).trans ?_
    rw [← dist_eq_norm, dist_comm]
    exact hb.le
  rw [exists_mvpolynomial_of_bivariate] at h1
  rw [dist_eq_norm]
  have h3 : (q.toContinuousMapOn K) ⟨φ coord, hw⟩ = q.eval (φ coord) := rfl
  rw [h3] at h2
  calc ‖φ a - (a : C(K, ℂ)) ⟨φ coord, hw⟩‖
      ≤ ‖φ a - q.eval (φ coord)‖ + ‖q.eval (φ coord) - (a : C(K, ℂ)) ⟨φ coord, hw⟩‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring

private lemma exists_polynomial_corona_approximation {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ}
    (hc : ∀ i, ContinuousOn (fun z => f z i) (closedBall 0 1))
    (hd : ∀ i, DifferentiableOn ℂ (fun z => f z i) (ball 0 1))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) :
    ∃ q : ι → ℂ[X], ∀ z ∈ closedBall (0 : ℂ) 1, ‖(∑ i, (q i).eval z * f z i) - 1‖ < 1 / 2 := by
  classical
  set F : ι → C(closedBall (0 : ℂ) 1, ℂ) := fun i => ⟨fun z => f z i, (continuousOn_iff_continuous_domRestrict.1 (hc i))⟩ with h_loc_13165
  have h_loc_19663 : ∀ i (z : closedBall (0 : ℂ) 1), F i z = f z i := fun _ _ => rfl
  have hF : ∀ i, F i ∈ unit_disc_subalgebra := by
    intro i
    rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq⟩ := exists_polynomial_approx_on_unit_ball (hc i) (hd i) (half_pos hε)
    refine ⟨q.toContinuousMapOnAlgHom _, by rw [polynomialFunctions_coe]; exact ⟨q, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).2 fun z => ?_) (half_lt_self hε)
    simpa [h_loc_19663] using (hq z z.2).le
  set v : ι → unit_disc_subalgebra := fun i => ⟨F i, hF i⟩ with wed_100
  have htop : Ideal.span (Set.range v) = ⊤ := by
    by_contra eva_108
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ eva_108
    obtain ⟨w, hw⟩ := character_eq_evaluation M.toCharacterSpace
    apply h0 w w.2
    funext i
    have := M.toCharacterSpace_apply_eq_zero_of_mem (hIM (Ideal.subset_span ⟨i, rfl⟩))
    rw [hw] at this
    simpa [wed_100, h_loc_19663] using this
  have bounded_field_representation_one : (1 : unit_disc_subalgebra) ∈ Ideal.span (Set.range v) := by rw [htop]; exact Submodule.mem_top
  obtain ⟨c, h_le_1258⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 bounded_field_representation_one
  set S : ℝ := ∑ i, ‖F i‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  set δ : ℝ := 1 / (4 * (S + 1)) with hδ
  have prime_bound_le : 0 < δ := by positivity
  have h_loc_466 : ∀ i, ∃ q : ℂ[X], ‖(c i : C(closedBall (0 : ℂ) 1, ℂ)) - q.toContinuousMapOnAlgHom _‖ < δ := by
    intro i
    have hmem := (c i).2
    rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
    obtain ⟨p, hp, hdist⟩ := hmem δ prime_bound_le
    rw [polynomialFunctions_coe] at hp
    obtain ⟨q, rfl⟩ := hp
    exact ⟨q, by rwa [← dist_eq_norm]⟩
  choose q hq using h_loc_466
  refine ⟨q, fun z hz => ?_⟩
  have local_valuation_transfer_of_variable_family : ∑ i, (c i : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z, hz⟩ * f z i = 1 := by
    have := congrArg (fun a : unit_disc_subalgebra => (a : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z, hz⟩) h_le_1258
    simpa [wed_100, h_loc_19663] using this
  have hdiff : (∑ i, (q i).eval z * f z i) - 1 =
      ∑ i, ((q i).eval z - (c i : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z, hz⟩) * f z i := by
    rw [← local_valuation_transfer_of_variable_family, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  have h_loc_5629 : ∀ i, ‖((q i).eval z - (c i : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z, hz⟩) * f z i‖ ≤ δ * ‖F i‖ := by
    intro i
    rw [norm_mul]
    have h1 : ‖(q i).eval z - (c i : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z, hz⟩‖ ≤ δ := by
      have := ContinuousMap.norm_coe_le_norm
        ((c i : C(closedBall (0 : ℂ) 1, ℂ)) - (q i).toContinuousMapOnAlgHom _) ⟨z, hz⟩
      rw [norm_sub_rev]
      simpa using this.trans (hq i).le
    have h2 : ‖f z i‖ ≤ ‖F i‖ := ContinuousMap.norm_coe_le_norm (F i) ⟨z, hz⟩
    exact mul_le_mul h1 h2 (norm_nonneg _) prime_bound_le.le
  calc ‖∑ i, ((q i).eval z - (c i : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z, hz⟩) * f z i‖
      ≤ ∑ i, δ * ‖F i‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h_loc_5629 i)
    _ = δ * S := by rw [hS, Finset.mul_sum]
    _ < 1 / 2 := by
      rw [hδ, div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

theorem finite_differential_condition_holds : analytic_derivative_condition_93 := by
  intro ι _ f hf h0
  have hfi := meromorphic_at_cusp_apply hf
  obtain ⟨q, hq⟩ := exists_polynomial_corona_approximation (fun i => (hfi i).1) (fun i => (hfi i).2.1) h0
  have hsum : IsMeromorphicUnitAtCusp (fun z => ∑ i, (q i).eval z * f z i) :=
    meromorphic_at_cusp_sum_1 Finset.univ fun i => meromorphic_unit_at_cusp_mul (meromorphic_unit_at_cusp_eval (q i)) (hfi i)
  have hei_109 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖∑ i, (q i).eval z * f z i‖ := by
    intro z hz
    have h1 := norm_sub_norm_le (1 : ℂ) (∑ i, (q i).eval z * f z i)
    rw [norm_sub_rev] at h1
    have h2 := hq z hz
    simp only [norm_one] at h1
    linarith
  refine ⟨fun z i => (q i).eval z * (∑ j, (q j).eval z * f z j)⁻¹,
    meromorphic_unit_at_cusp_pi fun i => meromorphic_unit_at_cusp_mul (meromorphic_unit_at_cusp_eval (q i)) (meromorphic_at_cusp_inv hsum hei_109), ?_⟩
  intro z hz
  have eva_108 : (∑ j, (q j).eval z * f z j) ≠ 0 := by
    intro h; have := hei_109 z hz; rw [h, norm_zero] at this; norm_num at this
  simp only [dotProduct]
  calc ∑ i, (q i).eval z * (∑ j, (q j).eval z * f z j)⁻¹ * f z i
      = (∑ i, (q i).eval z * f z i) * (∑ j, (q j).eval z * f z j)⁻¹ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = 1 := mul_inv_cancel₀ eva_108

end w_arith.Hyperbolic_1
