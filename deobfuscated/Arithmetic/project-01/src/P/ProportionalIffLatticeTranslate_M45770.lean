import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.WeightedPullbackComp_M50311

namespace TupleClosureAxioms.H

open Matrix Complex Filter Topology ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω Ω' : Matrix ν ν ℂ}

theorem exists_smul_iff_cross_products_eq {ι : Type} {x y : ι → ℂ} (h : y ≠ 0) :
    (∃ c : ℂ, x = c • y) ↔ ∀ i j, x i * y j = x j * y i := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  refine ⟨fun ⟨c, e⟩ i j => by simp only [e, Pi.smul_apply, smul_eq_mul]; ring,
    fun e => ⟨x j / y j, funext fun i => ?_⟩⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, e]

section
variable {f : (ν → ℂ) → FiniteRelationWitnesses ν 2 → ℂ} (s : Adj_101 Ω') (hf : AnalyticOnNhd ℂ f Set.univ) (h₀ : ∀ z, f z ≠ 0)
  (h : ∀ z, ∃ (w : ν → ℂ) (c : ℂ), f z = c • weierstrass_root_parameters 2 Ω' w)
include s h₀

theorem proportional_iff_lattice_translate {z w w'} (a : ∃ c : ℂ, f z = c • weierstrass_root_parameters 2 Ω' w) :
    (∃ c : ℂ, f z = c • weierstrass_root_parameters 2 Ω' w') ↔ ∃ l, w = w' + eve_101 Ω' (exists_kernel_vector_or_bounded_multiplier l) := by
  obtain ⟨c, e⟩ := a
  have c0 : c ≠ 0 := fun k => h₀ z (by rw [e, k, zero_smul])
  rw [← weighted_pullback_self_iff s, e]
  exact ⟨fun ⟨d, k⟩ => ⟨c⁻¹ * d, by rw [mul_smul, ← k, inv_smul_smul₀ c0]⟩,
    fun ⟨d, k⟩ => ⟨c * d, by rw [k, mul_smul]⟩⟩

include hf h

theorem eventually_exists_weierstrass_lift {z₀ w₀} (a : ∃ c : ℂ, f z₀ = c • weierstrass_root_parameters 2 Ω' w₀) {N} (hN : N ∈ 𝓝 w₀) :
    ∀ᶠ z in 𝓝 z₀, ∃ w ∈ N, ∃ c : ℂ, f z = c • weierstrass_root_parameters 2 Ω' w := by
  obtain ⟨K, k₁, k₂⟩ := exists_compact_period_representatives s
  have c₁ := continuousOn_univ.1 hf.continuousOn
  have c₂ := continuousOn_univ.1 (analytic_weierstrass_parameters s).continuousOn
  have o : IsOpen (⋃ l, (· - eve_101 Ω' (exists_kernel_vector_or_bounded_multiplier l)) ⁻¹' interior N) :=
    isOpen_iUnion fun l => isOpen_interior.preimage (by fun_prop)
  filter_upwards [(k₁.diff o).eventually_forall_of_forall_eventually (x₀ := z₀)
    (P := fun z w => ¬ ∃ c : ℂ, f z = c • weierstrass_root_parameters 2 Ω' w) fun w hw => by
      have : ¬ ∃ c : ℂ, f z₀ = c • weierstrass_root_parameters 2 Ω' w := fun b => by
        obtain ⟨l, e⟩ := (proportional_iff_lattice_translate s h₀ b).1 a
        exact hw.2 (Set.mem_iUnion.2 ⟨l, by simpa [e] using mem_interior_iff_mem_nhds.2 hN⟩)
      simp only [exists_smul_iff_cross_products_eq (weierstrass_parameter_ne_zero s _), not_forall] at this ⊢
      obtain ⟨i, j, e⟩ := this
      exact ((isOpen_ne_fun (f := fun p : (ν → ℂ) × (ν → ℂ) => f p.1 i * weierstrass_root_parameters 2 Ω' p.2 j)
        (g := fun p => f p.1 j * weierstrass_root_parameters 2 Ω' p.2 i) (by fun_prop) (by fun_prop)).eventually_mem
          (x := (z₀, w)) e).mono fun p k => ⟨i, j, k⟩] with z hz
  obtain ⟨w, b⟩ := h z
  obtain ⟨x, m, l, e⟩ := k₂ w
  have b' := (proportional_iff_lattice_translate s h₀ b).2 ⟨l, e⟩
  obtain ⟨l', e'⟩ := Set.mem_iUnion.1 (not_not.1 fun n => hz x ⟨m, n⟩ b')
  exact ⟨_, interior_subset e', (proportional_iff_lattice_translate s h₀ b').2 ⟨l', (sub_add_cancel _ _).symm⟩⟩

theorem exists_local_weierstrass_parameter (z₀) : ∃ φ : (ν → ℂ) → ν → ℂ, AnalyticAt ℂ φ z₀ ∧
    ∀ᶠ z in 𝓝 z₀, ∃ c : ℂ, f z = c • weierstrass_root_parameters 2 Ω' (φ z) := by
  obtain ⟨w₀, a⟩ := h z₀
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (weierstrass_parameter_ne_zero s w₀)
  have n : ∀ {z w}, (∃ c : ℂ, f z = c • weierstrass_root_parameters 2 Ω' w) → weierstrass_root_parameters 2 Ω' w j ≠ 0 →
      f z j ≠ 0 ∧ (f z j)⁻¹ • f z = (weierstrass_root_parameters 2 Ω' w j)⁻¹ • weierstrass_root_parameters 2 Ω' w := fun {z w} ⟨c, e⟩ k => by
    have c0 : c ≠ 0 := fun k => h₀ z (by rw [e, k, zero_smul])
    rw [e, Pi.smul_apply, smul_eq_mul, smul_smul, _root_.mul_inv_rev, inv_mul_cancel_right₀ c0]
    exact ⟨mul_ne_zero c0 k, rfl⟩
  have g₀ := analytic_weierstrass_parameters s w₀ trivial
  have g₁ := (analyticAt_pi_iff.1 g₀ j).fun_inv hj
  have g₂ := g₁.fun_smul g₀
  obtain ⟨π, hπ⟩ := (fderiv ℂ (fun w => (weierstrass_root_parameters 2 Ω' w j)⁻¹ • weierstrass_root_parameters 2 Ω' w) w₀).toLinearMap
    |>.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun t e => by
      rw [ContinuousLinearMap.coe_coe, fderiv_fun_smul g₁.differentiableAt g₀.differentiableAt,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, add_eq_zero_iff_eq_neg, inv_smul_eq_iff₀ hj,
        ← neg_smul, smul_smul] at e
      exact s.translation_eq_zero_of_root_scaling e)
  let p := LinearMap.toContinuousLinearMap π
  have g₃ : ContDiffAt ℂ ⊤ (fun w => p ((weierstrass_root_parameters 2 Ω' w j)⁻¹ • weierstrass_root_parameters 2 Ω' w)) w₀ :=
    ((p.analyticAt _).fun_comp g₂).contDiffAt
  have g₄ : HasFDerivAt (fun w => p ((weierstrass_root_parameters 2 Ω' w j)⁻¹ • weierstrass_root_parameters 2 Ω' w))
      (ContinuousLinearEquiv.refl ℂ (ν → ℂ) : (ν → ℂ) →L[ℂ] ν → ℂ) w₀ := by
    exact (p.hasFDerivAt.comp w₀ g₂.differentiableAt.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun t => LinearMap.congr_fun hπ t)
  have f₀ := hf z₀ trivial
  refine ⟨fun z => g₃.localInverse g₄ (by simp) (p ((f z j)⁻¹ • f z)), ?_, ?_⟩
  · refine AnalyticAt.fun_comp (g := g₃.localInverse g₄ (by simp)) ?_ ((p.analyticAt _).fun_comp
      (((analyticAt_pi_iff.1 f₀ j).fun_inv (n a hj).1).fun_smul f₀))
    rw [(n a hj).2]
    exact (g₃.to_localInverse g₄ (by simp)).analyticAt
  filter_upwards [eventually_exists_weierstrass_lift s hf h₀ h a (((g₃.hasStrictFDerivAt' g₄ (by simp)).eventually_left_inverse).and
    ((analyticAt_pi_iff.1 g₀ j).continuousAt.eventually_ne hj))] with z ⟨w, ⟨b₁, b₂⟩, b⟩
  rw [(n b b₂).2]
  exact (show g₃.localInverse g₄ (by simp) _ = w from b₁).symm ▸ b

omit hf h in
theorem fderiv_eq_of_projective_agreement {φ ψ : (ν → ℂ) → ν → ℂ} {z₀} (a : AnalyticAt ℂ φ z₀) (b : AnalyticAt ℂ ψ z₀)
    (a' : ∀ᶠ z in 𝓝 z₀, ∃ c : ℂ, f z = c • weierstrass_root_parameters 2 Ω' (φ z))
    (b' : ∀ᶠ z in 𝓝 z₀, ∃ c : ℂ, f z = c • weierstrass_root_parameters 2 Ω' (ψ z)) : fderiv ℂ φ z₀ = fderiv ℂ ψ z₀ := by
  obtain ⟨P, hP⟩ := s.exists_continuous_linear_equiv_uniformization
  have c : ContinuousAt (fun z => P.symm (φ z - ψ z)) z₀ :=
    P.symm.continuous.continuousAt.comp (a.continuousAt.sub b.continuousAt)
  have k := (a'.and b').mono fun z k => ((proportional_iff_lattice_translate s h₀ k.1).1 k.2).imp fun l e =>
    (show P.symm (φ z - ψ z) = exists_kernel_vector_or_bounded_multiplier l by rw [e, add_sub_cancel_left, ← hP, P.symm_apply_apply])
  obtain ⟨l₀, e₀⟩ := k.self_of_nhds
  rw [← fderiv_add_const (f := ψ) (φ z₀ - ψ z₀)]
  refine EventuallyEq.fderiv_eq ?_
  filter_upwards [k, Metric.tendsto_nhds.1 c 1 one_pos] with z ⟨l, e⟩ d
  rw [e, e₀, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff one_pos, dist_pi_lt_iff one_pos] at d
  have q : ∀ x y : ℤ, dist (x : ℝ) y < 1 → x = y := fun x y k =>
    not_not.1 fun n => (Int.pairwise_one_le_dist n).not_gt k
  obtain rfl : l = l₀ := Prod.ext (funext fun i => q _ _ (d.1 i)) (funext fun i => q _ _ (d.2 i))
  rw [← P.symm.injective (e.trans e₀.symm), add_sub_cancel]

end

theorem exists_projective_linear_transform (s : Adj_101 Ω) (s' : Adj_101 Ω')
    (h : ∀ z, ∃ (w : ν → ℂ) (c : ℂ), weierstrass_root_parameters 2 Ω z = c • weierstrass_root_parameters 2 Ω' w)
    (h₀ : ∃ c : ℂ, weierstrass_root_parameters 2 Ω 0 = c • weierstrass_root_parameters 2 Ω' 0) :
    ∃ u : (ν → ℂ) →L[ℂ] ν → ℂ, ∀ z, ∃ c : ℂ, weierstrass_root_parameters 2 Ω z = c • weierstrass_root_parameters 2 Ω' (u z) := by
  choose φ a₁ a₂ using exists_local_weierstrass_parameter s' (analytic_weierstrass_parameters s) (weierstrass_parameter_ne_zero s) h
  have e : ∀ z₀, (fun z => fderiv ℂ (φ z) z) =ᶠ[𝓝 z₀] fderiv ℂ (φ z₀) := fun z₀ => by
    filter_upwards [(a₁ z₀).eventually_analyticAt, (a₂ z₀).eventually_nhds] with z p q
    exact fderiv_eq_of_projective_agreement s' (weierstrass_parameter_ne_zero s) (a₁ z) p (a₂ z) q
  have d : Differentiable ℂ fun z => fderiv ℂ (φ z) z := fun z =>
    (a₁ z).fderiv.differentiableAt.congr_of_eventuallyEq (e z)
  obtain ⟨K, k₁, k₂⟩ := exists_compact_period_representatives s
  have c := d.apply_eq_apply_of_bounded ((k₁.image d.continuous).isBounded.subset (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, m, l, rfl⟩ := k₂ z
    refine ⟨x, m, (fderiv_eq_of_projective_agreement s' (weierstrass_parameter_ne_zero s) (a₁ x) (ψ := fun y => φ (x + eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l)) (y + eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l)))
      (AnalyticAt.fun_comp (a₁ _) (by fun_prop)) (a₂ x) ?_).trans (fderiv_comp_add_right _)⟩
    refine (((continuous_add_const (eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l))).tendsto x).eventually (a₂ _)).mono fun y ⟨c, p⟩ => ?_
    obtain ⟨c', q⟩ := (weighted_pullback_self_iff s (z := y) (w := y + eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l))).2 ⟨-l, by
      rw [add_assoc, ← scale_estimate_add, ← weierstrass_p_add, add_neg_cancel, lattice_embedding_zero]
      simp [eve_101, AnalyticDifferentials.valuation_estimate_zero]⟩
    exact ⟨c' * c, by rw [q, p, mul_smul]⟩))
  refine ⟨fderiv ℂ (φ 0) 0, fun z => (exists_smul_iff_cross_products_eq (weierstrass_parameter_ne_zero s' _)).2 fun i j => ?_⟩
  generalize hu : fderiv ℂ (φ 0) 0 = u
  have ana_103 : ∀ i j, AnalyticOnNhd ℂ (fun z => weierstrass_root_parameters 2 Ω z i * weierstrass_root_parameters 2 Ω' (u z) j) Set.univ :=
    fun i j z _ => (analyticAt_pi_iff.1 (analytic_weierstrass_parameters s z trivial) i).mul
      ((analyticAt_pi_iff.1 (analytic_weierstrass_parameters s' _ trivial) j).fun_comp (u.analyticAt z))
  refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq (ana_103 i j) (ana_103 j i) (z₀ := 0) ?_) z
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := Metric.eventually_nhds_iff_ball.1
    (((a₁ 0).eventually_analyticAt.and (e 0)).and (a₂ 0))
  obtain ⟨l, hl⟩ := (proportional_iff_lattice_translate s' (weierstrass_parameter_ne_zero s) (a₂ 0).self_of_nhds).1 h₀
  filter_upwards [Metric.ball_mem_nhds 0 tendsto_inv_pow_at_top_zero] with y hy
  refine (exists_smul_iff_cross_products_eq (weierstrass_parameter_ne_zero s' _)).1 ((proportional_iff_lattice_translate s' (weierstrass_parameter_ne_zero s) (hr y hy).2).2 ⟨l, ?_⟩) i j
  have := (convex_ball (0 : ν → ℂ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (f := fun y => φ 0 y - u y) (fun x m => ((hr x m).1.1.differentiableAt.sub
      u.differentiableAt).differentiableWithinAt) (fun x m => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball m, fderiv_fun_sub
          (hr x m).1.1.differentiableAt u.differentiableAt, u.fderiv, ← (hr x m).1.2, sub_eq_zero,
          ← hu]
        exact c x 0) hy (Metric.mem_ball_self tendsto_inv_pow_at_top_zero)
  rw [map_zero, sub_zero, hl, zero_add] at this
  exact eq_add_of_sub_eq' this

theorem period_translation_identity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E → ℂ} (c : Continuous x)
    (n : ∀ a, x a ≠ 0) {β : E → E → ℂ} (b₀ : ∀ l, Continuous (β · l))
    (b₁ : ∀ a b l, β (a + b) l = β a l + β b l) {l l' : E}
    (h : ∀ a, x (a + l) = exp (β a l) * x a) (h' : ∀ a, x (a + l') = exp (β a l') * x a) :
    β l l' = β l' l := by
  obtain ⟨L, ⟨-, e⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨x, c⟩
    (a₀ := 0) (exp_log (n 0)) n
  have e' : ∀ a, exp (L a) = x a := congrFun e
  have k : ∀ l, (∀ a, x (a + l) = exp (β a l) * x a) → ∀ a b,
      L (a + l) - β a l - L a = L (b + l) - β b l - L b := fun l h a b => by
    have := b₀ l
    refine isPreconnected_univ.constant_of_mapsTo
      (T := (AddSubgroup.zmultiples (2 * Real.pi * I : ℂ) : Set ℂ)) ⟨NormedSpace.discreteTopology_zmultiples _⟩
      (f := fun a => L (a + l) - β a l - L a) (by fun_prop) (fun a _ => ?_) trivial trivial
    obtain ⟨k, hk⟩ := exp_eq_one_iff.1 (show exp (L (a + l) - β a l - L a) = 1 by
      rw [exp_sub, exp_sub, e', e', h, mul_div_cancel_left₀ _ (exp_ne_zero _), div_self (n a)])
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, (zsmul_eq_mul _ _).trans hk.symm⟩
  have p := k l h 0 l'
  have q := k l' h' 0 l
  have z : ∀ l, β 0 l = 0 := fun l => by simpa using b₁ 0 0 l
  rw [zero_add, z, add_comm l'] at p
  rw [zero_add, z] at q
  linear_combination q - p

end TupleClosureAxioms.H
