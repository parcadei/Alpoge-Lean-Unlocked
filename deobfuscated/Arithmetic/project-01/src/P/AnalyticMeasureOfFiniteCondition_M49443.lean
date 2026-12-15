import P.ExistsUniformAdjointResidualBound_M47487
import P.ExistsFixedTripotentOfIdempotent_M86614

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem analytic_measure_of_finite_condition : differential_continuity_condition_3 → smooth_family_condition_1 → adjoint_bound_differential_continuity_condition := by
  intro hD hA
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨κ, h1, h2, h3, h4, h5⟩ := integral_polynomial_hypothesis.exists_smooth_cutoff_ball n
    exact ⟨κ, ⟨isCompact_closedBall _ _, h1, h2⟩, h3, h4, h5⟩
  intro n V _ _ _ G κ hκ
  haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
  have dot_product_ad_eq : Continuous κ := hκ.test.2.1.continuous
  have com_109 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0 := hκ.test.2.2
  have ev : ∀ z, κ (-z) = κ z := fun z => by
    have h := hκ.eventually_exists_algebraic_model (-1) z (by simp)
    rwa [neg_one_smul] at h
  obtain ⟨Φ, hΦ⟩ := integral_polynomial_hypothesis.real_linear_wirtinger_decomposition G.a G.b
  obtain ⟨ι, hι⟩ := integral_polynomial_hypothesis.exists_real_restriction_family G.i
  obtain ⟨B, hB⟩ := integral_polynomial_hypothesis.exists_pow_bound_entries G.q
  have hd : ∀ (f : E n → V) (y : E n), G.deriv_adjoint_exponential f y = Φ (fderiv ℝ f y) := fun f y => (hΦ (fderiv ℝ f y)).symm
  refine ⟨‖ι‖, fun ε hε K f hf => ?_⟩
  have hh : ∀ g : E n → V, Continuous g →
      G.hom κ ε g = fun y => ∫ p, (κ p.1 • -ι p.1) (g (y - p.2 • p.1)) ∂integral_polynomial_hypothesis.exists_fixed_tripotent_of_idempotent n ε := by
    intro g hg
    funext y
    rw [← integral_polynomial_hypothesis.neg_iterated_integral_identity dot_product_ad_eq com_109 hε.le ι hg y]
    simp only [ExteriorOperatorData.hom, hι]
  have hfc : Continuous f := hf.2.1.continuous
  have m1 : Measurable fun z : E n => ε • z := (continuous_const_smul ε).measurable
  have dot_product_singleton_words : Measurable fun p : E n × ℝ => p.2 • p.1 := (continuous_snd.smul continuous_fst).measurable
  have A1 := hA n V V (E n) volume (fun z => ε • z) K f m1 hf
  have A2 := hA n V V (E n × ℝ) (integral_polynomial_hypothesis.exists_fixed_tripotent_of_idempotent n ε) (fun p => p.2 • p.1) K f dot_product_singleton_words hf
  have ci : Continuous fun p : E n × ℝ => -ι p.1 := (ι.continuous.comp continuous_fst).neg
  obtain ⟨t1, d1⟩ := A1.2 (fun z => κ z • ContinuousLinearMap.id ℝ V) ε
    (integral_polynomial_hypothesis.integrable_smul_continuous dot_product_ad_eq com_109 (g := fun _ => ContinuousLinearMap.id ℝ V) continuous_const)
    (Eventually.of_forall fun z h => integral_polynomial_hypothesis.norm_smul_le_of_kernel_ne_zero com_109 hε.le le_rfl h)
  obtain ⟨t2, d2⟩ := A2.2 (fun p => κ p.1 • -ι p.1) ε (integral_polynomial_hypothesis.integrable_kernel_smul dot_product_ad_eq com_109 ε ci) (integral_polynomial_hypothesis.ae_smul_norm_le_of_kernel_ne_zero com_109 ε fun p => -ι p.1)
  have h_loc_9356 : supported_on (cthickening ε K) (mollify_at κ ε f) := t1
  have h_loc_7169 : ∀ y X, fderiv ℝ (mollify_at κ ε f) y X = ∫ z, κ z • fderiv ℝ f (y - ε • z) X := d1
  have total_degree_aeval_le_sq : supported_on K (G.deriv_adjoint_exponential f) := by
    refine ⟨hf.1, contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_⟩
    · have h := hD n V G f y hf.2.1.contDiffAt
      exact h.1.add h.2.1
    · have h : f =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hf.1.isClosed.isOpen_compl.mem_nhds hy] with w hw using hf.2.2 w hw
      rw [hd, h.fderiv_eq]
      simp
  have operator_relations_of_anticommutation : ∀ w X, ι X (Φ (fderiv ℝ f w)) + Φ (ι X ∘L fderiv ℝ f w) = fderiv ℝ f w X := by
    intro w X
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hD n V G f w hf.2.1.contDiffAt
    have h1 : (fun z => G.i X (f z)) = ι X ∘ f := funext fun z => (hι X (f z)).symm
    have h2 := ((ι X).hasFDerivAt.comp w (hf.2.1.differentiable (by simp) w).hasFDerivAt).fderiv
    have h3 := h X
    rw [hd, hd, h1, h2, ← hι] at h3
    exact h3
  refine ⟨h_loc_9356, by rw [hh f hfc]; exact t2, ?_, ?_, total_degree_aeval_le_sq, ?_, ?_, fun K' f' c hf' => ⟨?_, ?_, ?_⟩⟩
  · have integrable_fderiv_smul : Integrable κ := dot_product_ad_eq.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 1) com_109)
    have h := A1.1 κ (mollify_at κ ε f) integrable_fderiv_smul hκ.nonneg h_loc_9356.2.1.continuous
      fun y => integral_polynomial_hypothesis.norm_kernel_integral_le hκ.nonneg fun z => f (y - ε • z)
    rwa [hκ.mass, one_mul] at h
  · have h := A2.1 (fun p => κ p.1 • ‖ι‖) _ (integral_polynomial_hypothesis.integrable_kernel_smul dot_product_ad_eq com_109 ε (g := fun _ => ‖ι‖) continuous_const)
      (fun p => mul_nonneg (hκ.nonneg p.1) (norm_nonneg ι)) t2.2.1.continuous
      fun y => integral_polynomial_hypothesis.norm_integral_kernel_le dot_product_ad_eq com_109 hκ.nonneg ε ι hfc y
    rw [integral_polynomial_hypothesis.integral_kernel_constant dot_product_ad_eq com_109 hκ.mass hε.le] at h
    rw [hh f hfc]
    exact h
  · funext y
    rw [hd, integral_polynomial_hypothesis.smooth_second_derivative dot_product_ad_eq com_109 ε Φ hf.2.1 y (h_loc_7169 y)]
    simp only [mollify_at, hd]
  · funext y
    rw [hh f hfc, hh _ total_degree_aeval_le_sq.2.1.continuous, Pi.add_apply, Pi.sub_apply]
    simp only [hd]
    exact integral_polynomial_hypothesis.kernel_integral_derivative_identity dot_product_ad_eq com_109 hκ.mass hε.le ι Φ hf.2.1 operator_relations_of_anticommutation y (d2 y)
  · have h_cont_25 : Continuous f' := hf'.2.1.continuous
    funext y
    have ist_101 := integral_polynomial_hypothesis.integrable_smul_continuous dot_product_ad_eq com_109 (g := fun z => c • f (y - ε • z)) (by fun_prop)
    have ite_101 := integral_polynomial_hypothesis.integrable_smul_continuous dot_product_ad_eq com_109 (g := fun z => f' (y - ε • z)) (by fun_prop)
    simp only [mollify_at, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [integral_add ist_101 ite_101, ← integral_smul]
    simp only [smul_comm c (κ _)]
  · have h_cont_25 : Continuous f' := hf'.2.1.continuous
    have hc : Continuous (c • f) := hfc.const_smul c
    rw [hh _ (hc.add h_cont_25), hh f hfc, hh f' h_cont_25]
    funext y
    have ist_101 := integral_polynomial_hypothesis.integrable_continuous_kernel dot_product_ad_eq com_109 ε ι hc y
    have ite_101 := integral_polynomial_hypothesis.integrable_continuous_kernel dot_product_ad_eq com_109 ε ι h_cont_25 y
    have e : ∀ (p : E n × ℝ) (v : V), (κ p.1 • -ι p.1) (c • v) = c • (κ p.1 • -ι p.1) v := by
      intro p v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, hι, map_smul, smul_neg,
        smul_comm c (κ _)]
    simp only [Pi.add_apply, map_add]
    rw [integral_add ist_101 ite_101]
    simp only [Pi.smul_apply, e, integral_smul]
  · simp only [mollify_at, ← hB]
    exact integral_polynomial_hypothesis.compact_kernel_bilinear_estimate dot_product_ad_eq com_109 ev ε B hf.1 hf'.1 hfc hf'.2.1.continuous hf.2.2 hf'.2.2

end ProjectiveVarieties_1.centralizes_rational_vector
