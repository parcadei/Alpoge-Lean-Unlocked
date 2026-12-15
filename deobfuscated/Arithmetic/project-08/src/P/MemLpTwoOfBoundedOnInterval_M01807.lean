module
public import P.PlaneMeasureExponentialIntegrable_M78890
public import P.GaussianEvenMoment_M11322

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.ValuationIntegralityCriterion

theorem integral_sq_centered_gaussian (v : ℝ≥0) : ∫ t, t ^ 2 ∂gaussianReal 0 v = v := by
  have var := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at var
  simpa using var

theorem gaussian_eq_map_mul_standard (σ : ℝ) : gaussianReal 0 (σ ^ 2).toNNReal = (gaussianReal 0 1).map (σ * ·) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg σ))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section One
variable {X : Ω → ℝ} {v : ℝ≥0} (hX : Measurable X) (h : μ.map X = gaussianReal 0 v)
include hX h

theorem mem_lp_two_of_bounded_on_interval : MemLp X 2 μ := by
  have := memLp_id_gaussianReal (μ := 0) (v := v) 2
  rw [← h] at this
  exact this.comp_of_map hX.aemeasurable

theorem integral_sq_tail_formula : ∫ ω, X ω ^ 2 ∂μ = v := by
  rw [← integral_sq_centered_gaussian, ← h, integral_map hX.aemeasurable (by fun_prop)]

theorem integrable_exp_mul_1 (t : ℝ) : Integrable (fun ω => Real.exp (t * X ω)) μ := by
  have := integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
  rw [← h] at this
  exact this.comp_measurable hX

theorem gaussian_integral_exp : ∫ ω, Real.exp (X ω) ∂μ = Real.exp ((∫ ω, X ω ^ 2 ∂μ) / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) 1
  rw [← h, mgf_id_map hX.aemeasurable] at this
  simpa [mgf, integral_sq_tail_formula hX h] using this

end One

theorem integral_sq_linear_combination {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (h : ∀ i, MemLp (X i) 2 μ) (c : ι → ℝ) :
    ∫ ω, (∑ i, c i * X i ω) ^ 2 ∂μ = ∑ i, ∑ k, c i * c k * ∫ ω, X i ω * X k ω ∂μ := by
  have int : ∀ i k, Integrable (fun ω => c i * c k * (X i ω * X k ω)) μ :=
    fun i k => ((h i).integrable_mul (h k)).const_mul _
  simp only [← integral_const_mul]
  simp only [← integral_finsetSum _ fun k _ => int _ k]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => int i k]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem linear_combination_gaussian (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (h : ∀ a b : ℝ≥0, ∃ v : ℝ≥0, ν.map (fun p => (a : ℝ) * p.1 + b * p.2) = gaussianReal 0 v) (s t : ℝ) :
    ∃ v : ℝ≥0, ν.map (fun p => s * p.1 + t * p.2) = gaussianReal 0 v := by
  obtain ⟨v₁, fst⟩ := h 1 0
  obtain ⟨v₂, snd⟩ := h 0 1
  simp only [NNReal.coe_one, NNReal.coe_zero, one_mul, zero_mul, add_zero, zero_add] at fst snd
  have all : plane_measure_condition ν :=
    joint_exp_integrable_of_marginals (integrable_exp_mul_1 measurable_fst fst) (integrable_exp_mul_1 measurable_snd snd)
  have m₁ := mem_lp_two_of_bounded_on_interval measurable_fst fst
  have m₂ := mem_lp_two_of_bounded_on_interval measurable_snd snd
  set Q : ℝ → ℝ → ℝ := fun s t => ∫ p, (s * p.1 + t * p.2) ^ 2 ∂ν with hQ
  have form : ∀ s t, Q s t = s ^ 2 * v₁ + 2 * s * t * ∫ p, p.1 * p.2 ∂ν + t ^ 2 * v₂ := fun s t => by
    have i₁ := m₁.integrable_sq.const_mul (s ^ 2)
    have i₂ : Integrable (fun p : ℝ × ℝ => 2 * s * t * (p.1 * p.2)) ν := (m₁.integrable_mul m₂).const_mul _
    have i₁₂ : Integrable (fun p : ℝ × ℝ => s ^ 2 * p.1 ^ 2 + 2 * s * t * (p.1 * p.2)) ν := i₁.add i₂
    have i₃ := m₂.integrable_sq.const_mul (t ^ 2)
    rw [← integral_sq_tail_formula measurable_fst fst, ← integral_sq_tail_formula measurable_snd snd, ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂, ← integral_add i₁₂ i₃]
    exact integral_congr_ae (.of_forall fun p => by ring)
  have binary_polynomial_support_transform : ∀ s > 0, ∀ t > 0, measure_transform ν s t = Real.exp (Q s t / 2) := fun s hs t ht => by
    obtain ⟨v, wed_100⟩ := h ⟨s, hs.le⟩ ⟨t, ht.le⟩
    exact gaussian_integral_exp (by fun_prop) wed_100
  have number_field_intermediate_property_3 : ∀ s t, measure_transform ν s t = Real.exp (Q s t / 2) := fun s t => by
    have mab_100 : ∀ u : ℝ, ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < 1 + τ * u := fun u =>
      (by fun_prop : Continuous fun τ : ℝ => 1 + τ * u).continuousAt.eventually (lt_mem_nhds (by simp))
    have ana_103 : AnalyticOnNhd ℝ (fun τ => Real.exp (Q (1 + τ * (s - 1)) (1 + τ * (t - 1)) / 2)) Set.univ := by
      simp only [form]
      intro τ _
      fun_prop
    have eq := (all.analytic_on_measure_transform_line (s - 1) (t - 1)).eq_of_eventuallyEq ana_103 (z₀ := 0)
      (((mab_100 (s - 1)).and (mab_100 (t - 1))).mono fun τ hτ => binary_polynomial_support_transform _ hτ.1 _ hτ.2)
    simpa using congrFun eq 1
  have line : ∀ (τ : ℝ) (p : ℝ × ℝ), τ * (s * p.1 + t * p.2) = τ * s * p.1 + τ * t * p.2 := fun τ p => by ring
  have nonneg : 0 ≤ Q s t := integral_nonneg fun _ => sq_nonneg _
  refine ⟨(Q s t).toNNReal, ?_⟩
  rw [← Measure.map_id (μ := gaussianReal 0 _)]
  refine integral_transform_comparison (by fun_prop) measurable_id (fun τ => by simpa only [line] using all _ _) ?_
  funext τ
  rw [mgf_id_gaussianReal, mgf]
  simp only [line]
  refine (number_field_intermediate_property_3 _ _).trans (congrArg Real.exp ?_)
  rw [Real.coe_toNNReal _ nonneg, form, form]
  ring

variable [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
  (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun ω => ∑ i, (a i : ℝ) * X i ω) = gaussianReal 0 v)
include hX h

theorem exists_valuation_extension_of_independent (c : ι → ℝ) : ∃ v : ℝ≥0, μ.map (fun ω => ∑ i, c i * X i ω) = gaussianReal 0 v := by
  let pair : Ω → ℝ × ℝ := fun ω => (∑ i, ((c i).toNNReal : ℝ) * X i ω, ∑ i, ((-c i).toNNReal : ℝ) * X i ω)
  have mea_102 : Measurable pair := by fun_prop
  have cone : ∀ a b : ℝ≥0, ∃ v : ℝ≥0,
      (μ.map pair).map (fun p => (a : ℝ) * p.1 + b * p.2) = gaussianReal 0 v := fun a b => by
    refine (h fun i => a * (c i).toNNReal + b * (-c i).toNNReal).imp fun v wed_100 => ?_
    rw [← wed_100, Measure.map_map (by fun_prop) mea_102]
    congr 1
    funext ω
    simp only [pair, Function.comp, Finset.mul_sum, ← Finset.sum_add_distrib, NNReal.coe_add, NNReal.coe_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine (linear_combination_gaussian (μ.map pair) cone 1 (-1)).imp fun v wed_100 => ?_
  rw [← wed_100, Measure.map_map (by fun_prop) mea_102]
  congr 1
  funext ω
  simp only [pair, Function.comp, Finset.mul_sum, ← Finset.sum_add_distrib, Real.coe_toNNReal']
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← max_zero_sub_max_neg_zero_eq_self (c i)]
  ring

theorem gaussian_linear_combination_law (c : ι → ℝ) : μ.map (fun ω => ∑ i, c i * X i ω) =
    gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ ω, X i ω * X k ω ∂μ).toNNReal := by
  classical
  have sq : ∀ i, MemLp (X i) 2 μ := fun i => by
    obtain ⟨v, wed_100⟩ := exists_valuation_extension_of_independent hX h (Pi.single i 1)
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at wed_100
    exact mem_lp_two_of_bounded_on_interval (hX i) wed_100
  obtain ⟨v, wed_100⟩ := exists_valuation_extension_of_independent hX h c
  rw [← integral_sq_linear_combination sq, integral_sq_tail_formula (by fun_prop) wed_100, Real.toNNReal_coe, wed_100]

end Ari_102.Pri_101.ValuationIntegralityCriterion
