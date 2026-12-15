module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102

theorem le_measure_closed_ray (μ : Measure ℝ) [IsFiniteMeasure μ] {t c : ℝ}
    (h : ∀ c' < c, t ≤ μ.real (Ici c')) : t ≤ μ.real (Ici c) := by
  obtain ⟨u, mono, lt, lim⟩ := exists_seq_strictMono_tendsto c
  have inter : ⋂ n, Ici (u n) = Ici c := by
    ext x
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun hx => le_of_tendsto' lim hx, fun hx n => (lt n).le.trans hx⟩
  have conv := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => Ici (u n))
    (fun _ => measurableSet_Ici.nullMeasurableSet) (fun _ _ hmn => Ici_subset_Ici.2 (mono.monotone hmn))
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at conv
  exact ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp conv) fun n => h _ (lt n)

theorem measure_eq_of_tail_comparison {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ c c', c < c' → μ.real (Ici c') ≤ ν.real (Ici c))
    (h' : ∀ c c', c < c' → ν.real (Ici c') ≤ μ.real (Ici c)) : μ = ν :=
  Measure.ext_of_Ici _ _ fun c => (measureReal_eq_measureReal_iff).1 <| le_antisymm
    (le_measure_closed_ray ν fun c' hc => h c' c hc) (le_measure_closed_ray μ fun c' hc => h' c' c hc)

theorem integral_transform_comparison {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ'] {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (int : ∀ t, Integrable (fun ω => Real.exp (t * X ω)) μ) (h : mgf X μ = mgf Y μ') : μ.map X = μ'.map Y := by
  have all : integrableExpSet X μ = univ := eq_univ_of_forall int
  refine Measure.ext_of_complexMGF_eq hX.aemeasurable hY.aemeasurable (funext fun z => ?_)
  exact eqOn_complexMGF_of_mgf h (by simp [all])

def measure_transform (ν : Measure (ℝ × ℝ)) (s t : ℝ) : ℝ := ∫ p, Real.exp (s * p.1 + t * p.2) ∂ν

def plane_measure_condition (ν : Measure (ℝ × ℝ)) : Prop := ∀ s t : ℝ, Integrable (fun p : ℝ × ℝ => Real.exp (s * p.1 + t * p.2)) ν

theorem joint_exp_integrable_of_marginals {ν : Measure (ℝ × ℝ)} (h₁ : ∀ s, Integrable (fun p : ℝ × ℝ => Real.exp (s * p.1)) ν)
    (h₂ : ∀ t, Integrable (fun p : ℝ × ℝ => Real.exp (t * p.2)) ν) : plane_measure_condition ν := fun s t => by
  refine ((h₁ (2 * s)).add (h₂ (2 * t))).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
  rcases le_total (s * p.1) (t * p.2) with hp | hp
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith))
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le

theorem plane_measure_condition.analytic_on_measure_transform_line {ν : Measure (ℝ × ℝ)} (h : plane_measure_condition ν) (u v : ℝ) :
    AnalyticOnNhd ℝ (fun τ => measure_transform ν (1 + τ * u) (1 + τ * v)) univ := by
  have sum : ∀ (τ : ℝ) (p : ℝ × ℝ), (1 * p.1 + 1 * p.2) + τ * (u * p.1 + v * p.2) =
      (1 + τ * u) * p.1 + (1 + τ * v) * p.2 := fun τ p => by ring
  set f : ℝ × ℝ → ℝ := fun p => 1 * p.1 + 1 * p.2 with hf
  have all : integrableExpSet (fun p : ℝ × ℝ => u * p.1 + v * p.2) (ν.tilted f) = univ :=
    eq_univ_of_forall fun τ => (integrable_tilted_iff (h 1 1) _).2 <| by
      simpa only [smul_eq_mul, ← Real.exp_add, sum] using h (1 + τ * u) (1 + τ * v)
  have ana_103 := analyticOnNhd_mgf (X := fun p : ℝ × ℝ => u * p.1 + v * p.2) (μ := ν.tilted f)
  rw [all, interior_univ] at ana_103
  rcases eq_zero_or_neZero ν with rfl | _
  · simpa [measure_transform] using analyticOnNhd_const
  have pos : 0 < ∫ p, Real.exp (f p) ∂ν := integral_exp_pos (h 1 1)
  convert ana_103.mul (analyticOnNhd_const (v := ∫ p, Real.exp (f p) ∂ν)) using 2 with τ
  rw [mgf, integral_exp_tilted, div_mul_cancel₀ _ pos.ne']
  simp only [measure_transform, Pi.add_apply, hf, sum]

theorem measure_transform_ext {ν γ : Measure (ℝ × ℝ)} (hν : plane_measure_condition ν) (hγ : plane_measure_condition γ)
    (h : ∀ s > 0, ∀ t > 0, measure_transform ν s t = measure_transform γ s t) (s t : ℝ) : measure_transform ν s t = measure_transform γ s t := by
  have mab_100 : ∀ u : ℝ, ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < 1 + τ * u := fun u =>
    (by fun_prop : Continuous fun τ : ℝ => 1 + τ * u).continuousAt.eventually (lt_mem_nhds (by simp))
  have eq := (hν.analytic_on_measure_transform_line (s - 1) (t - 1)).eq_of_eventuallyEq (hγ.analytic_on_measure_transform_line (s - 1) (t - 1)) (z₀ := 0)
    (((mab_100 (s - 1)).and (mab_100 (t - 1))).mono fun τ hτ => h _ hτ.1 _ hτ.2)
  simpa using congrFun eq 1

theorem eq_of_measure_transform_eq {ν γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] [IsFiniteMeasure γ] (hν : plane_measure_condition ν)
    (hγ : plane_measure_condition γ) (h : ∀ s > 0, ∀ t > 0, measure_transform ν s t = measure_transform γ s t) : ν = γ := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  obtain ⟨a, b, form⟩ : ∃ a b : ℝ, ∀ (τ : ℝ) (p : ℝ × ℝ), τ * L p = τ * a * p.1 + τ * b * p.2 := by
    refine ⟨L (1, 0), L (0, 1), fun τ p => ?_⟩
    have : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]; ring
  have law : ν.map L = γ.map L := integral_transform_comparison L.measurable L.measurable
    (fun τ => by simpa only [form] using hν _ _)
    (funext fun τ => by simpa only [mgf, measure_transform, form] using measure_transform_ext hν hγ h _ _)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, law]

def plane_measure (p q s : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun z => (p * z.1, q * z.1 + s * z.2)

instance (p q s : ℝ) : IsProbabilityMeasure (plane_measure p q s) := by
  unfold plane_measure; infer_instance

theorem integral_exp_standard_gaussian (t : ℝ) : ∫ z, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
  simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t

private theorem period_block_correspondence (p q s a b : ℝ) (z : ℝ × ℝ) : Real.exp (a * (p * z.1) + b * (q * z.1 + s * z.2)) =
    Real.exp ((a * p + b * q) * z.1) * Real.exp (b * s * z.2) := by
  rw [← Real.exp_add]; congr 1; ring

theorem plane_measure_exponential_integrable (p q s : ℝ) : plane_measure_condition (plane_measure p q s) := fun a b => by
  rw [plane_measure, integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, period_block_correspondence] using
    (integrable_exp_mul_gaussianReal (a * p + b * q)).mul_prod (integrable_exp_mul_gaussianReal (b * s))

theorem plane_measure_transform (p q s a b : ℝ) :
    measure_transform (plane_measure p q s) a b = Real.exp (((a * p + b * q) ^ 2 + (b * s) ^ 2) / 2) := by
  rw [measure_transform, plane_measure, integral_map (by fun_prop) (by fun_prop)]
  simp only [period_block_correspondence]
  rw [integral_prod_mul (fun x => Real.exp ((a * p + b * q) * x)) fun x => Real.exp (b * s * x),
    integral_exp_standard_gaussian, integral_exp_standard_gaussian, ← Real.exp_add, add_div]

end Ari_102
