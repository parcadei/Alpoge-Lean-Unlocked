module
public import P.DerivationTaylorSeries_M14780

@[expose] public section

namespace Corollaries_1

namespace AnalyticExpansion_1

open PowerSeries Filter Topology

theorem coeff_taylor_series (f : ℂ → ℂ) (n : ℕ) :
    coeff n (derivation_taylor_series_1 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [derivation_taylor_series_1, coeff_mk]

theorem taylor_series_constant_coeff (f : ℂ → ℂ) :
    constantCoeff (derivation_taylor_series_1 f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylor_series]
  simp

theorem taylor_series_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    derivation_taylor_series_1 f = derivation_taylor_series_1 g := by
  ext n
  rw [coeff_taylor_series, coeff_taylor_series, h.iteratedDeriv_eq n]

theorem taylor_series_add_1 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    derivation_taylor_series_1 (fun s ↦ f s + g s) = derivation_taylor_series_1 f + derivation_taylor_series_1 g := by
  ext n
  rw [map_add, coeff_taylor_series, coeff_taylor_series, coeff_taylor_series,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem taylor_series_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    derivation_taylor_series_1 (fun s ↦ f s - g s) = derivation_taylor_series_1 f - derivation_taylor_series_1 g := by
  ext n
  rw [map_sub, coeff_taylor_series, coeff_taylor_series, coeff_taylor_series,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem taylor_series_mul_1 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    derivation_taylor_series_1 (fun s ↦ f s * g s) = derivation_taylor_series_1 f * derivation_taylor_series_1 g := by
  ext n
  rw [coeff_taylor_series, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coeff_taylor_series, coeff_taylor_series]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

theorem taylor_series_const (c : ℂ) : derivation_taylor_series_1 (fun _ ↦ c) = C c := by
  ext n
  rw [coeff_taylor_series, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

theorem taylor_series_id_1 : derivation_taylor_series_1 (fun s ↦ s) = X := by
  ext n
  rw [coeff_taylor_series, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

theorem eventually_zero_of_taylor_eq_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : derivation_taylor_series_1 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [coeff_taylor_series, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← Complex.taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

def analytic_function_subring_2 : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' ha hb := AnalyticAt.mul ha hb
  one_mem' := analyticAt_const
  add_mem' ha hb := AnalyticAt.add ha hb
  zero_mem' := analyticAt_const
  neg_mem' ha := AnalyticAt.neg ha

theorem analytic_at_zero (f : analytic_function_subring_2) : AnalyticAt ℂ (f : ℂ → ℂ) 0 := f.2

noncomputable def laurent_expansion_hom : analytic_function_subring_2 →+* LaurentSeries ℂ where
  toFun f := HahnSeries.ofPowerSeries ℤ ℂ (derivation_taylor_series_1 f)
  map_one' := by
    change HahnSeries.ofPowerSeries ℤ ℂ (derivation_taylor_series_1 fun _ ↦ (1 : ℂ)) = 1
    rw [taylor_series_const, map_one, map_one]
  map_mul' f g := by
    change HahnSeries.ofPowerSeries ℤ ℂ (derivation_taylor_series_1 fun s ↦ f.1 s * g.1 s) = _
    rw [taylor_series_mul_1 f.2 g.2, map_mul]
  map_zero' := by
    change HahnSeries.ofPowerSeries ℤ ℂ (derivation_taylor_series_1 fun _ ↦ (0 : ℂ)) = 0
    rw [taylor_series_const, map_zero, map_zero]
  map_add' f g := by
    change HahnSeries.ofPowerSeries ℤ ℂ (derivation_taylor_series_1 fun s ↦ f.1 s + g.1 s) = _
    rw [taylor_series_add_1 f.2 g.2, map_add]

def complex_eval_hom (t : ℂ) : analytic_function_subring_2 →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) t).comp analytic_function_subring_2.subtype

theorem complex_eval_hom_apply (t : ℂ) (f : analytic_function_subring_2) : complex_eval_hom t f = (f : ℂ → ℂ) t := rfl

theorem analytic_transform_congr {f g : analytic_function_subring_2}
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), complex_eval_hom t f = complex_eval_hom t g) :
    laurent_expansion_hom f = laurent_expansion_hom g :=
  congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (taylor_series_congr h)

theorem eventually_zero_of_series_zero {f : analytic_function_subring_2} (h : laurent_expansion_hom f = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), complex_eval_hom t f = 0 := by
  have h' : derivation_taylor_series_1 (f : ℂ → ℂ) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h
  exact eventually_zero_of_taylor_eq_zero f.2 h'

theorem analytic_nonzero_of_eval_zero_ne_zero {f : analytic_function_subring_2} (h : complex_eval_hom 0 f ≠ 0) : laurent_expansion_hom f ≠ 0 := by
  intro h0
  have h' : derivation_taylor_series_1 (f : ℂ → ℂ) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h0
  apply h
  rw [complex_eval_hom_apply, ← taylor_series_constant_coeff (f : ℂ → ℂ), h', map_zero]

noncomputable def analytic_reciprocal (f : analytic_function_subring_2) (h : complex_eval_hom 0 f ≠ 0) : analytic_function_subring_2 :=
  ⟨fun t ↦ ((f : ℂ → ℂ) t)⁻¹, AnalyticAt.inv f.2 h⟩

theorem complex_eval_inv (f : analytic_function_subring_2) (h : complex_eval_hom 0 f ≠ 0) (t : ℂ) :
    complex_eval_hom t (analytic_reciprocal f h) = (complex_eval_hom t f)⁻¹ := rfl

theorem analytic_transform_inv (f : analytic_function_subring_2) (h : complex_eval_hom 0 f ≠ 0) :
    laurent_expansion_hom (analytic_reciprocal f h) = (laurent_expansion_hom f)⁻¹ := by
  have hc : ∀ᶠ t in 𝓝 (0 : ℂ), complex_eval_hom t f ≠ 0 :=
    (analytic_at_zero f).continuousAt.eventually_ne h
  have h1 : laurent_expansion_hom (analytic_reciprocal f h * f) = laurent_expansion_hom 1 := analytic_transform_congr (by
    filter_upwards [hc] with t ht
    rw [map_mul, complex_eval_inv, map_one, inv_mul_cancel₀ ht])
  rw [map_mul, map_one] at h1
  exact eq_inv_of_mul_eq_one_left h1

def analytic_parameter : analytic_function_subring_2 := ⟨fun t ↦ t, analyticAt_id⟩

theorem laurent_expansion_eq_single : laurent_expansion_hom analytic_parameter = HahnSeries.single 1 1 := by
  change HahnSeries.ofPowerSeries ℤ ℂ (derivation_taylor_series_1 fun t ↦ t) = _
  rw [taylor_series_id_1, HahnSeries.ofPowerSeries_X]

end AnalyticExpansion_1

end Corollaries_1
