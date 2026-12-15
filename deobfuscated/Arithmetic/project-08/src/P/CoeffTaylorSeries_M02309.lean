module
public import P.Core_M10924

@[expose] public section

namespace Corollaries_1

open PowerSeries Complex Filter Topology

private theorem coeff_taylor_series (f : ℂ → ℂ) (n : ℕ) :
    coeff n (derivation_taylor_series_1 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [derivation_taylor_series_1, coeff_mk]

private theorem taylor_series_add_1 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    derivation_taylor_series_1 (fun s ↦ f s + g s) = derivation_taylor_series_1 f + derivation_taylor_series_1 g := by
  ext n
  rw [map_add, coeff_taylor_series, coeff_taylor_series, coeff_taylor_series,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

private theorem taylor_series_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    derivation_taylor_series_1 (fun s ↦ f s - g s) = derivation_taylor_series_1 f - derivation_taylor_series_1 g := by
  ext n
  rw [map_sub, coeff_taylor_series, coeff_taylor_series, coeff_taylor_series,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

private theorem taylor_series_mul_1 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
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

private theorem taylor_series_const (c : ℂ) : derivation_taylor_series_1 (fun _ ↦ c) = C c := by
  ext n
  rw [coeff_taylor_series, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

private theorem taylor_series_id_1 : derivation_taylor_series_1 (fun s ↦ s) = X := by
  ext n
  rw [coeff_taylor_series, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

private theorem taylor_series_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    derivation_taylor_series_1 (fun s ↦ f s ^ n) = derivation_taylor_series_1 f ^ n := by
  induction n with
  | zero => simpa using taylor_series_const 1
  | succ n ih =>
    simp only [pow_succ]
    rw [taylor_series_mul_1 (by fun_prop) hf, ih]

private theorem taylor_series_deriv (f : ℂ → ℂ) :
    derivation_taylor_series_1 (deriv f) = d⁄dX (derivation_taylor_series_1 f) := by
  ext n
  rw [coeff_derivative, coeff_taylor_series, coeff_taylor_series, ← iteratedDeriv_succ',
    Nat.factorial_succ]
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  field_simp

private theorem taylor_series_zero_of_eventually_zero {f : ℂ → ℂ} (h : f =ᶠ[𝓝 0] 0) :
    derivation_taylor_series_1 f = 0 := by
  ext n
  rw [coeff_taylor_series, h.iteratedDeriv_eq n, map_zero]
  simp [show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl]

private theorem eventually_zero_of_taylor_eq_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : derivation_taylor_series_1 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [coeff_taylor_series, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

theorem orbit_condition_of_local_vanishing {j₀ u : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (h0 : ψ 0 = 0)
    (h1 : deriv ψ 0 = u) (h_loc_22933 : ∀ᶠ s in 𝓝 0, analytic_parameter_value j₀ ψ s = 0) :
    matrix_orbit_condition j₀ u (derivation_taylor_series_1 ψ) := by
  have d1 : AnalyticAt ℂ (deriv ψ) 0 := hψ.deriv
  have d2 : AnalyticAt ℂ (deriv (deriv ψ)) 0 := d1.deriv
  have d3 : AnalyticAt ℂ (deriv (deriv (deriv ψ))) 0 := d2.deriv
  have hT : derivation_taylor_series_1 (analytic_parameter_value j₀ ψ) = 0 := taylor_series_zero_of_eventually_zero h_loc_22933
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylor_series]
    simp [h0]
  · rw [coeff_taylor_series]
    simp [h1]
  · intro x y hx hy
    subst hx hy
    rw [← sub_eq_zero, ← hT]
    symm
    change derivation_taylor_series_1 (fun s ↦ analytic_parameter_value j₀ ψ s) = _
    simp only [analytic_parameter_value]
    repeat (first | rw [taylor_series_sub] | rw [taylor_series_add_1] | rw [taylor_series_mul_1] |
      rw [taylor_series_pow] | rw [taylor_series_const] | rw [taylor_series_id_1] |
      rw [taylor_series_deriv])
    all_goals try fun_prop
    simp only [map_ofNat]

private theorem taylor_series_eval_shift {j₀ : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    (A : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun s ↦ MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A) 0 ∧
      derivation_taylor_series_1 (fun s ↦ MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A) =
        MvPolynomial.aeval ![C j₀ + X, C j₀ + derivation_taylor_series_1 ψ] A := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.aeval_C]
    exact ⟨analyticAt_const, by rw [taylor_series_const]; rfl⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1, by rw [taylor_series_add_1 hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      refine ⟨hp.1.mul (by fun_prop), ?_⟩
      have hx : derivation_taylor_series_1 (fun s ↦ j₀ + s) = C j₀ + X :=
        (taylor_series_add_1 analyticAt_const analyticAt_id).trans
          (by rw [taylor_series_const]; exact congrArg (C j₀ + ·) taylor_series_id_1)
      rw [taylor_series_mul_1 hp.1 (by fun_prop), hp.2, hx]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ⟨hp.1.mul (by fun_prop), ?_⟩
      have hy : derivation_taylor_series_1 (fun s ↦ j₀ + ψ s) = C j₀ + derivation_taylor_series_1 ψ :=
        (taylor_series_add_1 analyticAt_const hψ).trans (by rw [taylor_series_const])
      rw [taylor_series_mul_1 hp.1 (by fun_prop), hp.2, hy]

theorem eventually_eval_zero_of_series_eq_zero {j₀ : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    {A : MvPolynomial (Fin 2) ℂ}
    (h : MvPolynomial.aeval ![C j₀ + X, C j₀ + derivation_taylor_series_1 ψ] A = 0) :
    ∀ᶠ s in 𝓝 0, MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A = 0 := by
  obtain ⟨ha, ht⟩ := taylor_series_eval_shift (j₀ := j₀) hψ A
  exact eventually_zero_of_taylor_eq_zero ha (ht.trans h)

end Corollaries_1
