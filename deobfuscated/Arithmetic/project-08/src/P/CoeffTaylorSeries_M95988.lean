module
public import P.LaurentMultipleXTaylorRealization_M73945

@[expose] public section

namespace Corollaries_1

open PowerSeries Filter Topology

private theorem coeff_taylor_series (f : ℂ → ℂ) (n : ℕ) :
    coeff n (derivation_taylor_series_1 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [derivation_taylor_series_1, coeff_mk]

private theorem taylor_series_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    derivation_taylor_series_1 f = derivation_taylor_series_1 g := by
  ext n
  rw [coeff_taylor_series, coeff_taylor_series, h.iteratedDeriv_eq n]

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

private theorem eventually_zero_of_taylor_eq_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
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

private theorem taylor_series_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    derivation_taylor_series_1 (fun s ↦ f s ^ n) = derivation_taylor_series_1 f ^ n := by
  induction n with
  | zero => simpa using taylor_series_const 1
  | succ n ih =>
    simp only [pow_succ]
    rw [taylor_series_mul_1 (by fun_prop) hf, ih]

private theorem taylor_series_id_1 : derivation_taylor_series_1 (fun s ↦ s) = X := by
  ext n
  rw [coeff_taylor_series, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp


private theorem taylor_series_polynomial_eval {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (Q : Polynomial ℂ) :
    AnalyticAt ℂ (fun t ↦ Q.eval (u t)) 0 ∧
      derivation_taylor_series_1 (fun t ↦ Q.eval (u t)) = Polynomial.aeval (derivation_taylor_series_1 u) Q := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, map_add]
    exact ⟨hP.1.add hQ.1, by rw [taylor_series_add_1 hP.1 hQ.1, hP.2, hQ.2]⟩
  | monomial k a =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial, PowerSeries.algebraMap_eq]
    have hk : AnalyticAt ℂ (fun t ↦ u t ^ k) 0 := hu.pow k
    refine ⟨analyticAt_const.mul hk, ?_⟩
    rw [taylor_series_mul_1 (f := fun _ ↦ a) analyticAt_const hk, taylor_series_const,
      taylor_series_pow hu]

private theorem coeff_polynomial_aeval_series (P : Polynomial ℂ) (n : ℕ) :
    coeff n (Polynomial.aeval (X : ℂ⟦X⟧) P) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, PowerSeries.algebraMap_eq,
      coeff_C_mul_X_pow]
    split_ifs <;> simp_all

private theorem analytic_taylor_remainder {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (μ : ℕ) :
    ∃ (P : Polynomial ℂ) (h : ℂ → ℂ), (∀ n, μ ≤ n → P.coeff n = 0) ∧ AnalyticAt ℂ h 0 ∧
      ∀ w, ψ w = P.eval w + w ^ μ * h w := by
  induction μ with
  | zero => exact ⟨0, ψ, fun n _ ↦ by simp, hψ, fun w ↦ by simp⟩
  | succ μ ih =>
    obtain ⟨P, h, hP, hh, h_integrable_56⟩ := ih
    obtain ⟨q, hq⟩ := hh
    refine ⟨P + Polynomial.C (h 0) * Polynomial.X ^ μ, dslope h 0, fun n hn ↦ ?_,
      ⟨_, hq.has_fpower_series_dslope_fslope⟩, fun w ↦ ?_⟩
    · rw [Polynomial.coeff_add, hP n (by omega), Polynomial.coeff_C_mul_X_pow]
      simp [show n ≠ μ by omega]
    · have hd := sub_smul_dslope h 0 w
      rw [sub_zero, smul_eq_mul] at hd
      rw [h_integrable_56 w, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, pow_succ]
      linear_combination (-(w ^ μ)) * hd

private theorem constant_coeff_aeval_rat_mv_polynomial {U : ℂ⟦X⟧} (hU : constantCoeff U = 0) (Q : Polynomial ℂ) :
    constantCoeff (Polynomial.aeval U Q) = Q.coeff 0 := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, hU, Polynomial.coeff_monomial,
      PowerSeries.algebraMap_eq, constantCoeff_C]
    rcases k with _ | k <;> simp

private theorem polynomial_zero_of_pow_dvd_eval {U : ℂ⟦X⟧} (hU : U ≠ 0) (h_loc_10578 : constantCoeff U = 0)
    {D : Polynomial ℂ} {μ : ℕ} (hD : ∀ n, μ ≤ n → D.coeff n = 0)
    (hdvd : U ^ μ ∣ Polynomial.aeval U D) : D = 0 := by
  by_contra eva_108
  set k := D.natTrailingDegree
  have hk : D.coeff k ≠ 0 := by
    rw [← Polynomial.trailingCoeff]
    exact mt Polynomial.trailingCoeff_eq_zero.mp eva_108
  have h_loc_1559 : k < μ := by
    by_contra h
    exact hk (hD k (by omega))
  obtain ⟨D', hD'⟩ : Polynomial.X ^ k ∣ D := Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have h0 : D'.coeff 0 ≠ 0 := by
    have := Polynomial.coeff_X_pow_mul D' k 0
    rw [zero_add, ← hD'] at this
    rwa [← this]
  obtain ⟨w, hw⟩ := hdvd
  rw [hD', map_mul, map_pow, Polynomial.aeval_X,
    show μ = k + (μ - k) by omega, pow_add, mul_assoc] at hw
  have hw' := mul_left_cancel₀ (pow_ne_zero k hU) hw
  have := congrArg constantCoeff hw'
  rw [constant_coeff_aeval_rat_mv_polynomial h_loc_10578, map_mul, map_pow, h_loc_10578, zero_pow (by omega), zero_mul] at this
  exact h0 this

theorem analytic_polynomial_criterion : elliptic_function_condition := by
  intro j₀ F G ψ φ hF hG hψ hne_106 h_loc_18931 h_arg_9093 hφ
  set u : ℂ → ℂ := fun t ↦ G t - j₀ with h_arg_6372
  have hu : AnalyticAt ℂ u 0 := hG.sub analyticAt_const
  have hU : derivation_taylor_series_1 u = derivation_taylor_series_1 G - C j₀ := by
    rw [h_arg_6372, taylor_series_sub hG analyticAt_const, taylor_series_const]
  have h_loc_10578 : constantCoeff (derivation_taylor_series_1 u) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylor_series]
    simp [h_arg_6372, hne_106]
  have hUne : derivation_taylor_series_1 u ≠ 0 := by
    intro h
    have hz := eventually_zero_of_taylor_eq_zero hu h
    obtain ⟨t, ht, ht'⟩ := ((hz.filter_mono nhdsWithin_le_nhds).and h_loc_18931).exists
    exact ht' (sub_eq_zero.mp ht)
  have hu0 : u 0 = 0 := by simp [h_arg_6372, hne_106]
  have key : ∀ μ, trunc μ (derivation_taylor_series_1 ψ) = trunc μ φ := by
    intro μ
    obtain ⟨P, h, hP, hh, h_integrable_56⟩ := analytic_taylor_remainder hψ μ
    have h_le_3400 : AnalyticAt ℂ (fun t ↦ h (u t)) 0 := by
      rw [← hu0] at hh
      exact hh.comp hu
    have h_loc_14659 := taylor_series_polynomial_eval hu P
    have h_mem_1892 := taylor_series_polynomial_eval (u := fun s ↦ s) analyticAt_id P
    have h_loc_8507 := taylor_series_polynomial_eval (u := fun s ↦ s) analyticAt_id
      (Polynomial.X ^ μ)
    simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X,
      taylor_series_id_1] at h_loc_8507
    rw [taylor_series_id_1] at h_mem_1892
    have h_mem_1506 : AnalyticAt ℂ (fun t ↦ u t ^ μ) 0 := hu.pow μ
    have h_loc_22376 : trunc μ (derivation_taylor_series_1 ψ) = P := by
      have hs : derivation_taylor_series_1 ψ = Polynomial.aeval (X : ℂ⟦X⟧) P + X ^ μ * derivation_taylor_series_1 h := by
        have h_loc_24996 : ψ = fun w ↦ P.eval w + w ^ μ * h w := funext h_integrable_56
        rw [h_loc_24996, taylor_series_add_1 (f := fun w ↦ P.eval w) (g := fun w ↦ w ^ μ * h w) h_mem_1892.1
          (h_loc_8507.1.mul hh), taylor_series_mul_1 (f := fun w ↦ w ^ μ) h_loc_8507.1 hh, h_mem_1892.2,
          h_loc_8507.2]
      ext n
      rw [coeff_trunc, hs]
      split_ifs with hn
      · rw [map_add, coeff_polynomial_aeval_series, coeff_X_pow_mul']
        simp [show ¬ μ ≤ n by omega]
      · exact (hP n (by omega)).symm
    have hcomp : derivation_taylor_series_1 F - C j₀ - Polynomial.aeval (derivation_taylor_series_1 u) P =
        derivation_taylor_series_1 u ^ μ * derivation_taylor_series_1 (fun t ↦ h (u t)) := by
      have exi_115 : F =ᶠ[𝓝 0] fun t ↦ j₀ + (P.eval (u t) + u t ^ μ * h (u t)) := by
        filter_upwards [h_arg_9093] with t ht
        rw [ht, h_integrable_56]
      have hlo_148 := taylor_series_polynomial_eval hu (Polynomial.X ^ μ)
      simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X] at hlo_148
      rw [taylor_series_congr exi_115,
        taylor_series_add_1 (f := fun _ ↦ j₀) (g := fun t ↦ P.eval (u t) + u t ^ μ * h (u t))
          analyticAt_const (h_loc_14659.1.add (h_mem_1506.mul h_le_3400)),
        taylor_series_add_1 (f := fun t ↦ P.eval (u t)) (g := fun t ↦ u t ^ μ * h (u t)) h_loc_14659.1
          (h_mem_1506.mul h_le_3400),
        taylor_series_mul_1 (f := fun t ↦ u t ^ μ) h_mem_1506 h_le_3400, taylor_series_const,
        h_loc_14659.2, hlo_148.2]
      ring
    obtain ⟨g, hg⟩ := hφ μ
    rw [← hU] at hg
    have hD : derivation_taylor_series_1 u ^ μ ∣
        Polynomial.aeval (derivation_taylor_series_1 u) (trunc μ (derivation_taylor_series_1 ψ) - trunc μ φ) := by
      refine ⟨g - derivation_taylor_series_1 (fun t ↦ h (u t)), ?_⟩
      rw [h_loc_22376, map_sub, mul_sub, ← hg, ← hcomp]
      ring
    have hz := polynomial_zero_of_pow_dvd_eval hUne h_loc_10578 (D := trunc μ (derivation_taylor_series_1 ψ) - trunc μ φ)
      (μ := μ) (fun n hn ↦ by
        rw [Polynomial.coeff_sub, coeff_trunc, coeff_trunc]
        simp [show ¬ n < μ by omega]) hD
    exact sub_eq_zero.mp hz
  ext n
  have hn := congrArg (fun P : Polynomial ℂ ↦ P.coeff n) (key (n + 1))
  simp only [coeff_trunc, Nat.lt_add_one, ↓reduceIte] at hn
  exact hn.symm

end Corollaries_1
