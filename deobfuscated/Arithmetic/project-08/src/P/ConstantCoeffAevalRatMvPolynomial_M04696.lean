module
public import P.LaurentMultipleXTaylorRealization_M73945
public import P.ConstantCoeffMap_M64465
public import P.EllipticReductionCriterion_M41719
public import P.WeierstrassCurveConditionHolds_M69214
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

namespace Corollaries_1

open PowerSeries Filter Topology

private theorem coeff_derivation_taylor_series (f : ℂ → ℂ) (n : ℕ) :
    coeff n (derivation_taylor_series_1 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [derivation_taylor_series_1, coeff_mk]

private theorem taylor_series_constant_coeff (f : ℂ → ℂ) :
    constantCoeff (derivation_taylor_series_1 f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivation_taylor_series]
  simp

private theorem taylor_series_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    derivation_taylor_series_1 (fun s ↦ f s + g s) = derivation_taylor_series_1 f + derivation_taylor_series_1 g := by
  ext n
  rw [map_add, coeff_derivation_taylor_series, coeff_derivation_taylor_series, coeff_derivation_taylor_series,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

private theorem taylor_series_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    derivation_taylor_series_1 (fun s ↦ f s * g s) = derivation_taylor_series_1 f * derivation_taylor_series_1 g := by
  ext n
  rw [coeff_derivation_taylor_series, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coeff_derivation_taylor_series, coeff_derivation_taylor_series]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

private theorem taylor_series_const_1 (c : ℂ) : derivation_taylor_series_1 (fun _ ↦ c) = C c := by
  ext n
  rw [coeff_derivation_taylor_series, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

private theorem taylor_series_id : derivation_taylor_series_1 (fun s ↦ s) = X := by
  ext n
  rw [coeff_derivation_taylor_series, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

private theorem analytic_taylor_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    derivation_taylor_series_1 (fun s ↦ f s ^ n) = derivation_taylor_series_1 f ^ n := by
  induction n with
  | zero => simpa using taylor_series_const_1 1
  | succ n ih =>
    simp only [pow_succ]
    rw [taylor_series_mul (by fun_prop) hf, ih]

private theorem taylor_series_eq_zero_of_germ {f : ℂ → ℂ} (h : f =ᶠ[𝓝 0] 0) :
    derivation_taylor_series_1 f = 0 := by
  ext n
  rw [coeff_derivation_taylor_series, h.iteratedDeriv_eq n, map_zero]
  simp [show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl]

private theorem analytic_and_taylor_polynomial (q : Polynomial ℂ) :
    AnalyticAt ℂ (fun t ↦ q.eval t) 0 ∧ derivation_taylor_series_1 (fun t ↦ q.eval t) = (q : ℂ⟦X⟧) := by
  induction q using Polynomial.induction_on with
  | C a => simpa using ⟨analyticAt_const, taylor_series_const_1 a⟩
  | add q r hq hr =>
    simp only [Polynomial.eval_add, Polynomial.coe_add]
    exact ⟨hq.1.add hr.1, by rw [taylor_series_add hq.1 hr.1, hq.2, hr.2]⟩
  | monomial n a _ =>
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    refine ⟨by fun_prop, ?_⟩
    have hp := analytic_taylor_pow (f := fun s : ℂ ↦ s) analyticAt_id (n + 1)
    rw [taylor_series_mul analyticAt_const (by fun_prop), taylor_series_const_1, hp,
      taylor_series_id]

private theorem taylor_series_eval_eval (Q : Polynomial (Polynomial ℂ)) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (fun t ↦ Q.evalEval t (g t)) 0 ∧
      derivation_taylor_series_1 (fun t ↦ Q.evalEval t (g t)) = Polynomial.aeval (derivation_taylor_series_1 g) Q := by
  induction Q using Polynomial.induction_on with
  | C q =>
    simp only [Polynomial.evalEval_C, Polynomial.aeval_C]
    exact (analytic_and_taylor_polynomial q).imp id fun h ↦ h.trans (by simp [algebraMap_apply'])
  | add Q R hQ hR =>
    simp only [Polynomial.evalEval_add, map_add]
    exact ⟨hQ.1.add hR.1, by rw [taylor_series_add hQ.1 hR.1, hQ.2, hR.2]⟩
  | monomial n q _ =>
    obtain ⟨hq, hq'⟩ := analytic_and_taylor_polynomial q
    simp only [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow,
      Polynomial.evalEval_X, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    refine ⟨hq.mul (hg.pow _), ?_⟩
    rw [taylor_series_mul (f := fun t ↦ q.eval t) (g := fun t ↦ g t ^ (n + 1)) hq (hg.pow _),
      hq', analytic_taylor_pow hg]
    simp [algebraMap_apply']

private theorem constant_coeff_aeval_rat_mv_polynomial (Q : Polynomial (Polynomial ℂ)) (u : ℂ⟦X⟧) :
    constantCoeff (Polynomial.aeval u Q) = Q.evalEval 0 (constantCoeff u) := by
  induction Q using Polynomial.induction_on with
  | C q => simp [algebraMap_apply', Polynomial.coeff_zero_eq_eval_zero, Polynomial.evalEval_C]
  | add Q R hQ hR => simp [hQ, hR]
  | monomial n q _ =>
    simp [algebraMap_apply', Polynomial.coeff_zero_eq_eval_zero, Polynomial.evalEval_C,
      Polynomial.evalEval_mul, Polynomial.evalEval_pow, Polynomial.evalEval_X]

private theorem eval_eval_eq_map_eval_2 (Q : Polynomial (Polynomial ℂ)) (x y : ℂ) :
    Q.evalEval x y = (Q.map (Polynomial.evalRingHom x)).eval y := by
  induction Q using Polynomial.induction_on with
  | C q => simp [Polynomial.evalEval_C]
  | add Q R hQ hR => simp [Polynomial.evalEval_add, hQ, hR]
  | monomial n q _ =>
    simp [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow,
      Polynomial.evalEval_X]

private theorem analytic_at_polynomial_fst (q : Polynomial ℂ) (v : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ ↦ q.eval w.1) v := by
  induction q using Polynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add q r hq hr => simpa only [Polynomial.eval_add] using hq.fun_add hr
  | monomial n a _ =>
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact analyticAt_const.fun_mul (analyticAt_fst.fun_pow _)

private theorem analytic_at_eval_eval (Q : Polynomial (Polynomial ℂ)) (v : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ ↦ Q.evalEval w.1 w.2) v := by
  induction Q using Polynomial.induction_on with
  | C q =>
    simp only [Polynomial.evalEval_C]
    exact analytic_at_polynomial_fst q v
  | add Q R hQ hR => simpa only [Polynomial.evalEval_add] using hQ.fun_add hR
  | monomial n q hq =>
    simp only [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow,
      Polynomial.evalEval_X] at hq ⊢
    exact (analytic_at_polynomial_fst q v).fun_mul (analyticAt_snd.fun_pow _)

private theorem exists_analytic_of_simple_root (Q : Polynomial (Polynomial ℂ)) (u : ℂ⟦X⟧)
    (hu : Polynomial.aeval u Q = 0)
    (hd : (Polynomial.derivative Q).evalEval 0 (constantCoeff u) ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ derivation_taylor_series_1 g = u := by
  set u₀ := constantCoeff u with h_mem_1062
  set F : ℂ × ℂ → ℂ := fun w ↦ Q.evalEval w.1 w.2 with hF
  have hFa : AnalyticAt ℂ F (0, u₀) := analytic_at_eval_eval Q _
  have cdf : ContDiffAt ℂ 1 F (0, u₀) := hFa.contDiffAt
  set d := (Polynomial.derivative Q).evalEval 0 u₀ with hd'
  have h_loc_17868 : HasFDerivAt (fun y : ℂ ↦ F (0, y))
      ((fderiv ℂ F (0, u₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)) u₀ :=
    (hFa.differentiableAt.hasFDerivAt).comp u₀ (hasFDerivAt_prodMk_right (0 : ℂ) u₀)
  have hderiv : HasDerivAt (fun y : ℂ ↦ F (0, y)) d u₀ := by
    have h := (Q.map (Polynomial.evalRingHom 0)).hasDerivAt u₀
    rw [Polynomial.derivative_map] at h
    simpa only [hF, hd', eval_eval_eq_map_eval_2] using h
  have heq : (fderiv ℂ F (0, u₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ) =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d :=
    h_loc_17868.unique hderiv.hasFDerivAt
  have hinv : ((fderiv ℂ F (0, u₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)).IsInvertible := by
    rw [heq]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d hd), ?_⟩
    ext
    simp
  set g := cdf.implicitFunction one_ne_zero hinv with hg
  have hg0 : g 0 = u₀ := cdf.implicitFunction_apply_self one_ne_zero hinv
  have mem_bot_of_is_algebraic : ContDiffAt ℂ 1 g 0 := cdf.contDiffAt_implicitFunction one_ne_zero hinv
  have hga : AnalyticAt ℂ g 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((mem_bot_of_is_algebraic.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt one_ne_zero)
  have hF0 : F (0, u₀) = 0 := by
    simp only [hF]
    rw [← constant_coeff_aeval_rat_mv_polynomial, hu, map_zero]
  have exi_115 : ∀ᶠ t in 𝓝 (0 : ℂ), F (t, g t) = 0 := by
    filter_upwards [cdf.eventually_apply_implicitFunction one_ne_zero hinv] with t ht
    rw [ht, hF0]
  obtain ⟨_, hT⟩ := taylor_series_eval_eval Q hga
  have scaled_root_bound : Polynomial.aeval (derivation_taylor_series_1 g) Q = 0 := by
    rw [← hT]
    exact taylor_series_eq_zero_of_germ exi_115
  refine ⟨g, hga, ?_⟩
  have hcomp : (constantCoeff : ℂ⟦X⟧ →+* ℂ).comp (algebraMap (Polynomial ℂ) ℂ⟦X⟧) =
      Polynomial.evalRingHom 0 := by
    refine RingHom.ext fun q ↦ ?_
    simp [algebraMap_apply', Polynomial.coeff_zero_eq_eval_zero]
  refine series_root_unique (Q.map (algebraMap (Polynomial ℂ) ℂ⟦X⟧)) u₀ ?_
    (by rw [taylor_series_constant_coeff, hg0]) rfl ?_ ?_
  · rw [Polynomial.map_map, hcomp, Polynomial.derivative_map, ← eval_eval_eq_map_eval_2]
    exact (Units.mk0 d hd).isUnit
  · rwa [Polynomial.eval_map_algebraMap]
  · rwa [Polynomial.eval_map_algebraMap]

private theorem algebra_map_ratfunc_eq_aeval (q : Polynomial ℂ) :
    algebraMap (Polynomial ℂ) ℂ⟦X⟧ q = (q : ℂ⟦X⟧) := by
  simp [algebraMap_apply']

private theorem coe_eval_eq_eval_map (P : Polynomial (Polynomial ℂ)) (a : Polynomial ℂ) :
    ((P.eval a : Polynomial ℂ) : ℂ⟦X⟧) = Polynomial.aeval (a : ℂ⟦X⟧) P := by
  induction P using Polynomial.induction_on with
  | C q => simp [algebra_map_ratfunc_eq_aeval]
  | add P R hP hR => simp [hP, hR]
  | monomial n q _ => simp [algebra_map_ratfunc_eq_aeval]

private theorem pow_dvd_of_power_series_dvd {q : Polynomial ℂ} {n : ℕ} (h : X ^ n ∣ (q : ℂ⟦X⟧)) :
    Polynomial.X ^ n ∣ q := by
  rw [Polynomial.X_pow_dvd_iff]
  rw [PowerSeries.X_pow_dvd_iff] at h
  intro d hd
  simpa [Polynomial.coeff_coe] using h d hd

private theorem sub_dvd_aeval_sub_aeval (P : Polynomial (Polynomial ℂ)) (φ ψ : ℂ⟦X⟧) :
    φ - ψ ∣ Polynomial.aeval φ P - Polynomial.aeval ψ P := by
  simpa [Polynomial.eval_map_algebraMap] using
    Polynomial.sub_dvd_eval_sub φ ψ (P.map (algebraMap (Polynomial ℂ) ℂ⟦X⟧))

private theorem exists_analytic_of_derivative_ne_zero (P : Polynomial (Polynomial ℂ)) (ξ : ℂ⟦X⟧)
    (hP : Polynomial.aeval ξ P = 0) (hd : Polynomial.aeval ξ (Polynomial.derivative P) ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ derivation_taylor_series_1 f = ξ := by
  classical
  have hex : ∃ e, coeff e (Polynomial.aeval ξ (Polynomial.derivative P)) ≠ 0 := by
    by_contra h
    exact hd (PowerSeries.ext fun n ↦ by simpa using not_not.mp (not_exists.mp h n))
  set e := Nat.find hex with he
  have h_ne_zero_622 : coeff e (Polynomial.aeval ξ (Polynomial.derivative P)) ≠ 0 := Nat.find_spec hex
  have h_lt_1092 : ∀ d < e, coeff d (Polynomial.aeval ξ (Polynomial.derivative P)) = 0 :=
    fun d hd ↦ not_not.mp (Nat.find_min hex hd)
  set a : Polynomial ℂ := trunc (2 * e + 2) ξ with ha
  obtain ⟨w, hw⟩ := pow_dvd_sub_trunc ξ (2 * e + 2)
  set u : ℂ⟦X⟧ := X ^ (e + 1) * w with hu
  have hξ : ξ = (a : ℂ⟦X⟧) + X ^ (e + 1) * u := by
    rw [hu, ← mul_assoc, ← pow_add, show e + 1 + (e + 1) = 2 * e + 2 by ring, ← hw]
    ring
  have hPa : Polynomial.X ^ (2 * e + 2) ∣ P.eval a := by
    refine pow_dvd_of_power_series_dvd ?_
    rw [coe_eval_eq_eval_map]
    have h1 := sub_dvd_aeval_sub_aeval P ξ a
    rw [hP, zero_sub] at h1
    exact (dvd_neg.mp ((Dvd.intro w hw.symm).trans h1))
  have hdiff : X ^ (2 * e + 2) ∣ Polynomial.aeval ξ (Polynomial.derivative P) -
      ((Polynomial.eval a (Polynomial.derivative P) : Polynomial ℂ) : ℂ⟦X⟧) := by
    rw [coe_eval_eq_eval_map]
    exact (Dvd.intro w hw.symm).trans (sub_dvd_aeval_sub_aeval _ ξ a)
  rw [PowerSeries.X_pow_dvd_iff] at hdiff
  have hcoe : ∀ d < 2 * e + 2, (Polynomial.eval a (Polynomial.derivative P)).coeff d =
      coeff d (Polynomial.aeval ξ (Polynomial.derivative P)) := by
    intro d hd
    have := hdiff d hd
    rw [map_sub, Polynomial.coeff_coe, sub_eq_zero] at this
    exact this.symm
  have h_loc_24565 : Polynomial.X ^ e ∣ Polynomial.eval a (Polynomial.derivative P) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [hcoe d (by omega)]
    exact h_lt_1092 d hd
  obtain ⟨c₀, hc₀⟩ := hPa
  obtain ⟨c₁, hc₁⟩ := h_loc_24565
  have h_ne_zero_390 : c₁.coeff 0 ≠ 0 := by
    have h := hcoe e (by omega)
    simp only [hc₁, Polynomial.coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self] at h
    rw [h]
    exact h_ne_zero_622
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion (P.map (Polynomial.C : Polynomial ℂ →+*
    Polynomial (Polynomial ℂ))) (Polynomial.C a)
    (Polynomial.C (Polynomial.X ^ (e + 1)) * Polynomial.X)
  set Q : Polynomial (Polynomial ℂ) := Polynomial.C (Polynomial.X * c₀) +
    Polynomial.C c₁ * Polynomial.X + Polynomial.C Polynomial.X * k * Polynomial.X ^ 2 with hQ
  have local_valuation_transfer_of_variable_family : Polynomial.C (Polynomial.X ^ (2 * e + 1)) * Q =
      P.comp (Polynomial.C a + Polynomial.C (Polynomial.X ^ (e + 1)) * Polynomial.X) := by
    rw [Polynomial.comp, ← Polynomial.eval_map, hk, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, hc₀, hc₁, hQ]
    simp only [map_mul, map_pow]
    ring
  have h_loc_16678 : Polynomial.aeval u Q = 0 := by
    have h := congrArg (Polynomial.aeval u) local_valuation_transfer_of_variable_family
    rw [map_mul, Polynomial.aeval_comp] at h
    have combine_arithmetic_bounds : Polynomial.aeval u (Polynomial.C a + Polynomial.C (Polynomial.X ^ (e + 1)) *
        Polynomial.X) = ξ := by
      simp [algebra_map_ratfunc_eq_aeval, hξ]
    rw [combine_arithmetic_bounds, hP, Polynomial.aeval_C, algebra_map_ratfunc_eq_aeval] at h
    refine (mul_eq_zero.mp h).resolve_left ?_
    simp [X_ne_zero]
  have hu0 : constantCoeff u = 0 := by simp [hu]
  have h_loc_14836 : (Polynomial.derivative Q).evalEval 0 (constantCoeff u) ≠ 0 := by
    rw [hu0, hQ]
    simpa [Polynomial.evalEval_C, Polynomial.evalEval_X, Polynomial.evalEval_mul,
      Polynomial.evalEval_add, Polynomial.coeff_zero_eq_eval_zero] using h_ne_zero_390
  obtain ⟨g, hg, hgu⟩ := exists_analytic_of_simple_root Q u h_loc_16678 h_loc_14836
  refine ⟨fun t ↦ a.eval t + t ^ (e + 1) * g t, ?_, ?_⟩
  · exact (analytic_and_taylor_polynomial a).1.add ((analyticAt_id.pow _).mul hg)
  · have hp := analytic_taylor_pow (f := fun s : ℂ ↦ s) analyticAt_id (e + 1)
    rw [taylor_series_add (f := fun t ↦ a.eval t) (g := fun t ↦ t ^ (e + 1) * g t)
      (analytic_and_taylor_polynomial a).1 ((analyticAt_id.pow _).mul hg),
      taylor_series_mul (f := fun t ↦ t ^ (e + 1)) (analyticAt_id.pow _) hg, hp,
      taylor_series_id, (analytic_and_taylor_polynomial a).2, hgu, hξ]

private theorem exists_analytic_of_algebraic (P : Polynomial (Polynomial ℂ)) (hP0 : P ≠ 0)
    (ξ : ℂ⟦X⟧) (hP : Polynomial.aeval ξ P = 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ derivation_taylor_series_1 f = ξ := by
  classical
  have hex : ∃ n, ∃ Q : Polynomial (Polynomial ℂ), Q ≠ 0 ∧ Q.natDegree = n ∧
      Polynomial.aeval ξ Q = 0 := ⟨_, P, hP0, rfl, hP⟩
  obtain ⟨Q, h_ne_zero_368, h_loc_7783, hQ⟩ := Nat.find_spec hex
  refine exists_analytic_of_derivative_ne_zero Q ξ hQ fun hD ↦ ?_
  have exists_weighted_homogeneous_monic_relation : Q.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hQ h_ne_zero_368
    rw [Polynomial.aeval_C, algebra_map_ratfunc_eq_aeval, Polynomial.coe_eq_zero_iff] at hQ
    exact h_ne_zero_368 (by rw [hQ, map_zero])
  have hD0 : Polynomial.derivative Q ≠ 0 :=
    fun h ↦ exists_weighted_homogeneous_monic_relation (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative Q).natDegree < Nat.find hex :=
    h_loc_7783 ▸ Polynomial.natDegree_derivative_lt exists_weighted_homogeneous_monic_relation
  exact Nat.find_min hex hlt ⟨_, hD0, rfl, hD⟩

open WeierstrassCurve

private lemma map_curve_of_j_parameter {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (weierstrass_curve_of_j_parameter j₀ t).map f = weierstrass_curve_of_j_parameter j₀ (f t) := by
  unfold weierstrass_curve_of_j_parameter
  split_ifs <;> ext <;> simp [map_ofNat f]

private lemma parameter_curve_discr_zero_ne_zero (j₀ : ℤ) : (weierstrass_curve_of_j_parameter j₀ (0 : ℂ)).Δ ≠ 0 := by
  unfold weierstrass_curve_of_j_parameter
  split_ifs <;> norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private noncomputable def polynomial_laurent_series_map : Polynomial ℂ →+* LaurentSeries ℂ :=
  (HahnSeries.ofPowerSeries ℤ ℂ).comp (Polynomial.coeToPowerSeries.ringHom)

private lemma polynomial_map_injective : Function.Injective polynomial_laurent_series_map :=
  fun _ _ h ↦ Polynomial.coe_injective ℂ (HahnSeries.ofPowerSeries_injective h)

private lemma laurent_curve_eq_map (j₀ : ℤ) :
    laurent_curve ℂ j₀ =
      (weierstrass_curve_of_j_parameter j₀ (Polynomial.X : Polynomial ℂ)).map polynomial_laurent_series_map := by
  rw [map_curve_of_j_parameter]
  simp [polynomial_laurent_series_map, laurent_curve, HahnSeries.ofPowerSeries_X]

private lemma complex_laurent_curve_discr_ne_zero (j₀ : ℤ) : (laurent_curve ℂ j₀).Δ ≠ 0 := by
  rw [laurent_curve_eq_map, WeierstrassCurve.map_Δ]
  refine (map_ne_zero_iff _ polynomial_map_injective).mpr fun h ↦ parameter_curve_discr_zero_ne_zero j₀ ?_
  have h0 := congrArg (Polynomial.evalRingHom (0 : ℂ)) h
  rw [← WeierstrassCurve.map_Δ, map_curve_of_j_parameter, map_zero] at h0
  simpa using h0

open Classical in
private lemma exists_torsion_coordinate_series (hR : odd_torsion_iff_pre_psi_vanishes) (j₀ : ℤ) (p : ℕ)
    (hp : p.Prime) (five_le_prime_1 : 5 ≤ p) (Q : (laurent_curve ℂ j₀).toAffine.Point) (hQ : Q ≠ 0)
    (hpQ : p • Q = 0) :
    ∃ ξ : ℂ⟦X⟧, Q.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ ξ ∧
      Polynomial.aeval ξ ((weierstrass_curve_of_j_parameter j₀ (Polynomial.X : Polynomial ℂ)).preΨ p) = 0 := by
  set W := weierstrass_curve_of_j_parameter j₀ (Polynomial.X : Polynomial ℂ) with hW
  set Ψ := W.preΨ p with hΨ
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpL : (p : LaurentSeries ℂ) ≠ 0 := by
    rw [← map_natCast polynomial_laurent_series_map]
    exact (map_ne_zero_iff _ polynomial_map_injective).mpr (by exact_mod_cast hp.ne_zero)
  have scaled_root_bound := (hR (LaurentSeries ℂ) (laurent_curve ℂ j₀) Q p (complex_laurent_curve_discr_ne_zero j₀) hodd
    hpL hQ).mp hpQ
  set W' := weierstrass_curve_of_j_parameter j₀ (X : ℂ⟦X⟧) with hW'
  have h_loc_19323 : W'.map (HahnSeries.ofPowerSeries ℤ ℂ) = laurent_curve ℂ j₀ := by
    rw [hW', map_curve_of_j_parameter, HahnSeries.ofPowerSeries_X]
  have hpS : (p : ℂ⟦X⟧) ≠ 0 := by
    rw [← map_natCast (C : ℂ →+* ℂ⟦X⟧)]
    exact (map_ne_zero_iff _ (C_injective)).mpr (by exact_mod_cast hp.ne_zero)
  have hlead : (W'.preΨ p).leadingCoeff = (p : ℂ⟦X⟧) := by
    rw [W'.leadingCoeff_preΨ (n := p) (by exact_mod_cast hpS)]
    have eva_108 : ¬ Even p := Nat.not_even_iff_odd.mpr hodd
    simp [eva_108]
  have hmonic : (Polynomial.C (C ((p : ℂ)⁻¹)) * W'.preΨ p).Monic := by
    refine Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_
    rw [hlead, ← map_natCast (C : ℂ →+* ℂ⟦X⟧), ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero), map_one]
  have halg : algebraMap ℂ⟦X⟧ (LaurentSeries ℂ) = HahnSeries.ofPowerSeries ℤ ℂ :=
    RingHom.ext fun y ↦ by rw [LaurentSeries.coe_algebraMap]
  have hint : IsIntegral ℂ⟦X⟧ (Q.xRep 0) := by
    refine ⟨_, hmonic, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, halg, ← Polynomial.eval_map,
      ← WeierstrassCurve.map_preΨ, h_loc_19323, scaled_root_bound, mul_zero]
  obtain ⟨ξ, hξ⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [halg] at hξ
  refine ⟨ξ, hξ.symm,
    (HahnSeries.ofPowerSeries_injective : Function.Injective (HahnSeries.ofPowerSeries ℤ ℂ)) ?_⟩
  rw [map_zero, ← scaled_root_bound, ← hξ, laurent_curve_eq_map, WeierstrassCurve.map_preΨ,
    Polynomial.eval_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1

private lemma weierstrass_analytic_of_field (hR : odd_torsion_iff_pre_psi_vanishes) :
    laurent_multiple_x_taylor_realization := by
  classical
  intro j₀ p T x₁ _ hp five_le_prime_1 h_loc_11950 _ k matrix_comparison_of_local_data hkp
  have hQ : k • T ≠ 0 := by
    intro h
    have := Nat.le_of_dvd matrix_comparison_of_local_data (h_loc_11950 ▸ addOrderOf_dvd_of_nsmul_eq_zero h)
    omega
  have hpQ : p • (k • T) = 0 := by
    rw [smul_comm, ← h_loc_11950, addOrderOf_nsmul_eq_zero, smul_zero]
  obtain ⟨ξ, hξ, scaled_root_bound⟩ := exists_torsion_coordinate_series hR j₀ p hp five_le_prime_1 (k • T) hQ hpQ
  have hΨ : (weierstrass_curve_of_j_parameter j₀ (Polynomial.X : Polynomial ℂ)).preΨ p ≠ 0 :=
    WeierstrassCurve.preΨ_ne_zero _ (by exact_mod_cast hp.ne_zero)
  obtain ⟨f, hf, h_mem_1235⟩ := exists_analytic_of_algebraic _ hΨ ξ scaled_root_bound
  exact ⟨f, hf, by rw [hξ, h_mem_1235]⟩

theorem weierstrass_analytic_criterion : laurent_multiple_x_taylor_realization :=
  weierstrass_analytic_of_field (elliptic_reduction_criterion weierstrass_curve_condition_holds)

end Corollaries_1
