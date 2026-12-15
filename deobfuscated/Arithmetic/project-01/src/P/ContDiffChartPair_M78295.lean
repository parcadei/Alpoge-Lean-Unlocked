module
public import P.ContinuousDifferentialCondition_M81803
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Filter Topology

private theorem cont_diff_polynomial_eval {σ : Type} [Fintype σ] {n : WithTop ℕ∞}
    (p : MvPolynomial σ ℂ) : ContDiff ℂ n (fun x : σ → ℂ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private theorem polynomial_evaluation_eq_sum {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) :
    chart_pair_evaluation F s y = ∑ i ∈ Finset.range (F.natDegree + 1), eval s (F.coeff i) * y ^ i := by
  unfold chart_pair_evaluation
  rw [Polynomial.eval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _))]
  simp [Polynomial.coeff_map]

private theorem cont_diff_chart_pair {d : ℕ} {n : WithTop ℕ∞}
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ n (fun p : (Fin d → ℂ) × ℂ => chart_pair_evaluation F p.1 p.2) := by
  simp_rw [polynomial_evaluation_eq_sum]
  exact ContDiff.sum fun i _ => ((cont_diff_polynomial_eval _).comp contDiff_fst).mul (contDiff_snd.pow i)

private theorem fderiv_eval_vertical_1 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y t : ℂ) :
    fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => chart_pair_evaluation F p.1 p.2) (s, y) (0, t) =
      t * (F.map (MvPolynomial.eval s)).derivative.eval y := by
  have hF : HasFDerivAt (fun p : (Fin d → ℂ) × ℂ => chart_pair_evaluation F p.1 p.2)
      (fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => chart_pair_evaluation F p.1 p.2) (s, y)) (s, y) :=
    ((cont_diff_chart_pair (n := 1) F).differentiable one_ne_zero _).hasFDerivAt
  have hl : HasDerivAt (fun z : ℂ => (s, z)) ((0 : Fin d → ℂ), (1 : ℂ)) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
  have h2 : HasDerivAt ((fun p : (Fin d → ℂ) × ℂ => chart_pair_evaluation F p.1 p.2) ∘ fun z => (s, z))
      ((F.map (MvPolynomial.eval s)).derivative.eval y) y := by
    simpa only [Function.comp_def, chart_pair_evaluation] using
      Polynomial.hasDerivAt (F.map (MvPolynomial.eval s)) y
  have h1 := (hF.comp_hasDerivAt y hl).unique h2
  have ht : ((0 : Fin d → ℂ), t) = t • ((0 : Fin d → ℂ), (1 : ℂ)) := by simp
  rw [ht, map_smul, smul_eq_mul, h1]

private theorem exists_neighborhood_chart_fiber_injective {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s₀ : Fin d → ℂ) (y₀ : ℂ) (hsep : (F.map (MvPolynomial.eval s₀)).Separable)
    (scaled_root_bound : chart_pair_evaluation F s₀ y₀ = 0) :
    ∃ W ∈ 𝓝 (s₀, y₀), ∀ p ∈ W, ∀ q ∈ W, p.1 = q.1 → chart_pair_evaluation F p.1 p.2 = 0 →
      chart_pair_evaluation F q.1 q.2 = 0 → p = q := by
  set G := fun p : (Fin d → ℂ) × ℂ => chart_pair_evaluation F p.1 p.2 with h_loc_7129
  set Ψ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun p => (p.1, G p)
  have hG : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
    ((cont_diff_chart_pair (n := 1) F).differentiable one_ne_zero _).hasFDerivAt
  set L := (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ).prod (fderiv ℂ G (s₀, y₀))
  have hΨ : HasFDerivAt Ψ L (s₀, y₀) := hasFDerivAt_fst.prodMk hG
  have has_deriv_at_radial_eval : (F.map (MvPolynomial.eval s₀)).derivative.eval y₀ ≠ 0 :=
    hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) scaled_root_bound
  have h_inj_4 : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, t⟩ hw
    have hu : u = 0 := congrArg Prod.fst hw
    subst hu
    have h2 : fderiv ℂ G (s₀, y₀) (0, t) = 0 := congrArg Prod.snd hw
    rw [h_loc_7129, fderiv_eval_vertical_1] at h2
    simp [(mul_eq_zero.1 h2).resolve_right has_deriv_at_radial_eval]
  let e := ((L : (Fin d → ℂ) × ℂ →ₗ[ℂ] (Fin d → ℂ) × ℂ).linearEquivOfInjective h_inj_4
    rfl).toContinuousLinearEquiv
  have he : (e : (Fin d → ℂ) × ℂ →L[ℂ] (Fin d → ℂ) × ℂ) = L :=
    ContinuousLinearMap.ext fun _ => rfl
  have hc : ContDiff ℂ 1 Ψ := contDiff_fst.prodMk (cont_diff_chart_pair F)
  have hs : HasStrictFDerivAt Ψ (e : (Fin d → ℂ) × ℂ →L[ℂ] (Fin d → ℂ) × ℂ) (s₀, y₀) :=
    hc.contDiffAt.hasStrictFDerivAt' (he ▸ hΨ) one_ne_zero
  refine ⟨(hs.toOpenPartialHomeomorph Ψ).source,
    (hs.toOpenPartialHomeomorph Ψ).open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source,
    fun p hp q hq h1 hp0 tan_101 => (hs.toOpenPartialHomeomorph Ψ).injOn hp hq ?_⟩
  show Ψ p = Ψ q
  exact Prod.ext h1 (hp0.trans tan_101.symm)

public theorem continuous_differential_condition_holds : continuous_differential_condition_5 := by
  intro ι _ P h d 𝒢 hpres E _ _ _ hdim Φ V w₀ hV hw₀ hΦ hinj int_109 hdisc
  obtain ⟨-, -, -, -, -, hF, hnum, -, hsep⟩ := hpres
  have hVn : V ∈ 𝓝 w₀ := hV.mem_nhds hw₀
  have h_loc_4054 : ContDiff ℂ 1 𝒢.exists_embedding_tensor_retraction := contDiff_pi.2 fun j => cont_diff_polynomial_eval (𝒢.coord j)
  have h_loc_15155 : ContDiff ℂ 1 (fun x : ι → ℂ => eval x 𝒢.sep) := cont_diff_polynomial_eval _
  have h_analytic_2 : ContDiffAt ℂ 1 Φ w₀ := hΦ.contDiffAt hVn
  have h_cont_57 : HasFDerivAt Φ (fderiv ℂ Φ w₀) w₀ := (h_analytic_2.differentiableAt one_ne_zero).hasFDerivAt
  set Φ' := fderiv ℂ Φ w₀
  set c : E → Fin d → ℂ := fun w => 𝒢.exists_embedding_tensor_retraction (Φ w)
  set σ : E → ℂ := fun w => eval (Φ w) 𝒢.sep
  set s₀ := 𝒢.exists_embedding_tensor_retraction (Φ w₀)
  set y₀ := eval (Φ w₀) 𝒢.sep
  have hc' : HasFDerivAt c ((fderiv ℂ 𝒢.exists_embedding_tensor_retraction (Φ w₀)).comp Φ') w₀ :=
    ((h_loc_4054.differentiable one_ne_zero _).hasFDerivAt).comp w₀ h_cont_57
  set c' := (fderiv ℂ 𝒢.exists_embedding_tensor_retraction (Φ w₀)).comp Φ'
  have hσ' : HasFDerivAt σ ((fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ') w₀ :=
    ((h_loc_15155.differentiable one_ne_zero _).hasFDerivAt).comp w₀ h_cont_57
  set σ' := (fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ'
  have hgd : HasFDerivAt (fun w => (c w, σ w)) (c'.prod σ') w₀ := hc'.prodMk hσ'
  have h_inj_144 : Function.Injective c' := by
    rw [injective_iff_map_eq_zero]
    intro v wed_100
    set G := fun p : (Fin d → ℂ) × ℂ => chart_pair_evaluation 𝒢.eqn p.1 p.2 with h_loc_7129
    have hG : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
      ((cont_diff_chart_pair (n := 1) 𝒢.eqn).differentiable one_ne_zero _).hasFDerivAt
    have h1 := hG.comp w₀ hgd
    have h0 : HasFDerivAt (G ∘ fun w => (c w, σ w)) (0 : E →L[ℂ] ℂ) w₀ :=
      (hasFDerivAt_const (0 : ℂ) w₀).congr_of_eventuallyEq
        (eventually_of_mem hVn fun w hw => hF _ (int_109 w hw))
    have h2 := congrArg (fun L : E →L[ℂ] ℂ => L v) (h1.unique h0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, wed_100,
      zero_apply] at h2
    rw [h_loc_7129, fderiv_eval_vertical_1] at h2
    have has_deriv_at_radial_eval : (𝒢.eqn.map (MvPolynomial.eval s₀)).derivative.eval y₀ ≠ 0 :=
      (hsep _ hdisc).eval₂_derivative_ne_zero (RingHom.id ℂ) (hF _ (int_109 w₀ hw₀))
    have h_loc_8803 : σ' v = 0 := (mul_eq_zero.1 h2).resolve_right has_deriv_at_radial_eval
    apply hinj
    rw [map_zero]
    funext i
    set rational_matrix_algebra_extension_condition := fun p : (Fin d → ℂ) × ℂ => chart_pair_evaluation (𝒢.auxiliary_variable_polynomial_transform i) p.1 p.2
    have h_ne_zero_631 : HasFDerivAt rational_matrix_algebra_extension_condition (fderiv ℂ rational_matrix_algebra_extension_condition (s₀, y₀)) (s₀, y₀) :=
      ((cont_diff_chart_pair (n := 1) (𝒢.auxiliary_variable_polynomial_transform i)).differentiable one_ne_zero _).hasFDerivAt
    have hR := h_ne_zero_631.comp w₀ hgd
    have hD : HasFDerivAt (fun w => eval (c w) 𝒢.scaled_ball_mean_le_integral)
        ((fderiv ℂ (fun s : Fin d → ℂ => eval s 𝒢.scaled_ball_mean_le_integral) s₀).comp c') w₀ :=
      (((cont_diff_polynomial_eval (n := 1) 𝒢.scaled_ball_mean_le_integral).differentiable one_ne_zero _).hasFDerivAt).comp
        w₀ hc'
    have hL := hD.mul (hasFDerivAt_pi'.1 h_cont_57 i)
    have heq : (fun w => eval (c w) 𝒢.scaled_ball_mean_le_integral * Φ w i) =ᶠ[𝓝 w₀] fun w => rational_matrix_algebra_extension_condition (c w, σ w) := by
      filter_upwards [hD.continuousAt.eventually_ne hdisc, hVn] with w h_loc_18223 hwV
      exact (hnum _ (int_109 w hwV) h_loc_18223).2 i
    have h3 := congrArg (fun L : E →L[ℂ] ℂ => L v) ((hL.congr_of_eventuallyEq heq.symm).unique hR)
    simp only [add_apply, smul_apply, Prod.mk_zero_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply,
      wed_100, h_loc_8803, map_zero, smul_eq_mul, mul_zero, add_zero] at h3
    simpa using (mul_eq_zero.1 h3).resolve_left hdisc
  have hle : Module.finrank ℂ E ≤ d := by
    simpa using LinearMap.finrank_le_finrank_of_injective (f := (c' : E →ₗ[ℂ] Fin d → ℂ)) h_inj_144
  let e := ((c' : E →ₗ[ℂ] Fin d → ℂ).linearEquivOfInjective h_inj_144
    (by simp only [Module.finrank_fin_fun]; omega)).toContinuousLinearEquiv
  have he : (e : E →L[ℂ] Fin d → ℂ) = c' := ContinuousLinearMap.ext fun _ => rfl
  have h_loc_24499 : ContDiffAt ℂ 1 c w₀ := h_loc_4054.contDiffAt.comp w₀ h_analytic_2
  have hcs : HasStrictFDerivAt c (e : E →L[ℂ] Fin d → ℂ) w₀ :=
    h_loc_24499.hasStrictFDerivAt' (he ▸ hc') one_ne_zero
  obtain ⟨W, hW, h_le_4685⟩ := exists_neighborhood_chart_fiber_injective 𝒢.eqn s₀ y₀ (hsep _ hdisc) (hF _ (int_109 w₀ hw₀))
  set U := V ∩ (fun w => (c w, σ w)) ⁻¹' W
  have hU : U ∈ 𝓝 w₀ := inter_mem hVn (hgd.continuousAt.preimage_mem_nhds hW)
  have hN : c '' U ∈ 𝓝 s₀ := by
    rw [← hcs.map_nhds_eq_of_equiv]
    exact image_mem_map hU
  have hxd : ContinuousAt (fun x : ι → ℂ => eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral) (Φ w₀) :=
    ((cont_diff_polynomial_eval (n := 1) 𝒢.scaled_ball_mean_le_integral).continuous.comp h_loc_4054.continuous).continuousAt
  refine ⟨((fun x => (𝒢.exists_embedding_tensor_retraction x, eval x 𝒢.sep)) ⁻¹' W ∩ 𝒢.exists_embedding_tensor_retraction ⁻¹' (c '' U)) ∩
      {x | eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0},
    inter_mem (inter_mem
      ((h_loc_4054.continuous.prodMk h_loc_15155.continuous).continuousAt.preimage_mem_nhds hW)
      (h_loc_4054.continuous.continuousAt.preimage_mem_nhds hN)) (hxd.eventually_ne hdisc), ?_⟩
  rintro x ⟨h_loc_21712, ⟨hxW, h_loc_6434⟩, hxd⟩
  obtain ⟨w, ⟨hwV, h_loc_7434⟩, h_loc_8932⟩ := h_loc_6434
  have hpq := h_le_4685 _ hxW _ h_loc_7434 h_loc_8932.symm (hF x h_loc_21712) (hF _ (int_109 w hwV))
  have hs : eval x 𝒢.sep = eval (Φ w) 𝒢.sep := congrArg Prod.snd hpq
  have h_loc_1331 : 𝒢.exists_embedding_tensor_retraction (Φ w) = 𝒢.exists_embedding_tensor_retraction x := h_loc_8932
  refine ⟨w, hwV, funext fun i => ?_⟩
  have e1 := (hnum x h_loc_21712 hxd).2 i
  have e2 := (hnum (Φ w) (int_109 w hwV) (h_loc_1331 ▸ hxd)).2 i
  rw [h_loc_1331, ← hs, ← e1] at e2
  exact mul_left_cancel₀ hxd e2

end w_arith.AbelianHeights_1
