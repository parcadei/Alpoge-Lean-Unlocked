import Mathlib
import P.ProjCompSmulAdd_M24072
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Filter Topology

theorem exists_analytic_local_inverse_2 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : E → F) (a : E) (e : E ≃L[ℂ] F) (hf : AnalyticAt ℂ f a)
    (hd : fderiv ℂ f a = (e : E →L[ℂ] F)) :
    ∃ ψ : F → E, AnalyticAt ℂ ψ (f a) ∧ (∀ᶠ y in 𝓝 a, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f a), f (ψ z) = z := by
  have hs : HasStrictFDerivAt f (e : E →L[ℂ] F) a := hd ▸ hf.hasStrictFDerivAt
  obtain ⟨p, hp⟩ := hf
  refine ⟨hs.localInverse f e a, ?_, hs.eventually_left_inverse, hs.eventually_right_inverse⟩
  have h1 : p 1 = (continuousMultilinearCurryFin1 ℂ E F).symm e := by
    rw [← hd, hp.fderiv_eq]; simp
  exact ⟨_, (hs.toOpenPartialHomeomorph f).hasFPowerSeriesAt_symm
    hs.mem_toOpenPartialHomeomorph_source hp h1⟩

theorem exists_analytic_local_inverse_3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (f : E → E) (a : E) (hf : AnalyticAt ℂ f a) (hi : Function.Injective (fderiv ℂ f a)) :
    ∃ ψ : E → E, AnalyticAt ℂ ψ (f a) ∧ (∀ᶠ y in 𝓝 a, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f a), f (ψ z) = z := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let e : E ≃L[ℂ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℂ f a : E →ₗ[ℂ] E) hi).toContinuousLinearEquiv
  exact exists_analytic_local_inverse_2 f a e hf (by ext x; rfl)

theorem analytic_differential_of_local_inverse : analytic_local_inverse_criterion := by
  intro κ _ φ v hφ hi
  exact exists_analytic_local_inverse_3 φ v hφ hi

theorem analytic_at_mv_polynomial_eval_4 {d : Type} [Fintype d] (c : MvPolynomial d ℂ) (w : d → ℂ) :
    AnalyticAt ℂ (fun w : d → ℂ => MvPolynomial.eval w c) w := by
  induction c using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun w : d → ℂ => w i) w :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt w
    simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul hi

theorem analytic_at_nested_polynomial_eval {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (q : (d → ℂ) × ℂ) :
    AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => residue_weighted_subobject P q.1 q.2) q := by
  have h : (fun q : (d → ℂ) × ℂ => residue_weighted_subobject P q.1 q.2) = fun q =>
      ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i := by
    funext q
    simp only [residue_weighted_subobject, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [h]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := q) (Finset.range (P.natDegree + 1))
    (f := fun i (q : (d → ℂ) × ℂ) => MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i)
    (fun i _ => ((analytic_at_mv_polynomial_eval_4 (P.coeff i) q.1).comp analyticAt_fst).mul (analyticAt_snd.pow i))
  convert this using 1
  funext q
  simp [Finset.sum_apply]

theorem uniformized_torsion_subgroup_1 : uniformized_torsion_subgroup := by
  intro d _ P wei_121 frame_residual h0 h1
  have h_mem_281 := analytic_at_nested_polynomial_eval P
  have h_analytic_5 : AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => (q.1, residue_weighted_subobject P q.1 q.2)) (wei_121, frame_residual) :=
    analyticAt_fst.prod (h_mem_281 _)
  have hL := (h_mem_281 (wei_121, frame_residual)).differentiableAt.hasFDerivAt
  have h_cont_57 := (hasFDerivAt_fst (𝕜 := ℂ) (p := (wei_121, frame_residual))).prodMk hL
  have hcomp : (fderiv ℂ (fun q : (d → ℂ) × ℂ => residue_weighted_subobject P q.1 q.2) (wei_121, frame_residual)).comp
      (ContinuousLinearMap.inr ℂ (d → ℂ) ℂ) =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (residue_weighted_subobject (Polynomial.derivative P) wei_121 frame_residual) := by
    have A := hL.comp frame_residual (hasFDerivAt_prodMk_right wei_121 frame_residual)
    have B := ((Polynomial.map (MvPolynomial.eval wei_121) P).hasDerivAt frame_residual).hasFDerivAt
    refine A.unique ?_
    have e1 : ((fun q : (d → ℂ) × ℂ => residue_weighted_subobject P q.1 q.2) ∘ fun y : ℂ => (wei_121, y)) =
        fun y => (Polynomial.map (MvPolynomial.eval wei_121) P).eval y := by
      funext y; rfl
    have e2 : residue_weighted_subobject (Polynomial.derivative P) wei_121 frame_residual =
        (Polynomial.map (MvPolynomial.eval wei_121) P).derivative.eval frame_residual := by
      simp only [residue_weighted_subobject, Polynomial.derivative_map]
    rw [e1, e2]
    exact B
  have hinj : Function.Injective
      (fderiv ℂ (fun q : (d → ℂ) × ℂ => (q.1, residue_weighted_subobject P q.1 q.2)) (wei_121, frame_residual)) := by
    rw [h_cont_57.fderiv, injective_iff_map_eq_zero]
    intro v wed_100
    have hv1 : v.1 = 0 := congrArg Prod.fst wed_100
    have polynomial_span_condition_holds : (fderiv ℂ (fun q : (d → ℂ) × ℂ => residue_weighted_subobject P q.1 q.2) (wei_121, frame_residual)) v = 0 :=
      congrArg Prod.snd wed_100
    have hv' : v = (0, v.2) := Prod.ext hv1 rfl
    have h3 := congrArg (fun L : ℂ →L[ℂ] ℂ => L v.2) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul] at h3
    rw [← hv', polynomial_span_condition_holds] at h3
    have h4 : v.2 = 0 := by
      rcases mul_eq_zero.1 h3.symm with h | h
      · exact h
      · exact absurd h h1
    exact Prod.ext hv1 h4
  obtain ⟨ψ, h_arg_1994, hleft, hright⟩ := exists_analytic_local_inverse_3 _ (wei_121, frame_residual) h_analytic_5 hinj
  have h_loc_3015 : ((wei_121, (0 : ℂ)) : (d → ℂ) × ℂ) =
      (fun q : (d → ℂ) × ℂ => (q.1, residue_weighted_subobject P q.1 q.2)) (wei_121, frame_residual) := by
    simp [h0]
  have h_analytic_21 : AnalyticAt ℂ ψ (wei_121, 0) := by rw [h_loc_3015]; exact h_arg_1994
  have h_loc_4847 : ∀ᶠ z in 𝓝 ((wei_121, 0) : (d → ℂ) × ℂ), ((ψ z).1, residue_weighted_subobject P (ψ z).1 (ψ z).2) = z := by
    rw [h_loc_3015]; exact hright
  have h_loc_6245 : AnalyticAt ℂ (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) wei_121 :=
    analyticAt_id.prod analyticAt_const
  refine ⟨fun w => (ψ (w, 0)).2, analyticAt_snd.comp (h_analytic_21.comp_of_eq h_loc_6245 rfl), ?_, ?_, ?_⟩
  · have h_loc_19828 : ψ (wei_121, 0) = (wei_121, frame_residual) := by
      rw [h_loc_3015]; exact hleft.self_of_nhds
    show (ψ (wei_121, 0)).2 = frame_residual
    rw [h_loc_19828]
  · have ht : Tendsto (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) (𝓝 wei_121) (𝓝 (wei_121, 0)) :=
      h_loc_6245.continuousAt.tendsto
    filter_upwards [ht.eventually h_loc_4847] with w hw
    have hw1 : (ψ (w, 0)).1 = w := congrArg Prod.fst hw
    have exists_norm_reduction : residue_weighted_subobject P (ψ (w, 0)).1 (ψ (w, 0)).2 = 0 := congrArg Prod.snd hw
    rw [hw1] at exists_norm_reduction
    exact exists_norm_reduction
  · filter_upwards [hleft] with q hq h_loc_3991
    have hq' : ψ (q.1, 0) = q := by rw [← h_loc_3991]; exact hq
    exact (congrArg Prod.snd hq').symm

end SiegelGeometry.holds_for_admissible_forms
