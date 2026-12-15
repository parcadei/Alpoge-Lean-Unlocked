import P.AnalyticLocalSection_M37608
import P.EvalSmulOfHomogeneous_M19806
import P.ExistsIndependentMinor_M63188

noncomputable section

open Metric Set Filter Topology

namespace w_arith.Hyperbolic_1.AnalyticNeighborhood_2

variable {N n : ℕ}

theorem exists_curve_with_lifted_first_jet_basis (C : Cone N n) {y : Space_1 N} (V : Fin n → Space_1 N)
    (hV : C.IntegralDifferentialBasis y (Fin.cons y V)) : ∃ χ : Space_1 n → Space_1 N, AnalyticAt ℂ χ 0 ∧
      first_jet_vectors χ 0 = Fin.cons y V ∧ ∀ᶠ t in 𝓝 0, C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t) := by
  classical
  obtain ⟨hy, h_ne_131, h_ne_5⟩ := hV
  obtain ⟨μ, hμ, hloc⟩ := PolynomialFamily.membership_of_selected_equations C hy
  let g : Fin C.order_2 → Space_1 N := fun a => prime_factors_at_chart (C.eqn (μ a)) y
  let F : Space_1 N → Space_1 C.order_2 := fun z a => MvPolynomial.eval z (C.eqn (μ a))
  choose L hL h_loc_21703 using fun a => AnalyticMaps.exists_strict_fderiv_eval_dot_product (C.eqn (μ a)) y
  have hF : HasStrictFDerivAt F (ContinuousLinearMap.pi L) y := hasStrictFDerivAt_pi.2 hL
  obtain ⟨U₀, hU₀⟩ := (Matrix.of g).mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (PolynomialFamily.mul_vec_surjective_of_independent_rows_1 g hμ))
  let U : Space_1 C.order_2 →L[ℂ] Space_1 N := LinearMap.toContinuousLinearMap U₀
  have hLU : ∀ w, ContinuousLinearMap.pi L (U w) = w := by
    intro w
    funext a
    have h := congr_fun (LinearMap.congr_fun hU₀ w) a
    simpa [h_loc_21703, Matrix.mulVec, U, g] using h
  let A : Space_1 n →L[ℂ] Space_1 N := ∑ j, (ContinuousLinearMap.proj j).smulRight (V j)
  have hA : ∀ t, A t = ∑ j, t j • V j := fun t => by simp [A]
  have h_loc_14464 : ∀ t, ContinuousLinearMap.pi L (A t) = 0 := by
    intro t
    funext a
    have hT : ∀ j, prime_factors_at_chart (C.eqn (μ a)) y ⬝ᵥ V j = 0 := fun j => by
      simpa using h_ne_131 j.succ (μ a)
    simp [hA, map_sum, map_smul, h_loc_21703, hT]
  let Φ' : Space_1 n × Space_1 C.order_2 →L[ℂ] Space_1 N :=
    A.comp (ContinuousLinearMap.fst ℂ _ _) + U.comp (ContinuousLinearMap.snd ℂ _ _)
  let Φ : Space_1 n × Space_1 C.order_2 → Space_1 N := fun p => y + Φ' p
  have hΦ : ∀ p, HasStrictFDerivAt Φ Φ' p := fun p => Φ'.hasStrictFDerivAt.const_add y
  have h_loc_3015 : Φ 0 = y := by simp [Φ]
  let Λ : Space_1 n × Space_1 C.order_2 → Space_1 n × Space_1 C.order_2 := fun p => (p.1, F (Φ p))
  have hF0 : HasStrictFDerivAt F (ContinuousLinearMap.pi L) (Φ 0) := by rw [h_loc_3015]; exact hF
  have h_cont_51 : HasStrictFDerivAt Λ ((ContinuousLinearMap.fst ℂ _ _).prod ((ContinuousLinearMap.pi L).comp Φ')) 0 :=
    hasStrictFDerivAt_fst.prodMk (hF0.comp 0 (hΦ 0))
  let e := ContinuousLinearEquiv.refl ℂ (Space_1 n × Space_1 C.order_2)
  have local_valuation_transfer_of_variable_family : (ContinuousLinearMap.fst ℂ (Space_1 n) (Space_1 C.order_2)).prod ((ContinuousLinearMap.pi L).comp Φ') =
      (e : (Space_1 n × Space_1 C.order_2) →L[ℂ] (Space_1 n × Space_1 C.order_2)) := by
    refine ContinuousLinearMap.ext fun p => Prod.ext rfl ?_
    simp [Φ', h_loc_14464, hLU, e]
  have hΛ : HasStrictFDerivAt Λ (e : (Space_1 n × Space_1 C.order_2) →L[ℂ] (Space_1 n × Space_1 C.order_2)) 0 := local_valuation_transfer_of_variable_family ▸ h_cont_51
  have h_lt_369 : F y = 0 := funext fun a => hy.2 (μ a)
  have h_le_3902 : Λ 0 = 0 := by simp [Λ, h_loc_3015, h_lt_369]
  let P := hΛ.toOpenPartialHomeomorph Λ
  have hs : (0 : Space_1 n × Space_1 C.order_2) ∈ P.source := hΛ.mem_toOpenPartialHomeomorph_source
  have ht : (0 : Space_1 n × Space_1 C.order_2) ∈ P.target := by
    simpa [h_le_3902] using hΛ.image_mem_toOpenPartialHomeomorph_target
  have hP0 : P.symm 0 = 0 := by
    have := P.left_inv hs
    simpa [P, h_le_3902] using this
  have h_analytic_22 : AnalyticAt ℂ Λ 0 := by
    refine analyticAt_fst.prod ?_
    have hFa : AnalyticAt ℂ F (Φ 0) := AnalyticAt.pi fun a => AnalyticMaps.analytic_at_mv_polynomial_eval_1 _ _
    exact hFa.comp (analyticAt_const.add (Φ'.analyticAt _))
  have hsymm : AnalyticAt ℂ P.symm 0 := by
    refine P.analyticAt_symm (i := e) ht ?_ ?_
    · simpa [hP0, P] using h_analytic_22
    · simpa [hP0, P] using hΛ.hasFDerivAt.fderiv
  let χ : Space_1 n → Space_1 N := fun t => Φ (P.symm (t, 0))
  have h_loc_19828 : ((0 : Space_1 n), (0 : Space_1 C.order_2)) = 0 := rfl
  have combine_arithmetic_bounds : Tendsto (fun t : Space_1 n => (t, (0 : Space_1 C.order_2))) (𝓝 0) (𝓝 0) := by
    rw [← h_loc_19828]
    exact (continuous_id.prodMk (continuous_const (y := (0 : Space_1 C.order_2)))).tendsto (0 : Space_1 n)
  have h_analytic_42 : AnalyticAt ℂ (fun t : Space_1 n => (t, (0 : Space_1 C.order_2))) 0 := analyticAt_id.prod analyticAt_const
  have hψ : AnalyticAt ℂ (fun t : Space_1 n => P.symm (t, 0)) 0 :=
    AnalyticAt.comp (g := P.symm) (f := fun t : Space_1 n => (t, (0 : Space_1 C.order_2))) (x := 0) hsymm h_analytic_42
  have h_loc_21700 : AnalyticAt ℂ χ 0 := (analyticAt_const.add (Φ'.analyticAt _)).comp hψ
  have h_le_4882 : χ 0 = y := by
    show Φ (P.symm ((0 : Space_1 n), (0 : Space_1 C.order_2))) = y
    rw [Prod.mk_zero_zero, hP0, h_loc_3015]
  have hinv : HasStrictFDerivAt P.symm (e.symm : (Space_1 n × Space_1 C.order_2) →L[ℂ] (Space_1 n × Space_1 C.order_2)) 0 := by
    have := hΛ.to_localInverse
    rw [h_le_3902] at this
    exact this
  have h_loc_20979 : HasFDerivAt (fun t : Space_1 n => P.symm (t, 0))
      ((e.symm : (Space_1 n × Space_1 C.order_2) →L[ℂ] (Space_1 n × Space_1 C.order_2)).comp
        (ContinuousLinearMap.inl ℂ (Space_1 n) (Space_1 C.order_2))) 0 :=
    have h1 : HasFDerivAt P.symm (e.symm : (Space_1 n × Space_1 C.order_2) →L[ℂ] (Space_1 n × Space_1 C.order_2))
        ((ContinuousLinearMap.inl ℂ (Space_1 n) (Space_1 C.order_2)) 0) := hinv.hasFDerivAt
    h1.comp (0 : Space_1 n) (ContinuousLinearMap.inl ℂ (Space_1 n) (Space_1 C.order_2)).hasFDerivAt
  have hD : HasFDerivAt χ (Φ'.comp ((e.symm : (Space_1 n × Space_1 C.order_2) →L[ℂ] (Space_1 n × Space_1 C.order_2)).comp
      (ContinuousLinearMap.inl ℂ (Space_1 n) (Space_1 C.order_2)))) 0 :=
    (hΦ _).hasFDerivAt.comp (0 : Space_1 n) h_loc_20979
  have h_loc_14253 : first_jet_vectors χ 0 = Fin.cons y V := by
    unfold first_jet_vectors
    rw [h_le_4882, hD.fderiv]
    congr 1
    funext j
    simp [Φ', e, hA, drop_nonpos_of_zero_direction, Pi.single_apply, ite_smul]
  have hT : ∀ᶠ t in 𝓝 (0 : Space_1 n), ((t, (0 : Space_1 C.order_2)) ∈ P.target) :=
    combine_arithmetic_bounds.eventually (P.open_target.mem_nhds ht)
  have h_loc_4150 : ∀ᶠ t in 𝓝 (0 : Space_1 n), F (χ t) = 0 := hT.mono fun t h_loc_16547 => by
    have := P.right_inv h_loc_16547
    exact congrArg Prod.snd this
  have h_ne_zero_439 : Tendsto χ (𝓝 0) (𝓝 y) := h_le_4882 ▸ h_loc_21700.continuousAt.tendsto
  have h_mem_1423 : ∀ᶠ t in 𝓝 (0 : Space_1 n), χ t ∈ C.homogeneous_system_of_integral_extension :=
    ((h_ne_zero_439.eventually hloc).and h_loc_4150).mono fun t h => h.1 fun a => congrFun h.2 a
  have hcont : ContinuousAt (fun t => first_jet_vectors χ t) 0 := by
    refine continuousAt_pi.2 fun a => ?_
    refine Fin.cases ?_ (fun i => ?_) a
    · simpa [first_jet_vectors] using h_loc_21700.continuousAt
    · simpa [first_jet_vectors] using h_loc_21700.fderiv.continuousAt.clm_apply continuousAt_const
  have h_loc_6367 : ∀ᶠ t in 𝓝 (0 : Space_1 n), LinearIndependent ℂ (first_jet_vectors χ t) := by
    have h1 := hcont.tendsto
    rw [h_loc_14253] at h1
    exact h1.eventually h_ne_5.eventually
  refine ⟨χ, h_loc_21700, h_loc_14253, ?_⟩
  filter_upwards [h_mem_1423.eventually_nhds, h_loc_21700.eventually_analyticAt, h_loc_6367] with t ht global_bound_of_local_estimates hli
  refine ⟨ht.self_of_nhds, fun a => ?_, hli⟩
  refine Fin.cases ?_ (fun i => ?_) a
  · intro j
    obtain ⟨d, hd⟩ := C.homogeneous j
    simp only [first_jet_vectors, Fin.cons_zero]
    rw [AnalyticMaps.gradient_dot_eq_degree_mul_eval hd, (ht.self_of_nhds).2 j, mul_zero]
  · intro j
    obtain ⟨h_le_3440, h_loc_4113, h_arg_11165⟩ := AnalyticMaps.exists_strict_fderiv_eval_dot_product (C.eqn j) (χ t)
    have h1 : HasFDerivAt (fun s => MvPolynomial.eval (χ s) (C.eqn j)) (h_le_3440.comp (fderiv ℂ χ t)) t :=
      h_loc_4113.hasFDerivAt.comp t global_bound_of_local_estimates.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun s => MvPolynomial.eval (χ s) (C.eqn j)) (0 : Space_1 n →L[ℂ] ℂ) t :=
      (hasFDerivAt_const (0 : ℂ) t).congr_of_eventuallyEq (ht.mono fun s hs => hs.2 j)
    have h3 := congrArg (fun D : Space_1 n →L[ℂ] ℂ => D (drop_nonpos_of_zero_direction i)) (h1.unique h2)
    simp only [first_jet_vectors, Fin.cons_succ]
    rw [← h_arg_11165]
    simpa using h3

end w_arith.Hyperbolic_1.AnalyticNeighborhood_2
