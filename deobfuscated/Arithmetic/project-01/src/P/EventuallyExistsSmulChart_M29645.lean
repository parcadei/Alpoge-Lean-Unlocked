import P.AnalyticLocalSection_M37608
import P.EvalSmulOfHomogeneous_M19806

noncomputable section

open Metric Set Filter Topology

namespace w_arith.Hyperbolic_1.finite_projective_image_cover

variable {N n : ℕ}

private lemma mul_vec_surjective_of_independent_rows {k : ℕ} (g : Fin k → Space_1 N)
    (hg : LinearIndependent ℂ g) : Function.Surjective (Matrix.of g).mulVecLin := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have h := Matrix.rank_eq_finrank_span_row (Matrix.of g)
  unfold Matrix.rank at h
  rw [h, Module.finrank_fin_fun]
  exact (finrank_span_eq_card hg).trans (Fintype.card_fin k)

private lemma has_strict_fderiv_at_polynomial_system {k : ℕ} (P : Fin k → MvPolynomial (Fin N) ℂ) (y : Space_1 N) :
    HasStrictFDerivAt (fun z : Space_1 N => fun a => MvPolynomial.eval z (P a))
      (LinearMap.toContinuousLinearMap (Matrix.of fun a => prime_factors_at_chart (P a) y).mulVecLin) y := by
  rw [hasStrictFDerivAt_pi']
  intro a
  obtain ⟨L, hL, h_loc_24748⟩ := AnalyticMaps.exists_strict_fderiv_eval_dot_product (P a) y
  convert hL using 1
  ext v
  simp [h_loc_24748, Matrix.mulVec]

private lemma cone_derivative_mem_opposite (C : Cone N n) (χ : Space_1 n → Space_1 N) (t₀ : Space_1 n)
    (hfr : C.IntegralDifferentialBasis (χ t₀) (first_jet_vectors χ t₀)) (dt : Space_1 n) : C.HomogeneousOppositeMap (χ t₀) (fderiv ℂ χ t₀ dt) := by
  intro j
  have hdt : dt = ∑ i, dt i • drop_nonpos_of_zero_direction i := by
    ext l
    simp [drop_nonpos_of_zero_direction, Pi.single_apply]
  rw [hdt, map_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := hfr.2.1 i.succ j
  simp only [first_jet_vectors, Fin.cons_succ] at this
  rw [map_smul, dotProduct_smul, this, smul_zero]

theorem eventually_exists_smul_chart (C : Cone N n) (χ : Space_1 n → Space_1 N) (t₀ : Space_1 n) (hχ : AnalyticAt ℂ χ t₀)
    (hF : ∀ᶠ t in 𝓝 t₀, C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t)) :
    ∀ W ∈ 𝓝 t₀, ∀ᶠ z in 𝓝[C.homogeneous_system_of_integral_extension] χ t₀, ∃ t ∈ W, ∃ c : ℂ, z = c • χ t := by
  intro W hW
  have hfr : C.IntegralDifferentialBasis (χ t₀) (first_jet_vectors χ t₀) := hF.self_of_nhds
  have hy : χ t₀ ∈ C.homogeneous_system_of_integral_extension := hfr.1
  obtain ⟨μ, hμ, -⟩ := C.smooth (χ t₀) hy.1 hy.2
  let G : Matrix (Fin C.order_2) (Fin N) ℂ := Matrix.of fun a => prime_factors_at_chart (C.eqn (μ a)) (χ t₀)
  let F : Space_1 N → Space_1 C.order_2 := fun z a => MvPolynomial.eval z (C.eqn (μ a))
  have h_diff_80 : HasStrictFDerivAt F (LinearMap.toContinuousLinearMap G.mulVecLin) (χ t₀) :=
    has_strict_fderiv_at_polynomial_system _ _
  obtain ⟨U, hU⟩ := G.mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (mul_vec_surjective_of_independent_rows _ hμ))
  have hGU : ∀ w, G.mulVec (U w) = w := fun w => LinearMap.congr_fun hU w
  have h_loc_16763 : ∀ v, C.HomogeneousOppositeMap (χ t₀) v → G.mulVec v = 0 := fun v wed_100 => funext fun a => wed_100 (μ a)
  have field_condition_of_dehomogenization_1 : C.HomogeneousOppositeMap (χ t₀) (χ t₀) := by simpa [first_jet_vectors] using hfr.2.1 0
  have hdt : ∀ dt : Space_1 n, fderiv ℂ χ t₀ dt = ∑ i, dt i • fderiv ℂ χ t₀ (drop_nonpos_of_zero_direction i) := by
    intro dt
    conv_lhs => rw [show dt = ∑ i, dt i • drop_nonpos_of_zero_direction i by ext l; simp [drop_nonpos_of_zero_direction, Pi.single_apply]]
    simp [map_sum, map_smul]
  let E := ℂ × Space_1 n × Space_1 C.order_2
  let h_loc_10410 : E →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (Space_1 n × Space_1 C.order_2)
  let h_loc_23256 : E →L[ℂ] Space_1 n :=
    (ContinuousLinearMap.fst ℂ (Space_1 n) (Space_1 C.order_2)).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let h_loc_5821 : E →L[ℂ] Space_1 C.order_2 :=
    (ContinuousLinearMap.snd ℂ (Space_1 n) (Space_1 C.order_2)).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let U' : Space_1 C.order_2 →L[ℂ] Space_1 N := LinearMap.toContinuousLinearMap U
  let Θ : E → Space_1 N := fun p => p.1 • χ p.2.1 + U' p.2.2
  let p₀ : E := (1, t₀, 0)
  let scale_eq_1 : E →L[ℂ] Space_1 N := (fderiv ℂ χ t₀).comp h_loc_23256 + h_loc_10410.smulRight (χ t₀) + U'.comp h_loc_5821
  have hΘ : HasStrictFDerivAt Θ scale_eq_1 p₀ := by
    have h2 : HasStrictFDerivAt (fun p : E => χ p.2.1) ((fderiv ℂ χ t₀).comp h_loc_23256) p₀ :=
      hχ.hasStrictFDerivAt.comp p₀ h_loc_23256.hasStrictFDerivAt
    have h3 : HasStrictFDerivAt Θ
        (h_loc_10410 p₀ • (fderiv ℂ χ t₀).comp h_loc_23256 + h_loc_10410.smulRight (χ p₀.2.1) + U'.comp h_loc_5821) p₀ :=
      (h_loc_10410.hasStrictFDerivAt.fun_smul h2).add (U'.comp h_loc_5821).hasStrictFDerivAt
    refine h3.congr_fderiv ?_
    rw [show h_loc_10410 p₀ = 1 from rfl, one_smul]
  have h_loc_14068 : ∀ bounded_polynomial_projection dt iterated_directional_deriv, scale_eq_1 (bounded_polynomial_projection, dt, iterated_directional_deriv) = fderiv ℂ χ t₀ dt + bounded_polynomial_projection • χ t₀ + U iterated_directional_deriv := by
    intro bounded_polynomial_projection dt iterated_directional_deriv
    simp only [scale_eq_1, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply]
    rfl
  have h_loc_4665 : ∀ bounded_polynomial_projection dt iterated_directional_deriv, G.mulVec (scale_eq_1 (bounded_polynomial_projection, dt, iterated_directional_deriv)) = iterated_directional_deriv := by
    intro bounded_polynomial_projection dt iterated_directional_deriv
    rw [h_loc_14068, Matrix.mulVec_add, Matrix.mulVec_add, h_loc_16763 _ (cone_derivative_mem_opposite C χ t₀ hfr dt),
      Matrix.mulVec_smul, h_loc_16763 _ field_condition_of_dehomogenization_1, hGU]
    simp
  have hinj : Function.Injective scale_eq_1 := by
    refine (injective_iff_map_eq_zero scale_eq_1).2 ?_
    rintro ⟨bounded_polynomial_projection, dt, iterated_directional_deriv⟩ h
    have hw : iterated_directional_deriv = 0 := by rw [← h_loc_4665 bounded_polynomial_projection dt iterated_directional_deriv, h, Matrix.mulVec_zero]
    subst hw
    rw [h_loc_14068, map_zero, add_zero, hdt] at h
    have hsum : ∑ i, (Fin.cons bounded_polynomial_projection dt : Fin (n + 1) → ℂ) i • first_jet_vectors χ t₀ i = 0 := by
      rw [Fin.sum_univ_succ]
      simpa [first_jet_vectors, add_comm] using h
    have hz := Fintype.linearIndependent_iff.1 hfr.2.2 _ hsum
    have hc : bounded_polynomial_projection = 0 := by simpa using hz 0
    have ht : dt = 0 := funext fun i => by simpa using hz i.succ
    subst hc
    subst ht
    rfl
  have hdim : Module.finrank ℂ E = Module.finrank ℂ (Space_1 N) := by
    have := C.dim
    simp only [E, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    omega
  let e : E ≃L[ℂ] Space_1 N :=
    (LinearMap.linearEquivOfInjective (scale_eq_1 : E →ₗ[ℂ] Space_1 N) hinj hdim).toContinuousLinearEquiv
  have h_loc_6977 : HasStrictFDerivAt Θ (e : E →L[ℂ] Space_1 N) p₀ := hΘ.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have h_loc_23552 : Θ p₀ = χ t₀ := by simp [Θ, p₀]
  have is_unit_of_matrix_base_change : map Θ (𝓝 p₀) = 𝓝 (χ t₀) := h_loc_23552 ▸ h_loc_6977.map_nhds_eq_of_equiv
  let Λ : E → E := fun p => (p.1, p.2.1, F (Θ p))
  have hΛ : HasStrictFDerivAt Λ ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) p₀ := by
    have h_cont_86 : HasStrictFDerivAt F (LinearMap.toContinuousLinearMap G.mulVecLin) (Θ p₀) := by
      rw [h_loc_23552]; exact h_diff_80
    have h := h_loc_10410.hasStrictFDerivAt.prodMk (h_loc_23256.hasStrictFDerivAt.prodMk (h_cont_86.comp p₀ hΘ))
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨bounded_polynomial_projection, dt, iterated_directional_deriv⟩ => ?_
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, h_loc_4665]
    rfl
  let P := hΛ.toOpenPartialHomeomorph Λ
  have hsrc : P.source ∈ 𝓝 p₀ := P.open_source.mem_nhds hΛ.mem_toOpenPartialHomeomorph_source
  have htend : Tendsto (fun p : E => p.2.1) (𝓝 p₀) (𝓝 t₀) := h_loc_23256.continuous.tendsto p₀
  have hlo_168 : ∀ᶠ p in 𝓝 p₀, p ∈ P.source ∧ p.2.1 ∈ W ∧ χ p.2.1 ∈ C.homogeneous_system_of_integral_extension :=
    (Filter.eventually_of_mem hsrc fun _ h => h).and
      (htend.eventually ((Filter.eventually_of_mem hW fun _ h => h).and (hF.mono fun _ h => h.1)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hlo_168
  have h_loc_2541 : Θ '' ball p₀ ε ∈ 𝓝 (χ t₀) := is_unit_of_matrix_base_change ▸ image_mem_map (ball_mem_nhds p₀ hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h_loc_2541] with z hz hzC
  obtain ⟨⟨c, t, w⟩, hp, rfl⟩ := hz
  have hp' : ((c, t, 0) : E) ∈ ball p₀ ε := by
    rw [mem_ball] at hp ⊢
    refine lt_of_le_of_lt ?_ hp
    simp only [Prod.dist_eq, dist_self, p₀]
    exact max_le_max le_rfl (max_le_max le_rfl dist_nonneg)
  obtain ⟨hs, h_le_4259, h_le_6820⟩ := hball hp
  obtain ⟨hs', -, -⟩ := hball hp'
  have h_loc_11836 : Λ (c, t, w) = Λ (c, t, 0) := by
    have h1 : F (Θ (c, t, w)) = 0 := funext fun a => hzC.2 (μ a)
    have h2 : F (Θ (c, t, 0)) = 0 := by
      funext a
      obtain ⟨d, hd⟩ := C.homogeneous (μ a)
      simp only [F, Θ, map_zero, add_zero]
      rw [AnalyticMaps.eval_smul_of_homogeneous hd, h_le_6820.2 (μ a), mul_zero]
      rfl
    simp only [Λ, h1, h2]
  have heq := P.injOn hs hs' h_loc_11836
  have hw : w = 0 := congrArg (fun p : E => p.2.2) heq
  subst hw
  exact ⟨t, h_le_4259, c, by simp [Θ]⟩

end w_arith.Hyperbolic_1.finite_projective_image_cover
