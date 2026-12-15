import P.ModelLiftingPrinciples_M40020

noncomputable section

open Complex Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Order

variable {ι : Type}

private theorem sum_norm_mul_norm_le (x y : lp (fun _ : ι => ℂ) 2) (s : Finset ι) :
    ∑ i ∈ s, ‖x i‖ * ‖y i‖ ≤ ‖x‖ * ‖y‖ := by
  have hx := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x s
  have hy := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) y s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx hy
  calc ∑ i ∈ s, ‖x i‖ * ‖y i‖ ≤ √(∑ i ∈ s, ‖x i‖ ^ 2) * √(∑ i ∈ s, ‖y i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt s _ _
    _ ≤ √(‖x‖ ^ 2) * √(‖y‖ ^ 2) := by gcongr
    _ = ‖x‖ * ‖y‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private theorem mem_lp_re_conj_mul (x y : lp (fun _ : ι => ℂ) 2) :
    Memℓp (fun i => (starRingEnd ℂ (x i) * y i).re) 1 := by
  have hs : Summable fun i => ‖x i‖ * ‖y i‖ :=
    summable_of_sum_le (fun i => by positivity) (sum_norm_mul_norm_le x y)
  refine (memℓp_gen_iff (by norm_num)).2 ?_
  refine hs.of_nonneg_of_le (fun i => by positivity) fun i => ?_
  simpa using Complex.abs_re_le_norm (starRingEnd ℂ (x i) * y i)

private def lp_real_pairing :
    lp (fun _ : ι => ℂ) 2 →L[ℝ] lp (fun _ : ι => ℂ) 2 →L[ℝ] lp (fun _ : ι => ℝ) 1 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y => ⟨_, mem_lp_re_conj_mul x y⟩)
      (fun x₁ x₂ y => lp.ext <| funext fun i => by simp [add_mul]; rfl)
      (fun c x y => lp.ext <| funext fun i => by simp [mul_assoc])
      (fun x y₁ y₂ => lp.ext <| funext fun i => by simp [mul_add]; rfl)
      (fun c x y => lp.ext <| funext fun i => by simp [mul_left_comm]))
    1 fun x y => by
      refine lp.norm_le_of_forall_sum_le (p := 1) (by norm_num) (by positivity) fun s => ?_
      simp only [ENNReal.toReal_one, Real.rpow_one, one_mul]
      refine (Finset.sum_le_sum fun i _ => ?_).trans (sum_norm_mul_norm_le x y s)
      simpa using Complex.abs_re_le_norm (starRingEnd ℂ (x i) * y i)

private theorem real_pairing_apply (x y : lp (fun _ : ι => ℂ) 2) (i : ι) :
    lp_real_pairing x y i = (starRingEnd ℂ (x i) * y i).re := rfl

private def squared_coordinate_norms (Φ : ℂ → lp (fun _ : ι => ℂ) 2) (w : ℂ) : lp (fun _ : ι => ℝ) 1 :=
  (‖Φ w‖ ^ 2)⁻¹ • lp_real_pairing (Φ w) (Φ w)

private theorem normalized_coordinate_apply (Φ : ℂ → lp (fun _ : ι => ℂ) 2) (w : ℂ) (i : ι) :
    squared_coordinate_norms Φ w i = ‖Φ w i‖ ^ 2 * (‖Φ w‖ ^ 2)⁻¹ := by
  rw [squared_coordinate_norms, lp.coeFn_smul, Pi.smul_apply, real_pairing_apply, Complex.conj_mul', smul_eq_mul,
    mul_comm]
  norm_cast

private theorem fderiv_normalized_coordinate (Φ : ℂ → lp (fun _ : ι => ℂ) 2) {t : ℂ}
    {D : lp (fun _ : ι => ℂ) 2} (hΦ : HasDerivAt Φ D t) (h0 : Φ t ≠ 0) (v : ℂ) (i : ι) :
    fderiv ℝ (squared_coordinate_norms Φ) t v i = 2 / ‖Φ t‖ ^ 2 *
      (v * (starRingEnd ℂ (Φ t i) * (D i - inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ) * Φ t i))).re := by
  have h_analytic_55 : HasFDerivAt Φ ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) D).restrictScalars ℝ) t :=
    hΦ.hasFDerivAt.restrictScalars ℝ
  have hF := h_analytic_55.norm_sq
  have h_mem_2387 : ‖Φ t‖ ^ 2 ≠ 0 := by positivity
  have hinv := (hasDerivAt_inv h_mem_2387).comp_hasFDerivAt t hF
  have hP : HasFDerivAt (squared_coordinate_norms Φ) _ t :=
    hinv.smul ((lp_real_pairing.hasFDerivAt.comp t h_analytic_55).clm_apply h_analytic_55)
  have hi := (lp.evalCLM ℝ (E := fun _ : ι => ℝ) (p := 1) i).hasFDerivAt.comp t hP
  have h_inj_59 : HasDerivAt (fun w => Φ w i) (D i) t :=
    (lp.evalCLM ℂ (E := fun _ : ι => ℂ) (p := 2) i).hasFDerivAt.comp_hasDerivAt t hΦ
  have hq := (h_inj_59.hasFDerivAt.restrictScalars ℝ).norm_sq.mul hinv
  have h_loc_24996 : (⇑(lp.evalCLM ℝ (E := fun _ : ι => ℝ) (p := 1) i) ∘ squared_coordinate_norms Φ) =
      fun w => ‖Φ w i‖ ^ 2 * (‖Φ w‖ ^ 2)⁻¹ := funext fun w => normalized_coordinate_apply Φ w i
  rw [h_loc_24996] at hi
  have key := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hi.unique hq)
  change (lp.evalCLM ℝ (E := fun _ : ι => ℝ) (p := 1) i) (fderiv ℝ (squared_coordinate_norms Φ) t v) = _
  rw [hP.fderiv]
  refine key.trans ?_
  have combine_arithmetic_bounds : inner ℝ (Φ t) (v • D) = (v * inner ℂ (Φ t) D).re := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← inner_smul_right]
    exact (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜 := ℂ) _ _).symm
  set F := ‖Φ t‖ ^ 2 with h_loc_13165
  simp
  rw [combine_arithmetic_bounds, ← h_loc_13165]
  generalize inner ℂ (Φ t) D = μ
  simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
  field_simp
  ring

private theorem finite_sum_projection_bound (Φ : ℂ → lp (fun _ : ι => ℂ) 2) {t : ℂ}
    {D : lp (fun _ : ι => ℂ) 2} (hΦ : HasDerivAt Φ D t) (h0 : Φ t ≠ 0) {L : ℝ}
    (hL : L * ‖Φ t‖ ^ 2 = 4 * ‖D - (inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ)) • Φ t‖ ^ 2)
    (A : Finset ι) :
    (∑ i ∈ A, ‖(⟨fderiv ℝ (squared_coordinate_norms Φ) t 1 i, fderiv ℝ (squared_coordinate_norms Φ) t I i⟩ : ℂ)‖) ^ 2 ≤ L := by
  have hF : 0 < ‖Φ t‖ := norm_pos_iff.2 h0
  have hgi : ∀ i, (D - (inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ)) • Φ t) i =
      D i - inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ) * Φ t i := fun i => rfl
  set g := D - (inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ)) • Φ t with hg
  have h_loc_5629 : ∀ i, ‖(⟨fderiv ℝ (squared_coordinate_norms Φ) t 1 i, fderiv ℝ (squared_coordinate_norms Φ) t I i⟩ : ℂ)‖ =
      2 / ‖Φ t‖ ^ 2 * (‖Φ t i‖ * ‖g i‖) := by
    intro i
    rw [fderiv_normalized_coordinate Φ hΦ h0, fderiv_normalized_coordinate Φ hΦ h0, ← hgi]
    have hc : ‖starRingEnd ℂ (Φ t i) * g i‖ = ‖Φ t i‖ * ‖g i‖ := by
      rw [norm_mul, Complex.norm_conj]
    rw [← hc]
    generalize starRingEnd ℂ (Φ t i) * g i = c
    have hs : (0 : ℝ) ≤ 2 / ‖Φ t‖ ^ 2 := by positivity
    generalize 2 / ‖Φ t‖ ^ 2 = s at hs ⊢
    have aev_102 : (⟨s * (1 * c).re, s * (I * c).re⟩ : ℂ) = (s : ℂ) * starRingEnd ℂ c := by
      apply Complex.ext <;> simp
    rw [aev_102, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hs]
  have hsum : ∑ i ∈ A, ‖(⟨fderiv ℝ (squared_coordinate_norms Φ) t 1 i, fderiv ℝ (squared_coordinate_norms Φ) t I i⟩ : ℂ)‖ ≤
      2 / ‖Φ t‖ ^ 2 * (‖Φ t‖ * ‖g‖) := by
    rw [Finset.sum_congr rfl fun i _ => h_loc_5629 i, ← Finset.mul_sum]
    gcongr
    exact sum_norm_mul_norm_le _ _ A
  have hnn : 0 ≤ ∑ i ∈ A, ‖(⟨fderiv ℝ (squared_coordinate_norms Φ) t 1 i, fderiv ℝ (squared_coordinate_norms Φ) t I i⟩ : ℂ)‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  calc _ ≤ (2 / ‖Φ t‖ ^ 2 * (‖Φ t‖ * ‖g‖)) ^ 2 := pow_le_pow_left₀ hnn hsum 2
    _ = 4 * ‖g‖ ^ 2 / ‖Φ t‖ ^ 2 := by field_simp; ring
    _ = L := by rw [← hL]; field_simp

theorem finite_family_continuity_1 : global_condition_3 := by
  intro h_loc_16225 hLog ι O f hf hz
  obtain ⟨Φ, h_cont_57, hΦ⟩ := h_loc_16225 ι O f hf
  have hO : IsOpen O := hf.1
  have eva_108 : ∀ t ∈ O, Φ t ≠ 0 := by
    intro t ht h
    obtain ⟨i, hi⟩ := hz t ht
    exact hi (by rw [← (hΦ t ht).1 i, h]; rfl)
  have hpos : ∀ t ∈ O, ‖Φ t‖ ^ 2 ≠ 0 := fun t ht => by
    have := norm_pos_iff.2 (eva_108 t ht)
    positivity
  have hsq : ∀ t ∈ O, family_norm_at f t = ‖Φ t‖ ^ 2 := fun t ht => (hΦ t ht).2.symm
  have h_cont_19 : ContDiffOn ℝ 2 Φ O := (h_cont_57.contDiffOn hO).restrict_scalars ℝ
  have hFc : ContDiffOn ℝ 2 (fun w => ‖Φ w‖ ^ 2) O := (contDiff_norm_sq ℝ).comp_contDiffOn h_cont_19
  have exh_100 : ContDiffOn ℝ 2 (fun t => Real.log (family_norm_at f t)) O :=
    (hFc.log hpos).congr fun t ht => by simp only [hsq t ht]
  refine ⟨exh_100, squared_coordinate_norms Φ, ?_, fun t ht => ⟨fun i => ?_, ?_, fun A => ?_⟩⟩
  · exact (hFc.inv hpos).smul ((lp_real_pairing.contDiff.comp_contDiffOn h_cont_19).clm_apply h_cont_19)
  · rw [normalized_coordinate_apply, analytic_component_size, hsq t ht, (hΦ t ht).1 i, div_eq_mul_inv]
  · have hs := lp.hasSum_norm (p := 2) (by norm_num) (Φ t)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
    have hs' := hs.div_const (‖Φ t‖ ^ 2)
    rw [div_self (hpos t ht)] at hs'
    convert hs' using 1
    funext i
    rw [analytic_component_size, hsq t ht, (hΦ t ht).1 i]
  · have exi_115 : (fun w => Real.log (family_norm_at f w)) =ᶠ[𝓝 t] fun w => Real.log (‖Φ w‖ ^ 2) :=
      Filter.eventually_of_mem (hO.mem_nhds ht) fun w hw => by simp only [hsq w hw]
    have h_loc_23120 : etale_solution_det (fun w => Real.log (family_norm_at f w)) t = etale_solution_det (fun w => Real.log (‖Φ w‖ ^ 2)) t := by
      simp only [etale_solution_det, exi_115.fderiv.fderiv_eq]
    rw [h_loc_23120]
    exact finite_sum_projection_bound Φ
      (h_cont_57.differentiableAt (hO.mem_nhds ht)).hasDerivAt (eva_108 t ht)
      (hLog _ Φ t (h_cont_57.analyticAt (hO.mem_nhds ht)) (eva_108 t ht)).2 A

end w_arith.PolynomialLinearAlgebra_1.Order
