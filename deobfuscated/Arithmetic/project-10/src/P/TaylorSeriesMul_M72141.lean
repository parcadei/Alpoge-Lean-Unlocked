module
public import P.ModularMatrix_M26446

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold

namespace weierstrass_order_condition_1

open FormalMultilinearSeries in
theorem one_le_fourier_radius {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) :
    1 ≤ (ofScalars ℂ c).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  lift r to NNReal using hr.ne_top
  have hq : ‖((r : ℝ) : ℂ)‖ < 1 := by simpa using hr
  have tan_101 : ((r : ℝ) : ℂ) ≠ 0 := by simpa using hr0
  let τ : ℍ := ⟨Function.Periodic.invQParam 1 (r : ℝ),
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq tan_101⟩
  have hτ : Function.Periodic.qParam 1 (τ : ℂ) = ((r : ℝ) : ℂ) :=
    Function.Periodic.qParam_right_inv one_ne_zero tan_101
  have hs := (hf τ).summable.norm
  rw [hτ] at hs
  apply le_radius_of_summable
  simpa [norm_mul, mul_comm, mul_left_comm, mul_assoc] using hs

open FormalMultilinearSeries in
theorem has_fpower_series_on_unit_ball {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) :
    HasFPowerSeriesOnBall (ofScalarsSum c) (ofScalars ℂ c) 0 1 :=
  ((ofScalars ℂ c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le (one_le_fourier_radius hf))).mono zero_lt_one
    (one_le_fourier_radius hf)

open FormalMultilinearSeries in
theorem of_scalars_sum_q_param {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) (τ : ℍ) :
    ofScalarsSum c (Function.Periodic.qParam 1 τ) = f τ := by
  rw [ofScalars_sum_eq]
  simpa [smul_eq_mul] using (hf τ).tsum_eq

open FormalMultilinearSeries in
theorem iterated_deriv_zero_div_factorial {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) (n : ℕ) :
    iteratedDeriv n (ofScalarsSum c) 0 / n.factorial = c n := by
  have h1 := (has_fpower_series_on_unit_ball hf).hasFPowerSeriesAt
  have h2 := h1.analyticAt.hasFPowerSeriesAt
  simpa using congr_arg (fun p ↦ FormalMultilinearSeries.coeff p n)
    (h2.eq_formalMultilinearSeries h1)

theorem taylor_series_mul_1 {φ ψ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (hψ : AnalyticAt ℂ ψ 0) :
    PowerSeries.mk (fun n ↦ iteratedDeriv n (φ * ψ) 0 / n.factorial) =
      PowerSeries.mk (fun n ↦ iteratedDeriv n φ 0 / n.factorial) *
        PowerSeries.mk (fun n ↦ iteratedDeriv n ψ 0 / n.factorial) := by
  ext n
  simp only [PowerSeries.coeff_mk, iteratedDeriv_mul hφ.contDiffAt hψ.contDiffAt,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

open FormalMultilinearSeries in
theorem integral_fourier_quotient_expansion {b g : ℕ → ℤ} {f e : ℍ → ℂ} (hg0 : g 0 = 1)
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ (b n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ))
    (he : ∀ τ : ℍ, HasSum (fun n ↦ (g n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (e τ)) :
    upper_half_plane_function_condition fun τ ↦ f τ / e τ := by
  set F := ofScalarsSum (E := ℂ) fun n ↦ (b n : ℂ)
  set G := ofScalarsSum (E := ℂ) fun n ↦ (g n : ℂ)
  have hF := has_fpower_series_on_unit_ball hf
  have hG := has_fpower_series_on_unit_ball he
  have hF0 : AnalyticAt ℂ F 0 := hF.analyticAt
  have hne_106 : AnalyticAt ℂ G 0 := hG.analyticAt
  have h_loc_3456 : G 0 = 1 := by
    have h0 := iterated_deriv_zero_div_factorial he 0
    rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hg0, Int.cast_one] at h0
    exact h0
  have h_loc_18931 : G 0 ≠ 0 := by rw [h_loc_3456]; exact one_ne_zero
  have hu0 : AnalyticAt ℂ (F / G) 0 := hF0.div hne_106 h_loc_18931
  let SeparatingRingProjections : PowerSeries ℤ := PowerSeries.mk b
  let local_subgroup_bound : PowerSeries ℤ := PowerSeries.mk g
  have h_loc_4408 : local_subgroup_bound * local_subgroup_bound.invOfUnit 1 = 1 := PowerSeries.mul_invOfUnit _ _ (by simp [local_subgroup_bound, hg0])
  let A := PowerSeries.mk fun n ↦ iteratedDeriv n (F / G) 0 / n.factorial
  have hmul : F / G * G =ᶠ[nhds 0] F := by
    filter_upwards [hne_106.continuousAt.eventually_ne h_loc_18931] with q hq
    simp [div_mul_cancel₀ _ hq]
  have h_loc_19004 : PowerSeries.map (Int.castRingHom ℂ) SeparatingRingProjections =
      PowerSeries.mk fun n ↦ iteratedDeriv n (F / G * G) 0 / n.factorial := by
    ext n
    simp only [SeparatingRingProjections, PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
    rw [hmul.iteratedDeriv_eq n]
    exact (iterated_deriv_zero_div_factorial hf n).symm
  have h_loc_7814 : PowerSeries.map (Int.castRingHom ℂ) local_subgroup_bound =
      PowerSeries.mk fun n ↦ iteratedDeriv n G 0 / n.factorial := by
    ext n
    simp only [local_subgroup_bound, PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
    exact (iterated_deriv_zero_div_factorial he n).symm
  have hBA : PowerSeries.map (Int.castRingHom ℂ) SeparatingRingProjections =
      A * PowerSeries.map (Int.castRingHom ℂ) local_subgroup_bound := by
    rw [h_loc_19004, h_loc_7814, taylor_series_mul_1 hu0 hne_106]
  have hA : A = PowerSeries.map (Int.castRingHom ℂ) (SeparatingRingProjections * local_subgroup_bound.invOfUnit 1) := by
    rw [map_mul, hBA, mul_assoc, ← map_mul, h_loc_4408, map_one, mul_one]
  refine ⟨F / G, fun n ↦ PowerSeries.coeff n (SeparatingRingProjections * local_subgroup_bound.invOfUnit 1), ?_, fun τ ↦ ?_, ?_⟩
  · have hball : Metric.ball (0 : ℂ) 1 ⊆ Metric.eball 0 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one]
    exact (show AnalyticOnNhd ℂ F (Metric.ball 0 1) from
      fun z hz ↦ hF.analyticAt_of_mem (hball hz)).meromorphicOn.div
      (show AnalyticOnNhd ℂ G (Metric.ball 0 1) from
        fun z hz ↦ hG.analyticAt_of_mem (hball hz)).meromorphicOn
  · simp [of_scalars_sum_q_param hf, of_scalars_sum_q_param he, F, G]
  · filter_upwards [hu0.hasFPowerSeriesAt.eventually_hasSum] with q hq
    have hc : ∀ n, iteratedDeriv n (F / G) 0 / n.factorial =
        ((PowerSeries.coeff n (SeparatingRingProjections * local_subgroup_bound.invOfUnit 1) : ℤ) : ℂ) := fun n ↦ by
      have h := congr_arg (PowerSeries.coeff n) hA
      rw [PowerSeries.coeff_map] at h
      simpa [A] using h
    simpa [ofScalars_apply_eq, hc, mul_comm] using hq

theorem countable_zeros_of_mdiff {f : ℍ → ℂ} (hf : MDiff f) (eva_108 : ∃ τ, f τ ≠ 0) :
    {τ | f τ = 0}.Countable := by
  have han : AnalyticOnNhd ℂ (f ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet
  rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_halfSpace_im_gt 0).isPreconnected with h | h
  · obtain ⟨τ, hτ⟩ := eva_108
    exact absurd (by simpa using h τ.im_pos) hτ
  · have hc : ({z | (f ∘ ofComplex) z = 0} ∩ {z : ℂ | 0 < z.im}).Countable :=
      (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
        (isDiscrete_of_codiscreteWithin h)
    refine (hc.preimage UpperHalfPlane.coe_injective).mono fun τ hτ ↦ ?_
    exact ⟨by simpa using hτ, τ.im_pos⟩

theorem mdiff_of_q_expansion {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) : MDiff f := by
  have hF := has_fpower_series_on_unit_ball hf
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := fun z ↦ FormalMultilinearSeries.ofScalarsSum c
    (Function.Periodic.qParam 1 z)) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hq : ‖Function.Periodic.qParam 1 z‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos hz
    have hq' : Function.Periodic.qParam 1 z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one]
      simpa using hq
    refine ((hF.analyticAt_of_mem hq').differentiableAt.comp z ?_).differentiableWithinAt
    unfold Function.Periodic.qParam
    fun_prop
  · simpa [ofComplex_apply_of_im_pos hz] using
      (of_scalars_sum_q_param hf ⟨z, hz⟩).symm

theorem div_transform_of_slash_invariant (f e : ℍ → ℂ) (γ : SL(2, ℤ)) (he : e ∣[(4 : ℤ)] γ = e) (τ : ℍ) :
    f (γ • τ) / e (γ • τ) = (f ∣[(4 : ℤ)] γ) τ / e τ := by
  have h := congr_fun he τ
  rw [ModularForm.SL_slash_apply] at h ⊢
  rw [← h, mul_div_mul_right _ _ (zpow_ne_zero _ (denom_ne_zero _ _))]

theorem has_sum_eisenstein_weight_four (τ : ℍ) :
    HasSum (fun n ↦ ((if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ) : ℤ) : ℂ) *
      Function.Periodic.qParam 1 τ ^ n) (ModularForm.E₄ τ) := by
  set Γ := (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by simp [Γ]
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  convert ModularForm.hasSum_qExpansion ModularForm.E₄ one_pos hΓ τ using 3 with n
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) (by decide) n]
  split_ifs
  · simp
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
    push_cast
    norm_num

end weierstrass_order_condition_1

open weierstrass_order_condition_1 in
theorem weierstrass_order_condition_holds : weierstrass_order_condition_1 := by
  rintro ⟨κ, hκ, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ hstab M hM
  obtain ⟨b, hb⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad M hM
  set leibniz_defect_le_1 := level_modular_function M
  have h_ne_zero_608 : ∀ γ : SL(2, ℤ), ⇑ModularForm.E₄ ∣[(4 : ℤ)] γ = ModularForm.E₄ := fun γ ↦ by
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn ModularForm.E₄ _ ⟨γ, rfl⟩
  have aeval_smul_of_homogeneous_2 : ∀ (γ : SL(2, ℤ)) (τ : ℍ), κ * leibniz_defect_le_1 (γ • τ) / ModularForm.E₄ (γ • τ) =
      κ * (leibniz_defect_le_1 ∣[(4 : ℤ)] γ) τ / ModularForm.E₄ τ := fun γ τ ↦ by
    rw [div_transform_of_slash_invariant (fun τ ↦ κ * leibniz_defect_le_1 τ) _ γ (h_ne_zero_608 γ) τ]
    simp [ModularForm.SL_slash_apply, mul_assoc]
  have h_mem_1342 : MDiff leibniz_defect_le_1 := by
    have h := (mdifferentiable_const (c := κ⁻¹)).mul (mdiff_of_q_expansion hb)
    convert h using 1
    funext τ
    simp [hκ]
  refine ⟨fun τ ↦ κ * leibniz_defect_le_1 τ / ModularForm.E₄ τ,
    integral_fourier_quotient_expansion (by simp) hb has_sum_eisenstein_weight_four, fun γ hγ τ ↦ ?_, fun γ hγ hγ' ↦ ?_⟩
  · have hγs : leibniz_defect_le_1 ∣[(4 : ℤ)] γ = leibniz_defect_le_1 := (hstab M hM γ).mpr (Or.inl hγ)
    beta_reduce
    rw [aeval_smul_of_homogeneous_2, hγs]
  · have eva_108 : leibniz_defect_le_1 ∣[(4 : ℤ)] γ ≠ leibniz_defect_le_1 := fun h ↦ ((hstab M hM γ).mp h).elim hγ hγ'
    have h₁ := countable_zeros_of_mdiff (ModularFormClass.holo ModularForm.E₄) (by
      by_contra! h
      exact EisensteinSeries.E_ne_zero (k := 4) (by norm_num) (by decide)
        (ModularForm.ext h))
    have h₂ := countable_zeros_of_mdiff (f := leibniz_defect_le_1 ∣[(4 : ℤ)] γ - leibniz_defect_le_1)
      ((show MDiff (leibniz_defect_le_1 ∣[(4 : ℤ)] γ) by
        rw [ModularForm.SL_slash]; exact h_mem_1342.slash _ _).sub h_mem_1342) (by
        by_contra! h
        exact eva_108 (funext fun τ ↦ sub_eq_zero.mp (h τ)))
    refine (h₁.union h₂).mono fun τ hτ ↦ ?_
    by_cases h0 : ModularForm.E₄ τ = 0
    · exact Or.inl h0
    · refine Or.inr (sub_eq_zero.mpr ?_)
      have hτ' : κ * (leibniz_defect_le_1 ∣[(4 : ℤ)] γ) τ / ModularForm.E₄ τ = κ * leibniz_defect_le_1 τ / ModularForm.E₄ τ := by
        simpa only [Set.mem_ofPred_eq, aeval_smul_of_homogeneous_2] using hτ
      exact mul_left_cancel₀ hκ ((div_left_inj' h0).mp hτ')

end Corollaries_1
