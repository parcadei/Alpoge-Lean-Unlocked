module
public import P.ModularMatrix_M26446

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace weierstrass_pole_condition_2

lemma gamma_one_mem_gamma_zero_of_dvd {M N : ℕ} (hMN : M ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    γ ∈ Gamma0 M := by
  have h0 := Gamma1_in_Gamma0 N hγ
  rw [Gamma0_mem, CharP.intCast_eq_zero_iff (ZMod N) N] at h0
  rw [Gamma0_mem, CharP.intCast_eq_zero_iff (ZMod M) M]
  exact (Int.natCast_dvd_natCast.mpr hMN).trans h0

lemma lower_unipotent_mem_gamma_one (N : ℕ) : modular_matrix_2 N ∈ Gamma1 N := by
  rw [Gamma1_mem]
  simp [modular_matrix_2]

lemma lower_unipotent_mul_inversion (N : ℕ) :
    modular_matrix_2 N * ModularGroup.S = ModularGroup.S * ModularGroup.T ^ (-(N : ℤ)) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
    ModularGroup.coe_T_zpow]
  simp only [modular_matrix_2, Matrix.SpecialLinearGroup.coe_mk]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma fourier_series_modular_invariant (hE : weierstrass_period_condition_1) {M N : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hM : 1 ≤ M) (hMN : M ∣ N) (hf : has_fourier_coefficients f a) (τ : ℍ) :
    integral_fourier_series a (modular_matrix_2 N • τ) = integral_fourier_series a τ := by
  obtain ⟨-, -, hper, hlim⟩ := hE M f a hM hf
  have hg : modular_matrix_2 N ∈ Gamma0 M := gamma_one_mem_gamma_zero_of_dvd hMN (lower_unipotent_mem_gamma_one N)
  obtain ⟨l, hl⟩ := hlim ModularGroup.S
  have hT : Filter.Tendsto (fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ') atImInfty atImInfty := by
    have has_fderiv_at_im_of_has_deriv_at : (UpperHalfPlane.im ∘ fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ') =
        UpperHalfPlane.im := by
      funext τ'
      rw [Function.comp_apply, modular_T_zpow_smul]
      simp
    rw [atImInfty, Filter.tendsto_comap_iff, has_fderiv_at_im_of_has_deriv_at]
    exact Filter.tendsto_comap
  have hcomp : (fun τ' : ℍ => integral_fourier_series a (modular_matrix_2 N • ModularGroup.S • τ')) =
      (fun τ' : ℍ => integral_fourier_series a (ModularGroup.S • τ')) ∘
        fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ' := by
    funext τ'
    rw [Function.comp_apply, ← mul_smul, lower_unipotent_mul_inversion, mul_smul]
  have h1 : Filter.Tendsto (fun τ' : ℍ => integral_fourier_series a (modular_matrix_2 N • ModularGroup.S • τ') -
      integral_fourier_series a (ModularGroup.S • τ')) atImInfty (nhds (l - l)) := by
    refine Filter.Tendsto.sub ?_ hl
    rw [hcomp]
    exact hl.comp hT
  have hconst : ∀ τ' : ℍ, integral_fourier_series a (modular_matrix_2 N • ModularGroup.S • τ') -
      integral_fourier_series a (ModularGroup.S • τ') = integral_fourier_series a (modular_matrix_2 N • τ) - integral_fourier_series a τ :=
    fun τ' => hper _ hg _ _
  simp only [hconst, sub_self] at h1
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h1)

lemma q_param_mem_unit_ball (τ : ℍ) : Function.Periodic.qParam 1 (τ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ

lemma countable_integer_q_series_fiber (hE : weierstrass_period_condition_1) {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hf : has_fourier_coefficients f a) (ha : a 1 = 1) (c : ℂ) :
    ({q | integer_q_series a q = c} ∩ Metric.ball 0 1).Countable := by
  obtain ⟨han, has_deriv_at_radial_eval, -, -⟩ := hE M f a hM hf
  rcases han.eqOn_or_eventually_ne_of_preconnected analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected with h | h
  · exfalso
    have house_zero_2 : (f : ℍ → ℂ) = 0 := by
      funext τ
      have hd := has_deriv_at_radial_eval 1 τ
      have hc : (fun z : ℂ => integral_fourier_series a ((1 : SL(2, ℤ)) • ofComplex z)) = fun _ => c := by
        funext z
        exact h (q_param_mem_unit_ball _)
      rw [hc] at hd
      have h0 := hd.unique (hasDerivAt_const _ c)
      simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h0
    have h1 := hf 1
    rw [house_zero_2, qExpansion_zero] at h1
    simp [ha] at h1
  · exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (isDiscrete_of_codiscreteWithin (s := {q | integer_q_series a q = c}) h)

lemma countable_integral_fourier_series_preimage (hE : weierstrass_period_condition_1) {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hf : has_fourier_coefficients f a) (ha : a 1 = 1) (σ : SL(2, ℤ)) {Z : Set ℂ}
    (int_109 : Z.Countable) : {τ : ℍ | integral_fourier_series a (σ • τ) ∈ Z}.Countable := by
  have hS : ({q | integer_q_series a q ∈ Z} ∩ Metric.ball 0 1).Countable := by
    have hU : {q | integer_q_series a q ∈ Z} ∩ Metric.ball 0 1 =
        ⋃ c ∈ Z, ({q | integer_q_series a q = c} ∩ Metric.ball 0 1) := by
      ext q
      simp
    rw [hU]
    exact int_109.biUnion fun c _ => countable_integer_q_series_fiber hE hM hf ha c
  have hinj : Function.Injective fun z : ℂ => 2 * π * Complex.I * z / 1 := by
    intro z w h
    simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h
  have hC : ((fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ)) ⁻¹'
      ({q | integer_q_series a q ∈ Z} ∩ Metric.ball 0 1)).Countable :=
    ((hS.preimage_cexp).preimage hinj).preimage UpperHalfPlane.coe_injective
  have hsub : {τ : ℍ | integral_fourier_series a τ ∈ Z} ⊆ (fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ)) ⁻¹'
      ({q | integer_q_series a q ∈ Z} ∩ Metric.ball 0 1) := fun τ hτ => ⟨hτ, q_param_mem_unit_ball τ⟩
  exact (hC.mono hsub).preimage (MulAction.injective σ)

lemma gamma_zero_fourier_comparison (hE : weierstrass_period_condition_1) (hY : weierstrass_pole_condition_3) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ} (hM : 1 ≤ M)
    (hf : has_fourier_coefficients f a) (ha : a 1 = 1) {γ γ' : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M)
    (hγ' : γ' ∈ Gamma0 M) (hl : integral_fourier_series a (γ • I) - integral_fourier_series a (γ' • I) ∉ L.lattice)
    (ρ : SL(2, ℤ)) :
    {τ : ℍ | weierstrass_uniformization W L (integral_fourier_series a ((γ * ρ) • τ)) =
      weierstrass_uniformization W L (integral_fourier_series a ((γ' * ρ) • τ))}.Countable := by
  obtain ⟨-, -, hper, -⟩ := hE M f a hM hf
  refine (countable_integral_fourier_series_preimage hE hM hf ha (γ' * ρ) ((hY W L).2.2 _ hl)).mono ?_
  intro τ hτ
  simp only [Set.mem_ofPred_eq] at hτ ⊢
  have key : integral_fourier_series a ((γ * ρ) • τ) =
      integral_fourier_series a ((γ' * ρ) • τ) + (integral_fourier_series a (γ • I) - integral_fourier_series a (γ' • I)) := by
    have h1 := hper γ hγ (ρ • τ) I
    have h2 := hper γ' hγ' (ρ • τ) I
    rw [mul_smul, mul_smul]
    linear_combination h1 - h2
  rwa [key] at hτ

lemma fourier_period_pole_relation (hE : weierstrass_period_condition_1) (hY : weierstrass_pole_condition_3) (hH : weierstrass_integral_q_expansion)
    {W : WeierstrassCurve ℤ} {L : PeriodPair} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hΔ : W.Δ ≠ 0) (hL : is_period_pair (W.map (Int.castRingHom ℂ)) L) (hM : 1 ≤ M)
    (hf : has_fourier_coefficients f a) (h_loc_11706 : weierstrass_coefficient_condition_1 W a) :
    upper_half_plane_function_condition fun τ => weierstrass_uniformization (W.map (Int.castRingHom ℂ)) L (integral_fourier_series a τ) := by
  obtain ⟨han, -, -, -⟩ := hE M f a hM hf
  obtain ⟨b, hb⟩ := hH W L a hΔ hL h_loc_11706
  exact ⟨weierstrass_uniformization (W.map (Int.castRingHom ℂ)) L ∘ integer_q_series a, b,
    (hY _ L).1.comp_analyticOnNhd han, fun τ => rfl, hb⟩

end weierstrass_pole_condition_2

open weierstrass_pole_condition_2 in
theorem weierstrass_pole_condition_holds : weierstrass_pole_condition_2 := by
  intro h_loc_6447 h_loc_21587 h_le_5208 hY hH hE
  obtain ⟨C, hC⟩ := h_loc_6447
  refine ⟨16 * |C|, ?_⟩
  intro W L M N f a hΔ hL hN hMN h_loc_11706 hf t δ hδ hinj
  have hM : 1 ≤ M := Nat.pos_of_dvd_of_pos hMN hN
  have ha : a 1 = 1 := h_loc_11706.2.1
  have prime_bound_le : ∀ i, δ i ∈ Gamma0 M := fun i => gamma_one_mem_gamma_zero_of_dvd hMN (hδ i)
  have h_loc_17335 := fourier_period_pole_relation hE hY hH hΔ hL hM hf h_loc_11706
  have h_loc_5945 : ∀ τ : ℍ, weierstrass_uniformization (W.map (Int.castRingHom ℂ)) L (integral_fourier_series a (modular_matrix_2 N • τ)) =
      weierstrass_uniformization (W.map (Int.castRingHom ℂ)) L (integral_fourier_series a τ) := fun τ => by
    rw [fourier_series_modular_invariant hE hM hMN hf τ]
  have h_ne_164 : ∀ i j, i ≠ j → ∀ ρ : SL(2, ℤ),
      {τ : ℍ | weierstrass_uniformization (W.map (Int.castRingHom ℂ)) L (integral_fourier_series a ((δ i * ρ) • τ)) =
        weierstrass_uniformization (W.map (Int.castRingHom ℂ)) L (integral_fourier_series a ((δ j * ρ) • τ))}.Countable :=
    fun i j hij ρ => gamma_zero_fourier_comparison hE hY hM hf ha (prime_bound_le i) (prime_bound_le j)
      (fun h => hij (hinj i j h)) ρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have exh_100 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have h_loc_3885 : C * (N : ℝ) ^ 2 * Real.log (2 * N) ≤ |C| * (N : ℝ) ^ 2 * Real.log (2 * N) := by
    have hpos : 0 ≤ (N : ℝ) ^ 2 * Real.log (2 * N) := by positivity
    have := mul_le_mul_of_nonneg_right (le_abs_self C) hpos
    linarith
  by_cases polynomial_valuation_data : 5 ≤ N
  · obtain ⟨w, h_loc_14257, h_mem_2377, h_arg_13484⟩ := h_loc_21587 N polynomial_valuation_data
    obtain ⟨s, hs, h_arg_10704⟩ := h_le_5208 N hN
    have hbound := hC N w _ hN h_loc_14257 h_loc_17335 (fun τ => h_mem_2377 _ (lower_unipotent_mem_gamma_one N) τ)
      h_loc_5945 (Fin t × s) (fun p => δ p.1 * p.2) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at hbound
      have hs' : (N : ℝ) ^ 2 ≤ 8 * s.card := by exact_mod_cast hs
      have e1 : (t : ℝ) * N ^ 2 ≤ 8 * ((t : ℝ) * s.card) := by
        have := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
        linarith
      have key : (t : ℝ) * N ^ 2 ≤ (8 * |C| * Real.log (2 * N)) * N ^ 2 := by linarith
      have ht := le_of_mul_le_mul_right key (by positivity)
      have := mul_nonneg (abs_nonneg C) exh_100
      linarith
    · rintro ⟨i, σ⟩ ⟨j, σ'⟩ eva_108
      by_cases hσ : σ = σ'
      · subst hσ
        have hij : i ≠ j := fun h => eva_108 (by rw [h])
        exact (h_ne_164 i j hij σ).mono fun τ hτ => hτ.2
      · have hρ : σ.1 * (σ'.1)⁻¹ ∉ Gamma1 N ∧ -(σ.1 * (σ'.1)⁻¹) ∉ Gamma1 N := by
          constructor
          · exact fun h => hσ (Subtype.ext (h_arg_10704 _ σ.2 _ σ'.2 (Or.inl h)))
          · exact fun h => hσ (Subtype.ext (h_arg_10704 _ σ.2 _ σ'.2 (Or.inr h)))
        refine ((h_arg_13484 _ hρ.1 hρ.2).preimage (MulAction.injective σ'.1)).mono fun τ hτ => ?_
        have h1 := hτ.1
        simp only [mul_smul, h_mem_2377 _ (hδ i), h_mem_2377 _ (hδ j)] at h1
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [mul_smul, inv_smul_smul]
        exact h1
  · have polynomial_relations : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hbound := hC N _ _ hN h_loc_17335 h_loc_17335 h_loc_5945 h_loc_5945 (Fin t) δ ?_
    · rw [Fintype.card_fin] at hbound
      have hsq : (N : ℝ) ^ 2 ≤ 16     := by nlinarith
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg (abs_nonneg C) exh_100)
      linarith
    · intro i j hij
      exact (h_ne_164 i j hij 1).mono  fun τ hτ => by simpa using hτ.1

end Corollaries_1
