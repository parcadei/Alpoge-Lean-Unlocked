import Mathlib
import P.PolynomialAtlasHypotheses_M98368

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.P

open Filter Topology

noncomputable section

namespace ComplexAnalyticFunctions

def analytic_atlas (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : Pol_101 := ⟨((g : ℂ → ℂ) : period_function_space), g, hg, rfl⟩

theorem analytic_representative_eventually_eq (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : fif_100 (analytic_atlas g hg) =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (period_function_coe_eq (analytic_atlas g hg))

theorem ev_analytic_germ (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : ev (analytic_atlas g hg) = g 0 := rfl

theorem ev_eq_representative_zero (f : Pol_101) : ev f = fif_100 f 0 := by
  show Germ.valueRingHom (f : period_function_space) = fif_100 f 0
  rw [← period_function_coe_eq f]
  rfl

theorem differential_cover_transform (f : Pol_101) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ fif_100 f =ᶠ[𝓝 0] g ∧ g 0 = ev f := by
  obtain ⟨g, hg, h⟩ := period_map_apply_of_mem f
  exact ⟨g, hg, h, by rw [ev_eq_representative_zero]; exact h.eq_of_nhds.symm⟩

theorem germ_eq_zero_of_eventually_zero (f : Pol_101) (h : fif_100 f =ᶠ[𝓝 0] 0) : f = 0 := by
  apply Subtype.ext
  rw [← period_function_coe_eq f]
  exact Germ.coe_eq.mpr h

theorem not_eventually_zero_of_germ_ne_zero (f : Pol_101) (hf : f ≠ 0) (g : ℂ → ℂ) (hg : fif_100 f =ᶠ[𝓝 0] g) :
    ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
  intro hz
  apply hf
  apply germ_eq_zero_of_eventually_zero
  filter_upwards [hg, hz] with s a b
  rw [Pi.zero_apply, a, b]

theorem eventually_eq_comp_pow (e : ℕ+) (y : Pol_101) : fif_100 (exists_integral_tuple_nonvanishing e y) =ᶠ[𝓝 0] fun s => fif_100 y (s ^ (e : ℕ)) := by
  apply Germ.coe_eq.mp
  rw [period_function_coe_eq]
  show period_function_endomorphism e (y : period_function_space) = _
  rw [← period_function_coe_eq y]
  rfl

theorem tendsto_complex_pow_zero (N : ℕ) (hN : N ≠ 0) : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 ((0 : ℂ) ^ N)) := (continuous_pow N).tendsto 0
  rwa [zero_pow hN] at h

theorem analytic_at_comp_power (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (k : ℕ) (hk : k ≠ 0) :
    AnalyticAt ℂ (fun s => w (s ^ k)) 0 :=
  hw.comp_of_eq (analyticAt_id.pow k) (by simp [hk])

theorem local_implicit_function_estimate (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) (k : ℕ) (hk : k ≠ 0) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ w 0 ≠ 0 ∧ ∀ s, w s ^ k = g s := by
  have key : ∀ s, (g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹)) ^ k = g s := by
    intro s
    rw [mul_pow, Complex.cpow_nat_inv_pow _ hk, Complex.cpow_nat_inv_pow _ hk]
    field_simp
  refine ⟨fun s => g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹), ?_, ?_, key⟩
  · apply analyticAt_const.mul
    apply AnalyticAt.cpow (hg.div analyticAt_const h0) analyticAt_const
    show g 0 / g 0 ∈ Complex.slitPlane
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  · intro hz
    apply h0
    rw [← key 0]
    simp only at hz
    rw [hz, zero_pow hk]

theorem exists_analytic_root_after_pow (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) (k : ℕ)
    (hk : k ≠ 0) :
    ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧ ∀ᶠ s in 𝓝 0, y s ^ k = g (s ^ k) := by
  have hT := tendsto_complex_pow_zero k hk
  by_cases hz : ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0
  · refine ⟨fun _ => 0, analyticAt_const, rfl, ?_⟩
    filter_upwards [hT.eventually hz] with s hs
    rw [hs, zero_pow hk]
  · obtain ⟨j, w, hw, hw0, h_loc_18451⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have hj : j ≠ 0 := by
      rintro rfl
      have h1 := h_loc_18451.self_of_nhds
      rw [h0, sub_zero, pow_zero, one_smul] at h1
      exact hw0 h1.symm
    obtain ⟨r, hr, -, hrk⟩ := local_implicit_function_estimate _ (analytic_at_comp_power w hw k hk)
      (by simpa [zero_pow hk] using hw0) k hk
    refine ⟨fun s => s ^ j * r s, (analyticAt_id.pow j).mul hr, by simp [hj], ?_⟩
    filter_upwards [hT.eventually h_loc_18451] with s hs
    rw [hs, mul_pow, hrk s]
    simp only [sub_zero, smul_eq_mul]
    ring

theorem exists_analytic_uniformizer (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0)
    (eva_108 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = 0 ∧ deriv H 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, h s = H s ^ n := by
  obtain ⟨n, u, hu, hu0, h_le_3400⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr eva_108
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := h_le_3400.self_of_nhds
    rw [h0, sub_zero, pow_zero, one_smul] at h1
    exact hu0 h1.symm
  obtain ⟨v, wed_100, height_cons_one_le_sum, h_loc_21870⟩ := local_implicit_function_estimate u hu hu0 n hn
  refine ⟨n, hn, fun s => s * v s, analyticAt_id.mul wed_100, by simp, ?_, ?_⟩
  · have hd : HasDerivAt (fun s => s * v s) (1 * v 0 + 0 * deriv v 0) 0 :=
      (hasDerivAt_id' (0 : ℂ)).mul wed_100.differentiableAt.hasDerivAt
    rw [hd.deriv]
    simpa using height_cons_one_le_sum
  · filter_upwards [h_le_3400] with s hs
    rw [hs, mul_pow, h_loc_21870 s]
    simp only [sub_zero, smul_eq_mul]

theorem exists_integral_left_inverse (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0) (h0 : H 0 = 0) (hd : deriv H 0 ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧ ∀ᶠ s in 𝓝 0, H (G s) = s := by
  have hA := hH.analyticAt_localInverse hd
  have hI : hH.hasStrictDerivAt.localInverse H (deriv H 0) 0 hd (H 0) = 0 :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hR := hH.hasStrictDerivAt.eventually_right_inverse hd
  rw [h0] at hA hI hR
  exact ⟨_, hA, hI, hR⟩

theorem exists_analytic_ramified_lift (h g : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (hg : AnalyticAt ℂ g 0) (h0 : h 0 = 0)
    (symmetric_shear_conjugation : g 0 = 0) (eva_108 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ m : ℕ+, ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ s in 𝓝 0, h (ψ s) = g (s ^ (m : ℕ)) := by
  obtain ⟨n, hn, H, hH, h_ne_zero_173, h_loc_20960, finite_place_matrix_height⟩ := exists_analytic_uniformizer h hh h0 eva_108
  obtain ⟨G, hG, hne_106, hHG⟩ := exists_integral_left_inverse H hH h_ne_zero_173 h_loc_20960
  obtain ⟨y, hy, hy0, h_loc_7254⟩ := exists_analytic_root_after_pow g hg symmetric_shear_conjugation n hn
  have h_loc_7876 : AnalyticAt ℂ (fun s => G (y s)) 0 := hG.comp_of_eq hy hy0
  have h_loc_22341 : G (y 0) = 0 := by rw [hy0, hne_106]
  refine ⟨⟨n, Nat.pos_of_ne_zero hn⟩, fun s => G (y s), h_loc_7876, h_loc_22341, ?_⟩
  have hyT : Tendsto y (𝓝 0) (𝓝 0) := by
    have h1 := hy.continuousAt.tendsto
    rwa [hy0] at h1
  have h_loc_5913 : Tendsto (fun s => G (y s)) (𝓝 0) (𝓝 0) := by
    have h1 := h_loc_7876.continuousAt.tendsto
    rwa [h_loc_22341] at h1
  filter_upwards [h_loc_5913.eventually finite_place_matrix_height, hyT.eventually hHG, h_loc_7254] with s h1 h2 h3
  show h (G (y s)) = g (s ^ n)
  rw [h1, h2, h3]

end ComplexAnalyticFunctions

theorem analytic_derivative_condition_holds : local_composition_after_substitution := by
  intro h y eva_108 exi_115 h_arg_7828
  obtain ⟨h', hh', hfh, log_height_linear_family⟩ := ComplexAnalyticFunctions.differential_cover_transform h
  obtain ⟨y', hy', hfy, hy0⟩ := ComplexAnalyticFunctions.differential_cover_transform y
  obtain ⟨m, ψ, hψ, h_ne_zero_999, hcomp⟩ := ComplexAnalyticFunctions.exists_analytic_ramified_lift h' y' hh' hy' (log_height_linear_family.trans exi_115)
    (hy0.trans h_arg_7828) (ComplexAnalyticFunctions.not_eventually_zero_of_germ_ne_zero h eva_108 h' hfh)
  refine ⟨m, ComplexAnalyticFunctions.analytic_atlas ψ hψ, (ComplexAnalyticFunctions.ev_analytic_germ ψ hψ).trans h_ne_zero_999, ?_⟩
  have h_loc_13352 := ComplexAnalyticFunctions.analytic_representative_eventually_eq ψ hψ
  have hT : Tendsto (fif_100 (ComplexAnalyticFunctions.analytic_atlas ψ hψ)) (𝓝 0) (𝓝 0) := by
    have h1 := Tendsto.congr' h_loc_13352.symm hψ.continuousAt.tendsto
    rwa [h_ne_zero_999] at h1
  filter_upwards [hT.eventually hfh, h_loc_13352, hcomp, ComplexAnalyticFunctions.eventually_eq_comp_pow m y,
    (ComplexAnalyticFunctions.tendsto_complex_pow_zero (m : ℕ) (PNat.ne_zero m)).eventually hfy] with s a b c d e
  rw [a, b, c, d, e]

end

end EllipticFunctionArithmetic.P
