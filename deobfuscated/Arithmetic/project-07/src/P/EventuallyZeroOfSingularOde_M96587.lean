module
public import P.ModularTorsionCoordinate_M25666

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem eventually_zero_of_singular_ode {D w : ℂ → ℂ} (hD : AnalyticAt ℂ D 0) (hw : AnalyticAt ℂ w 0)
    (h0 : ∀ k ≤ 4, iteratedDeriv k D 0 = 0)
    (hE : ∀ᶠ z in 𝓝 0, z ^ 2 * iteratedDeriv 2 D z - 12 * D z = z ^ 2 * w z * D z) :
    D =ᶠ[𝓝 0] 0 := by
  by_contra eva_108
  have h5 : ((5 : ℕ) : ℕ∞) ≤ analyticOrderAt D 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hD).2 fun i hi => h0 i (by omega)
  obtain ⟨m, g, hg, hg0, h_loc_2606⟩ := hD.exists_eventuallyEq_pow_smul_nonzero_iff.2 eva_108
  have hm : analyticOrderAt D 0 = m := hD.analyticOrderAt_eq_natCast.2 ⟨g, hg, hg0, h_loc_2606⟩
  have core_condition_22 : 5 ≤ m := by rw [hm] at h5; exact_mod_cast h5
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  simp only [sub_zero, smul_eq_mul] at h_loc_2606
  set G : ℂ → ℂ := fun z => z ^ (n + 2) * g z with h_loc_7129
  set H₁ : ℂ → ℂ := fun z => ((n : ℂ) + 2) * z ^ (n + 1) * g z + z ^ (n + 2) * deriv g z
    with h_arg_13032
  set H₂ : ℂ → ℂ := fun z => ((n : ℂ) + 2) * ((n : ℂ) + 1) * z ^ n * g z
    + 2 * ((n : ℂ) + 2) * z ^ (n + 1) * deriv g z + z ^ (n + 2) * deriv (deriv g) z with h_arg_5792
  have h_le_4780 : D =ᶠ[𝓝 0] G := h_loc_2606
  have hG₁ : deriv G =ᶠ[𝓝 0] H₁ := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    have := (hasDerivAt_pow (n + 2) z).mul hz.differentiableAt.hasDerivAt
    rw [show deriv G z = _ from this.deriv]
    simp only [h_arg_13032, show n + 2 - 1 = n + 1 by omega]
    push_cast
    ring
  have hH₁ : deriv H₁ =ᶠ[𝓝 0] H₂ := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    have := (((hasDerivAt_pow (n + 1) z).const_mul ((n : ℂ) + 2)).mul
      hz.differentiableAt.hasDerivAt).add
      ((hasDerivAt_pow (n + 2) z).mul hz.deriv.differentiableAt.hasDerivAt)
    rw [show deriv H₁ z = _ from this.deriv]
    simp only [h_arg_5792, show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
    push_cast
    ring
  have h2 : iteratedDeriv 2 D =ᶠ[𝓝 0] H₂ := by
    refine (h_le_4780.iteratedDeriv 2).trans ?_
    have e : iteratedDeriv 2 G = deriv (deriv G) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [e]
    exact hG₁.deriv.trans hH₁
  set L : ℂ → ℂ := fun z => (((n : ℂ) + 2) * ((n : ℂ) + 1) - 12) * g z
    + 2 * ((n : ℂ) + 2) * z * deriv g z + z ^ 2 * deriv (deriv g) z - z ^ 2 * w z * g z
    with h_loc_21268
  have hL : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L z = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hE.and (h_le_4780.and h2)), self_mem_nhdsWithin]
      with z ⟨hz, h_loc_9730, hz2⟩ h_loc_8439
    have h_loc_8973 : z ≠ 0 := h_loc_8439
    rw [h_loc_9730, hz2] at hz
    have key : z ^ (n + 2) * L z = 0 := by
      simp only [h_loc_21268, h_arg_5792, h_loc_7129] at hz ⊢
      linear_combination hz
    exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ h_loc_8973)
  have hLc : ContinuousAt L 0 := by
    have c1 := hg.continuousAt
    have c2 := hg.deriv.continuousAt
    have curve_point_vanishing_of_fiber_hypotheses := hg.deriv.deriv.continuousAt
    have integer_ring_criterion_of_saturation := hw.continuousAt
    simp only [h_loc_21268]
    fun_prop
  have := NormedField.nhdsNE_neBot (0 : ℂ)
  have h_lt_325 : L 0 = 0 :=
    tendsto_nhds_unique (hLc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hL.mono fun z hz => hz.symm))
  have hc : ((n : ℂ) + 2) * ((n : ℂ) + 1) - 12 ≠ 0 := by
    have hn : 3 ≤ n := by omega
    have : ((n + 2) * (n + 1) : ℕ) ≠ 12 := by nlinarith
    intro h
    apply this
    exact_mod_cast sub_eq_zero.1 h
  simp only [h_loc_21268, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, sub_zero] at h_lt_325
  exact hg0 ((mul_eq_zero.1 h_lt_325).resolve_left hc)

end Corollaries_1
