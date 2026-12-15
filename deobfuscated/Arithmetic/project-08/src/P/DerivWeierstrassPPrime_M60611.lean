module
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.AnalyticDifferentiation_1

open PeriodPair Filter Topology

variable (L : PeriodPair)

theorem preconnected_lattice_compl : IsPreconnected (L.lattice : Set ℂ)ᶜ := by
  have hc : (L.lattice : Set ℂ).Countable := by
    have : (L.lattice : Set ℂ) = Set.range (fun p : ℤ × ℤ => ((L.latticeEquivProd.symm p : L.lattice) : ℂ)) := by
      ext z
      constructor
      · intro hz
        exact ⟨L.latticeEquivProd ⟨z, hz⟩, by simp⟩
      · rintro ⟨p, rfl⟩
        exact (L.latticeEquivProd.symm p).2
    rw [this]
    exact Set.countable_range _
  exact (hc.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected

theorem weierstrass_p_not_eventually_constant (c : ℂ) : ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z = c := by
  intro h
  have ha : ContinuousAt (fun z => z ^ 2 * (c - L.weierstrassPExcept 0 z)) 0 :=
    (continuousAt_id.pow 2).mul (continuousAt_const.sub (L.analyticAt_weierstrassPExcept 0).continuousAt)
  have h0 : Tendsto (fun z => z ^ 2 * (c - L.weierstrassPExcept 0 z)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using ha.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun z => z ^ 2 * (c - L.weierstrassPExcept 0 z)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h, self_mem_nhdsWithin] with z hz h_loc_8439
    have := L.weierstrassPExcept_def (0 : L.lattice) z
    simp only [ZeroMemClass.coe_zero, sub_zero] at this
    have h_loc_8973 : z ≠ 0 := h_loc_8439
    rw [this, hz]
    field_simp
    ring
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

theorem weierstrass_p_not_constant_2 (c : ℂ) : ¬ ∀ z ∉ L.lattice, L.weierstrassP z = c := by
  intro h
  apply weierstrass_p_not_eventually_constant L c
  filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
    self_mem_nhdsWithin] with z hz h_loc_8439
  exact h z (fun hl => hz ⟨hl, h_loc_8439⟩)

theorem deriv_weierstrass_p_prime (x : ℂ) (hx : x ∉ L.lattice) :
    deriv L.derivWeierstrassP x = 6 * L.weierstrassP x ^ 2 - L.g₂ / 2 := by
  have hU : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hP : AnalyticOnNhd ℂ L.weierstrassP (L.lattice : Set ℂ)ᶜ := L.analyticOnNhd_weierstrassP
  have hP' : AnalyticOnNhd ℂ L.derivWeierstrassP (L.lattice : Set ℂ)ᶜ := L.analyticOnNhd_derivWeierstrassP
  have key : ∀ z ∈ (L.lattice : Set ℂ)ᶜ, L.derivWeierstrassP z *
      (deriv L.derivWeierstrassP z - (6 * L.weierstrassP z ^ 2 - L.g₂ / 2)) = 0 := by
    intro z hz
    have hd' := (hP' z hz).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun w => L.derivWeierstrassP w * L.derivWeierstrassP w)
        (2 * L.derivWeierstrassP z * deriv L.derivWeierstrassP z) z := by
      convert hd'.mul hd' using 1
      ring
    have hd : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
      simpa using (hP z hz).differentiableAt.hasDerivAt
    have h2 : HasDerivAt
        (fun w => 4 * (L.weierstrassP w * (L.weierstrassP w * L.weierstrassP w)) - L.g₂ * L.weierstrassP w - L.g₃)
        ((12 * L.weierstrassP z ^ 2 - L.g₂) * L.derivWeierstrassP z) z := by
      have := (((hd.mul (hd.mul hd)).const_mul 4).sub (hd.const_mul L.g₂)).sub_const L.g₃
      convert this using 1
      simp only [Pi.mul_apply]
      ring
    have heq : (fun w => L.derivWeierstrassP w * L.derivWeierstrassP w) =ᶠ[𝓝 z]
        (fun w => 4 * (L.weierstrassP w * (L.weierstrassP w * L.weierstrassP w)) - L.g₂ * L.weierstrassP w - L.g₃) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      have := L.derivWeierstrassP_sq w hw
      linear_combination this
    have := (h1.congr_of_eventuallyEq heq.symm).unique h2
    linear_combination this / 2
  rcases hP'.eq_zero_or_eq_zero_of_mul_eq_zero
      ((hP'.deriv).sub ((analyticOnNhd_const.mul (hP.pow 2)).sub analyticOnNhd_const)) key
      (preconnected_lattice_compl L) with h | h
  · exfalso
    have hdiff : DifferentiableOn ℂ L.weierstrassP (L.lattice : Set ℂ)ᶜ :=
      hP.differentiableOn
    have has_deriv_at_radial_eval : Set.EqOn (deriv L.weierstrassP) 0 (L.lattice : Set ℂ)ᶜ := by
      intro z hz
      simpa using h z hz
    have hw : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
    exact weierstrass_p_not_constant_2 L (L.weierstrassP (L.ω₁ / 2)) fun z hz =>
      hU.is_const_of_deriv_eq_zero (preconnected_lattice_compl L) hdiff has_deriv_at_radial_eval hz hw
  · exact sub_eq_zero.mp (h x hx)

theorem weierstrass_p_prime_half_period {ω : ℂ} (hω : ω ∈ L.lattice) : L.derivWeierstrassP (ω / 2) = 0 := by
  have h1 := L.derivWeierstrassP_neg (ω / 2)
  have h2 := L.derivWeierstrassP_sub_coe (ω / 2) ⟨ω, hω⟩
  have h3 : ω / 2 - ω = -(ω / 2) := by ring
  simp only [h3] at h2
  rw [h2] at h1
  linear_combination h1 / 2

theorem weierstrass_second_deriv_half_period {a : ℂ} (ha : a ∉ L.lattice) (h_loc_13632 : 2 * a ∈ L.lattice) :
    6 * L.weierstrassP a ^ 2 - L.g₂ / 2 ≠ 0 := by
  intro hQ
  have hU : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hP : AnalyticOnNhd ℂ L.weierstrassP (L.lattice : Set ℂ)ᶜ := L.analyticOnNhd_weierstrassP
  set e := L.weierstrassP a with he
  set g : ℂ → ℂ := fun z => L.weierstrassP z - e with hg
  have hgU : AnalyticOnNhd ℂ g (L.lattice : Set ℂ)ᶜ := hP.sub analyticOnNhd_const
  have hga : AnalyticAt ℂ g a := hgU a ha
  have con_105 : deriv g = L.derivWeierstrassP := by
    funext z
    simp [hg]
  have hpa : L.derivWeierstrassP a = 0 := by
    have := weierstrass_p_prime_half_period L h_loc_13632
    rwa [mul_div_cancel_left₀ a two_ne_zero] at this
  have has_deriv_at_radial_eval : ∀ n, iteratedDeriv n g a = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simp [hg, he]
      | 1 => simp [iteratedDeriv_one, con_105, hpa]
      | n + 2 =>
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        have heq : deriv (deriv g) =ᶠ[𝓝 a] fun z => g z * (6 * g z + 12 * e) := by
          rw [con_105]
          filter_upwards [hU.mem_nhds ha] with z hz
          rw [deriv_weierstrass_p_prime L z hz]
          simp only [hg]
          linear_combination hQ
        have coefficient_linear_map_3 : AnalyticAt ℂ (fun z => 6 * g z + 12 * e) a :=
          (analyticAt_const.mul hga).add analyticAt_const
        rw [heq.iteratedDeriv_eq, iteratedDeriv_fun_mul (f := g) (g := fun z => 6 * g z + 12 * e)
          hga.contDiffAt coefficient_linear_map_3.contDiffAt]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [ih i (by simp at hi; omega)]
        simp
  have htop : analyticOrderAt g a = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr fun n => ?_
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hga).mpr fun i _ => has_deriv_at_radial_eval i
  have house_zero_2 := hgU.eqOn_zero_of_preconnected_of_eventuallyEq_zero (preconnected_lattice_compl L) ha
    (analyticOrderAt_eq_top.mp htop)
  exact weierstrass_p_not_constant_2 L e fun z hz => sub_eq_zero.mp (house_zero_2 hz)

end Corollaries_1.zilber_pink_conjecture_1.AnalyticDifferentiation_1
