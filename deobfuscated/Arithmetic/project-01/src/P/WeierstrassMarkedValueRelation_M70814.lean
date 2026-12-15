import Mathlib
import P.PeriodCurveEqMarkedCurve_M98554

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass

open Filter Topology

noncomputable section


theorem period_lattice_countable_1 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  refine (Set.countable_range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + p.2 * L.ω₂)).mono ?_
  intro x hx
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hx
  exact ⟨(m, n), h⟩

theorem is_preconnected_compl_countable {S : Set ℂ} (hS : S.Countable) : IsPreconnected Sᶜ :=
  (hS.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected

theorem eventually_ne_zero_punctured {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (h_loc_15404 : F p ≠ 0) {x : ℂ} (hx : x ∈ O) :
    ∀ᶠ z in 𝓝[≠] x, F z ≠ 0 := by
  rcases (hF x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx h hp) h_loc_15404
  · exact h

theorem countable_zeros_of_analytic {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (h_loc_15404 : F p ≠ 0) :
    {z | z ∈ O ∧ F z = 0}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h := eventually_ne_zero_punctured hc hF hp h_loc_15404 hx.1
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz h_loc_568
  by_contra eva_108
  exact hz eva_108 h_loc_568.2

theorem periodic_entire_constant (L : PeriodPair) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z) (z w : ℂ) : g z = g w :=
  hg.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic L.lattice _
    hg.continuous fun z l hl => hp z l hl).isBounded z w

theorem weierstrass_p_split_term (L : PeriodPair) {l₀ : ℂ} (h : l₀ ∈ L.lattice) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept l₀ z + (1 / (z - l₀) ^ 2 - 1 / l₀ ^ 2) :=
  (L.weierstrassPExcept_add ⟨l₀, h⟩ z).symm

theorem weierstrass_p_add_period (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.weierstrassP L (z + l) = PeriodPair.weierstrassP L z :=
  L.weierstrassP_add_coe z ⟨l, hl⟩

theorem deriv_weierstrass_p_add_period (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.derivWeierstrassP L (z + l) = PeriodPair.derivWeierstrassP L z :=
  L.derivWeierstrassP_add_coe z ⟨l, hl⟩

theorem weierstrass_p_surjective_off_lattice (L : PeriodPair) (x0 : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0 := by
  classical
  by_contra hcon
  push Not at hcon
  set g : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else (PeriodPair.weierstrassP L z - x0)⁻¹
    with h_arg_11927
  have hdiff : Differentiable ℂ g := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have hQ : AnalyticAt ℂ (L.weierstrassPExcept z) z := L.analyticAt_weierstrassPExcept z
      have hA : AnalyticAt ℂ (fun u => (u - z) ^ 2 /
          (1 + (u - z) ^ 2 * (L.weierstrassPExcept z u - 1 / z ^ 2 - x0))) z := by
        apply AnalyticAt.div (by fun_prop) (by fun_prop)
        simp
      refine (hA.congr ?_).differentiableAt
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z] with u hu
      by_cases h_loc_19454 : u = z
      · subst h_loc_19454; simp [h_arg_11927, hz]
      · have h_loc_15828 : u ∉ L.lattice := fun h => hu ⟨h, h_loc_19454⟩
        have hsub : u - z ≠ 0 := sub_ne_zero.mpr h_loc_19454
        have hrel : PeriodPair.weierstrassP L u - x0 =
            (1 + (u - z) ^ 2 * (L.weierstrassPExcept z u - 1 / z ^ 2 - x0)) / (u - z) ^ 2 := by
          rw [weierstrass_p_split_term L hz u]
          field_simp
          ring
        simp only [h_arg_11927, h_loc_15828, if_false]
        rw [hrel, inv_div]
    · have hA : AnalyticAt ℂ (fun u => (PeriodPair.weierstrassP L u - x0)⁻¹) z :=
        ((L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const).inv
          (sub_ne_zero.mpr (hcon z hz))
      refine (hA.congr ?_).differentiableAt
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
      have hu' : u ∉ L.lattice := hu
      simp [h_arg_11927, hu']
  have hper : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z := by
    intro z l hl
    have hmem : z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl
    simp only [h_arg_11927, hmem, weierstrass_p_add_period L z hl]
  have h1 := periodic_entire_constant L hdiff hper (L.ω₁ / 2) 0
  have hn : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  simp only [h_arg_11927, hn, if_false, Submodule.zero_mem, if_true] at h1
  exact inv_ne_zero (sub_ne_zero.mpr (hcon _ hn)) h1


theorem weierstrass_p_not_analytic_at_zero (L : PeriodPair) {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) :
    ¬ (PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] G) := by
  intro h
  have h1 := L.order_weierstrassP 0 (Submodule.zero_mem _)
  rw [meromorphicOrderAt_congr h] at h1
  have h2 := hG.meromorphicOrderAt_nonneg
  rw [h1] at h2
  have h3 : ((0 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ) := by simpa using h2
  exact absurd (WithTop.coe_le_coe.mp h3) (by norm_num)

theorem eventually_not_mem_lattice (L : PeriodPair) : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz hz'
  exact fun h => hz' ⟨h, hz⟩

theorem exists_weierstrass_p_ne (L : PeriodPair) (a : ℂ) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.weierstrassP L p ≠ a := by
  by_contra h
  push Not at h
  apply weierstrass_p_not_analytic_at_zero L (analyticAt_const (v := a))
  filter_upwards [eventually_not_mem_lattice L] with z hz
  exact h z hz

theorem exists_deriv_weierstrass_p_ne_zero_1 (L : PeriodPair) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L p ≠ 0 := by
  by_contra h
  push Not at h
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := is_preconnected_compl_countable (period_lattice_countable_1 L)
  have hd : DifferentiableOn ℂ (PeriodPair.weierstrassP L) (L.lattice : Set ℂ)ᶜ :=
    L.differentiableOn_weierstrassP
  have hd' : Set.EqOn (deriv (PeriodPair.weierstrassP L)) 0 (L.lattice : Set ℂ)ᶜ := by
    intro z hz
    rw [PeriodPair.deriv_weierstrassP]
    exact h z hz
  obtain ⟨p, hp, eva_108⟩ := exists_weierstrass_p_ne L (PeriodPair.weierstrassP L (L.ω₁ / 2))
  exact eva_108 (hO.is_const_of_deriv_eq_zero hc hd hd' hp L.ω₁_div_two_notMem_lattice)

theorem has_deriv_at_weierstrass_p_1 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L z) z := by
  have := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at this

theorem weierstrass_p_cubic (L : PeriodPair) {v : ℂ} (wed_100 : v ∉ L.lattice) :
    (fun z => PeriodPair.derivWeierstrassP L z ^ 2) =ᶠ[𝓝 v]
      (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 - L.g₂ * PeriodPair.weierstrassP L z - L.g₃) := by
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds wed_100] with z hz
  exact L.derivWeierstrassP_sq z hz

theorem has_deriv_at_weierstrass_p_deriv (L : PeriodPair) {u : ℂ} (hu : u ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L)
      (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2) u := by
  have hA : AnalyticAt ℂ (PeriodPair.derivWeierstrassP L) u :=
    L.analyticOnNhd_derivWeierstrassP u hu
  suffices hs : deriv (PeriodPair.derivWeierstrassP L) u =
      6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2 by
    rw [← hs]; exact hA.differentiableAt.hasDerivAt
  have key : ∀ v, v ∉ L.lattice → PeriodPair.derivWeierstrassP L v ≠ 0 →
      deriv (PeriodPair.derivWeierstrassP L) v =
        6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2 := by
    intro v wed_100 eva_108
    have hD := (L.analyticOnNhd_derivWeierstrassP v wed_100).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun z => PeriodPair.derivWeierstrassP L z ^ 2)
        (2 * PeriodPair.derivWeierstrassP L v * deriv (PeriodPair.derivWeierstrassP L) v) v := by
      exact (hD.fun_pow 2).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 -
          L.g₂ * PeriodPair.weierstrassP L z - L.g₃)
        ((12 * PeriodPair.weierstrassP L v ^ 2 - L.g₂) * PeriodPair.derivWeierstrassP L v) v := by
      have hP := has_deriv_at_weierstrass_p_1 L wed_100
      exact ((((hP.fun_pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃).congr_deriv
        (by norm_num; ring)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (weierstrass_p_cubic L wed_100))
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero eva_108)
    linear_combination h3
  obtain ⟨p, hp, hpne⟩ := exists_deriv_weierstrass_p_ne_zero_1 L
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := is_preconnected_compl_countable (period_lattice_countable_1 L)
  have hiso := eventually_ne_zero_punctured hc L.analyticOnNhd_derivWeierstrassP hp hpne hu
  have hcont : ContinuousAt (fun v => deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2)) u := by
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u := hA.deriv.continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u :=
      (L.analyticOnNhd_weierstrassP u hu).continuousAt
    exact h1.sub (((h2.pow 2).const_mul 6).sub continuousAt_const)
  have exi_115 : ∀ᶠ v in 𝓝[≠] u, deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2) = 0 := by
    filter_upwards [hiso, mem_nhdsWithin_of_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds hu)] with v wed_100 h_iff_47
    rw [key v h_iff_47 wed_100, sub_self]
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {u}ᶜ))
  have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (exi_115.mono fun v wed_100 => wed_100.symm))
  exact sub_eq_zero.mp this

theorem is_open_ne_of_continuous_on {O : Set ℂ} (hO : IsOpen O) {F : ℂ → ℂ} (hF : ContinuousOn F O) (b : ℂ) :
    IsOpen {z | z ∈ O ∧ F z ≠ b} :=
  hF.isOpen_inter_preimage hO isOpen_ne

theorem is_preconnected_of_countable_compl {V : Set ℂ} (h : Vᶜ.Countable) : IsPreconnected V := by
  simpa using is_preconnected_compl_countable h

theorem nonempty_of_countable_compl {V : Set ℂ} (h : Vᶜ.Countable) : V.Nonempty := by
  simpa using (h.dense_compl ℂ).nonempty

theorem add_mem_lattice_iff (L : PeriodPair) {z l : ℂ} (hl : l ∈ L.lattice) :
    z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl

theorem first_period_ne_zero_4 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0
  simpa using this

theorem period_integer_relation_trivial (L : PeriodPair) {m n : ℤ} (h : (m : ℂ) * L.ω₁ = n * L.ω₂) :
    m = 0 ∧ n = 0 := by
  have := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (-(n : ℝ)) (by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination h)
  refine ⟨by exact_mod_cast this.1, ?_⟩
  have h2 := this.2
  exact_mod_cast neg_eq_zero.mp h2

theorem weierstrass_critical_nondegenerate (L : PeriodPair) {z₁ : ℂ} (hz₁ : z₁ ∉ L.lattice)
    (hd : PeriodPair.derivWeierstrassP L z₁ = 0) :
    12 * PeriodPair.weierstrassP L z₁ ^ 2 ≠ L.g₂ := by
  intro hg
  obtain ⟨a, ha⟩ : ∃ a, PeriodPair.weierstrassP L z₁ = a := ⟨_, rfl⟩
  rw [ha] at hg
  have h_loc_22933 := L.derivWeierstrassP_sq z₁ hz₁
  rw [hd, ha] at h_loc_22933
  have hg3 : L.g₃ = -8 * a ^ 3 := by linear_combination h_loc_22933 + a * hg
  have fac : ∀ z, z ∉ L.lattice → PeriodPair.derivWeierstrassP L z ^ 2 =
      4 * (PeriodPair.weierstrassP L z - a) ^ 2 * (PeriodPair.weierstrassP L z + 2 * a) := by
    intro z hz
    linear_combination L.derivWeierstrassP_sq z hz + PeriodPair.weierstrassP L z * hg - hg3
  set V : Set ℂ := {z | z ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L z ≠ 0 ∧
      PeriodPair.weierstrassP L z ≠ a} with hV
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := is_preconnected_compl_countable (period_lattice_countable_1 L)
  have hVopen : IsOpen V := by
    have h_loc_15053 := is_open_ne_of_continuous_on hO L.differentiableOn_derivWeierstrassP.continuousOn 0
    have := is_open_ne_of_continuous_on h_loc_15053 (L.differentiableOn_weierstrassP.continuousOn.mono
      (fun z hz => hz.1)) a
    convert this using 1
    ext z
    simp [hV, and_assoc]
  have hVc : Vᶜ.Countable := by
    obtain ⟨p1, hp1, h_loc_15960⟩ := exists_deriv_weierstrass_p_ne_zero_1 L
    obtain ⟨p2, hp2, h_loc_18828⟩ := exists_weierstrass_p_ne L a
    have hA2 : AnalyticOnNhd ℂ (fun z => PeriodPair.weierstrassP L z - a)
        (L.lattice : Set ℂ)ᶜ := fun z hz => (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
    have c1 := countable_zeros_of_analytic hc L.analyticOnNhd_derivWeierstrassP hp1 h_loc_15960
    have c2 := countable_zeros_of_analytic hc hA2 hp2 (sub_ne_zero.mpr h_loc_18828)
    refine ((period_lattice_countable_1 L).union (c1.union c2)).mono ?_
    intro z hz
    by_cases h_mem_2075 : z ∈ L.lattice
    · exact Or.inl h_mem_2075
    · right
      by_cases hD0 : PeriodPair.derivWeierstrassP L z = 0
      · exact Or.inl ⟨h_mem_2075, hD0⟩
      · right
        refine ⟨h_mem_2075, ?_⟩
        by_contra hPa
        exact hz ⟨h_mem_2075, hD0, fun e => hPa (sub_eq_zero.mpr e)⟩
  have h_loc_22244 : IsPreconnected V := is_preconnected_of_countable_compl hVc
  obtain ⟨p, hp⟩ := nonempty_of_countable_compl hVc
  have h_mem_2135 : ∀ z ∈ V, ∀ l ∈ L.lattice, z + l ∈ V := by
    intro z hz l hl
    refine ⟨fun e => hz.1 ((add_mem_lattice_iff L hl).mp e), ?_, ?_⟩
    · rw [deriv_weierstrass_p_add_period L z hl]; exact hz.2.1
    · rw [weierstrass_p_add_period L z hl]; exact hz.2.2
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = fun z => PeriodPair.derivWeierstrassP L z /
      (2 * (PeriodPair.weierstrassP L z - a)) := ⟨_, rfl⟩
  have h_mem_2453 : ∀ z, ∀ l ∈ L.lattice, h (z + l) = h z := by
    intro z l hl
    rw [hh]
    simp only [weierstrass_p_add_period L z hl, deriv_weierstrass_p_add_period L z hl]
  have hsq : ∀ z ∈ V, h z ^ 2 = PeriodPair.weierstrassP L z + 2 * a := by
    intro z hz
    have eva_108 : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    rw [hh, div_pow, fac z hz.1]
    field_simp
    ring
  have has_deriv_at_radial_eval : ∀ z ∈ V, HasDerivAt h (PeriodPair.weierstrassP L z - a) z := by
    intro z hz
    have eva_108 : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    have hne2 : 2 * (PeriodPair.weierstrassP L z - a) ≠ 0 := mul_ne_zero two_ne_zero eva_108
    have h1 := (has_deriv_at_weierstrass_p_deriv L hz.1).div (((has_deriv_at_weierstrass_p_1 L hz.1).sub_const a).const_mul 2) hne2
    rw [hh]
    refine h1.congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 2 hne2)]
    linear_combination (-2) * fac z hz.1 + (PeriodPair.weierstrassP L z - a) * hg
  by_cases ha0 : a = 0
  · have hG : ∀ z ∈ V, HasDerivAt (fun z => (h z)⁻¹ + z) 0 z := by
      intro z hz
      have eva_108 : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
      have h_loc_20866 : h z ≠ 0 := by
        rw [hh]; exact div_ne_zero hz.2.1 (mul_ne_zero two_ne_zero eva_108)
      have hP0 : PeriodPair.weierstrassP L z ≠ 0 := by
        have := hz.2.2; rwa [ha0] at this
      have h1 := ((has_deriv_at_radial_eval z hz).inv h_loc_20866).add (hasDerivAt_id' z)
      refine h1.congr_deriv ?_
      rw [hsq z hz, ha0, sub_zero, mul_zero, add_zero, neg_div, div_self hP0]
      ring
    have h_diff_33 : DifferentiableOn ℂ (fun z => (h z)⁻¹ + z) V :=
      fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
    have house_zero_2 : Set.EqOn (deriv (fun z => (h z)⁻¹ + z)) 0 V := fun z hz => (hG z hz).deriv
    have hp1 : p + L.ω₁ ∈ V := h_mem_2135 p hp L.ω₁ L.ω₁_mem_lattice
    have e := hVopen.is_const_of_deriv_eq_zero h_loc_22244 h_diff_33 house_zero_2 hp1 hp
    simp only [h_mem_2453 p L.ω₁ L.ω₁_mem_lattice] at e
    exact first_period_ne_zero_4 L (by linear_combination e)
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (3 * a) two_pos
    have hs0 : s ≠ 0 := by
      rintro rfl
      apply ha0
      linear_combination -hs / 3
    have hwit : ∀ z ∈ V, ∀ t : ℂ, t ^ 2 = s ^ 2 → h z = t → False := by
      intro z hz t ht e
      have e2 := hsq z hz
      rw [e, ht] at e2
      exact hz.2.2 (by linear_combination -e2 + hs)
    have h_loc_19365 : ∀ z ∈ V, HasDerivAt h (h z ^ 2 - s ^ 2) z := by
      intro z hz
      refine (has_deriv_at_radial_eval z hz).congr_deriv ?_
      rw [hsq z hz, hs]
      ring
    have hq : ∀ z ∈ V, HasDerivAt
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) 0 z := by
      intro z hz
      have eva_108 : h z + s ≠ 0 := fun e =>
        hwit z hz (-s) (by ring) (by linear_combination e)
      have h1 := (((h_loc_19365 z hz).sub_const s).div ((h_loc_19365 z hz).add_const s) eva_108).mul
        (((hasDerivAt_id' z).const_mul (-(2 * s))).cexp)
      refine h1.congr_deriv ?_
      simp only [Pi.div_apply]
      field_simp
      ring
    have h_diff_33 : DifferentiableOn ℂ
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) V :=
      fun z hz => (hq z hz).differentiableAt.differentiableWithinAt
    have house_zero_2 : Set.EqOn
        (deriv (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z))) 0 V :=
      fun z hz => (hq z hz).deriv
    have key : ∀ l ∈ L.lattice, Complex.exp (-(2 * s) * l) = 1 := by
      intro l hl
      have mat_106 : p + l ∈ V := h_mem_2135 p hp l hl
      have e := hVopen.is_const_of_deriv_eq_zero h_loc_22244 h_diff_33 house_zero_2 mat_106 hp
      simp only [h_mem_2453 p l hl] at e
      have tan_101 : (h p - s) / (h p + s) ≠ 0 :=
        div_ne_zero (fun e' => hwit p hp s rfl (by linear_combination e'))
          (fun e' => hwit p hp (-s) (by ring) (by linear_combination e'))
      rw [mul_add, Complex.exp_add] at e
      have spe_100 : (h p - s) / (h p + s) * Complex.exp (-(2 * s) * p) *
          (Complex.exp (-(2 * s) * l) - 1) = 0 := by linear_combination e
      rcases mul_eq_zero.mp spe_100 with finite_prime_condition_of_max_valuation_diff | finite_prime_condition_of_max_valuation_diff
      · exact absurd finite_prime_condition_of_max_valuation_diff (mul_ne_zero tan_101 (Complex.exp_ne_zero _))
      · exact sub_eq_zero.mp finite_prime_condition_of_max_valuation_diff
    obtain ⟨n1, hn1⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₁_mem_lattice)
    obtain ⟨power_growth_estimate_of_le_pow, hn2⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₂_mem_lattice)
    have h2s : -(2 * s) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hs0)
    have hrel : (power_growth_estimate_of_le_pow : ℂ) * L.ω₁ = n1 * L.ω₂ := by
      have integral_polynomial_hypothesis_of_aux_conditions : -(2 * s) * ((power_growth_estimate_of_le_pow : ℂ) * L.ω₁ - n1 * L.ω₂) = 0 := by
        linear_combination (power_growth_estimate_of_le_pow : ℂ) * hn1 - (n1 : ℂ) * hn2
      linear_combination (mul_eq_zero.mp integral_polynomial_hypothesis_of_aux_conditions).resolve_left h2s
    obtain ⟨_, h_arg_11708⟩ := period_integer_relation_trivial L hrel
    have eval_zero_combination_eq_sq : -(2 * s) * L.ω₁ = 0 := by rw [hn1, h_arg_11708]; simp
    rcases mul_eq_zero.mp eval_zero_combination_eq_sq with h_loc_14860 | h_loc_14860
    · exact h2s h_loc_14860
    · exact first_period_ne_zero_4 L h_loc_14860

theorem weierstrass_period_relation (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c).toAffine.Nonsingular (residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value L c z) (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function L z) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  have h_loc_22933 := L.derivWeierstrassP_sq z hz
  refine ⟨?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve, residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value, residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function]
    linear_combination (1 / 4) * h_loc_22933
  · by_cases hd : PeriodPair.derivWeierstrassP L z = 0
    · left
      have hns := weierstrass_critical_nondegenerate L hz hd
      intro e
      apply hns
      simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve, residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value, residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function] at e
      linear_combination -4 * e
    · right
      intro e
      apply hd
      simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve, residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value, residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function] at e
      linear_combination e

theorem weierstrass_marked_value_relation (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) z = .some _ _ (weierstrass_period_relation L c hz) := by
  unfold residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair
  rw [dif_pos ⟨hz, weierstrass_period_relation L c hz⟩]

theorem weierstrass_period_relation_zero (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∈ L.lattice) :
    residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) z = 0 := by
  unfold residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair
  rw [dif_neg (fun h => h.1 hz)]

theorem weierstrass_p_split_zero (L : PeriodPair) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
  rw [weierstrass_p_split_term L (Submodule.zero_mem _) z]
  simp

theorem deriv_weierstrass_p_split_zero (L : PeriodPair) (z : ℂ) :
    PeriodPair.derivWeierstrassP L z = L.derivWeierstrassPExcept 0 z - 2 / z ^ 3 := by
  have h : L.derivWeierstrassPExcept 0 z = PeriodPair.derivWeierstrassP L z + 2 / (z - 0) ^ 3 :=
    L.derivWeierstrassPExcept_def ⟨0, Submodule.zero_mem _⟩ z
  rw [sub_zero] at h
  linear_combination -h

theorem has_deriv_at_weierstrass_p_sub (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.weierstrassP L (w - t))
      (-PeriodPair.derivWeierstrassP L (w - z)) z := by
  have h1 := (has_deriv_at_weierstrass_p_1 L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

theorem has_deriv_weierstrass_p_prime_sub (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.derivWeierstrassP L (w - t))
      (-(6 * PeriodPair.weierstrassP L (w - z) ^ 2 - L.g₂ / 2)) z := by
  have h1 := (has_deriv_at_weierstrass_p_deriv L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

def exceptional_set (L : PeriodPair) (w : ℂ) : Set ℂ :=
  {z | z ∉ L.lattice ∧ w - z ∉ L.lattice ∧
    PeriodPair.weierstrassP L z ≠ PeriodPair.weierstrassP L (w - z)}

def orbit_coordinate_index (L : PeriodPair) (w z : ℂ) : ℂ :=
  (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
    (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)))

theorem countable_sub_mem_lattice (L : PeriodPair) (w : ℂ) : {z : ℂ | w - z ∈ L.lattice}.Countable := by
  refine ((period_lattice_countable_1 L).image (fun l => w - l)).mono ?_
  intro z hz
  exact ⟨w - z, hz, by ring⟩

theorem is_open_lattice_complement_inter (L : PeriodPair) (w : ℂ) :
    IsOpen {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := by
  have h1 : IsOpen {z : ℂ | z ∉ L.lattice} := L.isClosed_lattice.isOpen_compl
  have h2 : IsOpen {z : ℂ | w - z ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_const.sub continuous_id)
  exact h1.inter h2

theorem countable_compl_lattice_avoidance (L : PeriodPair) (w : ℂ) :
    ({z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice})ᶜ.Countable := by
  refine ((period_lattice_countable_1 L).union (countable_sub_mem_lattice L w)).mono ?_
  intro z hz
  by_cases h : z ∈ L.lattice
  · exact Or.inl h
  · right
    by_contra h'
    exact hz ⟨h, h'⟩

theorem analytic_at_weierstrass_sub (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.weierstrassP L (w - t)) z :=
  (L.analyticOnNhd_weierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem analytic_at_deriv_weierstrass_p_sub (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.derivWeierstrassP L (w - t)) z :=
  (L.analyticOnNhd_derivWeierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem is_open_exceptional_set (L : PeriodPair) (w : ℂ) : IsOpen (exceptional_set L w) := by
  have hF : ContinuousOn
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := fun z hz =>
    ((L.analyticOnNhd_weierstrassP z hz.1).continuousAt.sub
      (analytic_at_weierstrass_sub L hz.2).continuousAt).continuousWithinAt
  have := is_open_ne_of_continuous_on (is_open_lattice_complement_inter L w) hF 0
  convert this using 1
  ext z
  simp [exceptional_set, sub_eq_zero, and_assoc]

theorem exceptional_set_compl_countable (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (exceptional_set L w)ᶜ.Countable := by
  have hpc : IsPreconnected {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    is_preconnected_of_countable_compl (countable_compl_lattice_avoidance L w)
  have hA : AnalyticOnNhd ℂ
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    fun z hz => (L.analyticOnNhd_weierstrassP z hz.1).sub (analytic_at_weierstrass_sub L hz.2)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have hwit : ∃ p ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice},
      PeriodPair.weierstrassP L p - PeriodPair.weierstrassP L (w - p) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply weierstrass_p_not_analytic_at_zero L (analytic_at_weierstrass_sub L hw0)
    have exi_115 : ∀ᶠ t in 𝓝 (0:ℂ), w - t ∉ L.lattice :=
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds hw0)
    filter_upwards [eventually_not_mem_lattice L, mem_nhdsWithin_of_mem_nhds exi_115] with t mem_base_of_mem_dvr_localizations height_pair_one
    exact sub_eq_zero.mp (hcon t ⟨mem_base_of_mem_dvr_localizations, height_pair_one⟩)
  obtain ⟨p, hp, hpne⟩ := hwit
  have c1 := countable_zeros_of_analytic hpc hA hp hpne
  refine ((countable_compl_lattice_avoidance L w).union c1).mono ?_
  intro z hz
  by_cases h : z ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice}
  · right
    refine ⟨h, ?_⟩
    by_contra h'
    exact hz ⟨h.1, h.2, fun e => h' (sub_eq_zero.mpr e)⟩
  · exact Or.inl h

theorem nhds_within_exceptional_set_ne_bot (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (𝓝[exceptional_set L w] (0:ℂ)).NeBot := by
  have hd : Dense (exceptional_set L w) := by simpa using (exceptional_set_compl_countable L hw).dense_compl ℂ
  exact mem_closure_iff_nhdsWithin_neBot.mp (hd.closure_eq ▸ Set.mem_univ _)

theorem nhds_within_exceptional_le (L : PeriodPair) (w : ℂ) : 𝓝[exceptional_set L w] (0:ℂ) ≤ 𝓝[≠] 0 :=
  nhdsWithin_mono _ (fun z hz h => hz.1 (by rw [Set.mem_singleton_iff.mp h]; exact Submodule.zero_mem _))

theorem weierstrass_difference_local_relation (L : PeriodPair) {w z : ℂ} (hz : z ∈ exceptional_set L w) :
    HasDerivAt (orbit_coordinate_index L w) (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) z := by
  have eva_108 : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hne2 := mul_ne_zero (two_ne_zero (α := ℂ)) eva_108
  have h1 := ((has_deriv_at_weierstrass_p_deriv L hz.1).sub (has_deriv_weierstrass_p_prime_sub L hz.2.1)).div
    (((has_deriv_at_weierstrass_p_1 L hz.1).sub (has_deriv_at_weierstrass_p_sub L hz.2.1)).const_mul 2) hne2
  have e1 := L.derivWeierstrassP_sq z hz.1
  have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
  show HasDerivAt (fun t => (PeriodPair.derivWeierstrassP L t - PeriodPair.derivWeierstrassP L (w - t)) /
    (2 * (PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L (w - t)))) _ z
  refine h1.congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [div_eq_iff (pow_ne_zero 2 hne2)]
  linear_combination -2 * e1 + 2 * e2

theorem deriv_sum_weierstrass_reflection (L : PeriodPair) {w z : ℂ} (hz : z ∈ exceptional_set L w) :
    2 * orbit_coordinate_index L w z * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) =
      PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z) := by
  have eva_108 : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  unfold orbit_coordinate_index
  calc _ = (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) *
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) := by ring
    _ = _ := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero eva_108)

theorem scaled_denominator_ne_zero (z m q r p2 d2 compatible_residue_maps ReductionBounds : ℂ) (h_loc_8439 : z ≠ 0) (eva_108 : compatible_residue_maps - p2 ≠ 0)
    (hPz : compatible_residue_maps = q + 1 / z ^ 2) (hDz : ReductionBounds = r - 2 / z ^ 3) (hl : 2 * m * (compatible_residue_maps - p2) = ReductionBounds - d2) :
    1 + z ^ 2 * (q - p2) ≠ 0 ∧
      m = -1 / z + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) := by
  have hP2 : z ^ 2 * compatible_residue_maps = z ^ 2 * q + 1 := by
    rw [hPz, mul_add, mul_one_div_cancel (pow_ne_zero 2 h_loc_8439)]
  have matrix_geometry_eq : z ^ 3 * ReductionBounds = z ^ 3 * r - 2 := by
    rw [hDz, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 3 h_loc_8439)]
  have h_loc_18047 : 1 + z ^ 2 * (q - p2) = z ^ 2 * (compatible_residue_maps - p2) := by linear_combination -hP2
  have hden : 1 + z ^ 2 * (q - p2) ≠ 0 := by
    rw [h_loc_18047]; exact mul_ne_zero (pow_ne_zero 2 h_loc_8439) eva_108
  refine ⟨hden, ?_⟩
  have key : m * (z * (1 + z ^ 2 * (q - p2))) =
      -(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2) := by
    linear_combination (z ^ 3 / 2) * hl - (m * z) * hP2 + (1 / 2) * matrix_geometry_eq
  have hm' : m = (-(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2)) /
      (z * (1 + z ^ 2 * (q - p2))) := by
    rw [eq_div_iff (mul_ne_zero h_loc_8439 hden)]; exact key
  rw [hm']
  field_simp
  try ring

theorem chord_square_sub_identity (c z m q r p2 d2 compatible_residue_maps ReductionBounds : ℂ) (h_loc_8439 : z ≠ 0) (eva_108 : compatible_residue_maps - p2 ≠ 0)
    (hPz : compatible_residue_maps = q + 1 / z ^ 2) (hDz : ReductionBounds = r - 2 / z ^ 3) (hl : 2 * m * (compatible_residue_maps - p2) = ReductionBounds - d2) :
    m ^ 2 - c - (compatible_residue_maps - c / 3) - (p2 - c / 3) =
      -2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) +
        z ^ 2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) ^ 2 - c -
          (q - c / 3) - (p2 - c / 3) := by
  obtain ⟨hden, hm⟩ := scaled_denominator_ne_zero z m q r p2 d2 compatible_residue_maps ReductionBounds h_loc_8439 eva_108 hPz hDz hl
  rw [hm, hPz]
  field_simp
  ring

theorem chord_neg_identity (c z m q r p2 d2 compatible_residue_maps ReductionBounds TupleClosureAxioms : ℂ) (h_loc_8439 : z ≠ 0) (eva_108 : compatible_residue_maps - p2 ≠ 0)
    (hPz : compatible_residue_maps = q + 1 / z ^ 2) (hDz : ReductionBounds = r - 2 / z ^ 3) (hl : 2 * m * (compatible_residue_maps - p2) = ReductionBounds - d2) :
    -(ReductionBounds / 2 + m * ((TupleClosureAxioms - c / 3) - (compatible_residue_maps - c / 3))) =
      -(r / 2 + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) * (TupleClosureAxioms - q) -
        ((TupleClosureAxioms - p2) / z + z * (TupleClosureAxioms - q) * (q - p2) + (r - d2) / 2) / (1 + z ^ 2 * (q - p2))) := by
  obtain ⟨hden, hm⟩ := scaled_denominator_ne_zero z m q r p2 d2 compatible_residue_maps ReductionBounds h_loc_8439 eva_108 hPz hDz hl
  rw [hm, hPz, hDz]
  field_simp
  ring

theorem tendsto_within_of_continuous_at {F : ℂ → ℂ} {s : Set ℂ} (h : ContinuousAt F 0) :
    Tendsto F (𝓝[s] 0) (𝓝 (F 0)) :=
  h.tendsto.mono_left nhdsWithin_le_nhds

theorem weierstrass_intercept_identity (L : PeriodPair) {w : ℂ} (hw0 : w - 0 ∉ L.lattice) :
    ContinuousAt (fun t => (t * L.derivWeierstrassPExcept 0 t / 2 + L.weierstrassPExcept 0 t -
      t * PeriodPair.derivWeierstrassP L (w - t) / 2 - PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) 0 := by
  have one_sub_commutes_ad := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have h_le_7125 := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (analytic_at_weierstrass_sub L hw0).continuousAt
  have h_loc_1476 := (analytic_at_deriv_weierstrass_p_sub L hw0).continuousAt
  have h_loc_14399 : (1 : ℂ) + id 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  exact (((((continuousAt_id.mul h_le_7125).div_const 2).add one_sub_commutes_ad).sub
    ((continuousAt_id.mul h_loc_1476).div_const 2)).sub hPc).div
    (continuousAt_const.add ((continuousAt_id.pow 2).mul (one_sub_commutes_ad.sub hPc))) h_loc_14399

theorem shifted_weierstrass_addition (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ exceptional_set L w, orbit_coordinate_index L w z ^ 2 - c - (PeriodPair.weierstrassP L z - c / 3) -
      (PeriodPair.weierstrassP L (w - z) - c / 3) = PeriodPair.weierstrassP L w - c / 3 := by
  obtain ⟨X, hX⟩ : ∃ X : ℂ → ℂ, X = fun t => orbit_coordinate_index L w t ^ 2 - c -
      (PeriodPair.weierstrassP L t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have h_mem_1673 : ∀ z ∈ exceptional_set L w, HasDerivAt X 0 z := by
    intro z hz
    have h1 := ((((weierstrass_difference_local_relation L hz).fun_pow 2).sub_const c).sub
      ((has_deriv_at_weierstrass_p_1 L hz.1).sub_const (c / 3))).sub
        ((has_deriv_at_weierstrass_p_sub L hz.2.1).sub_const (c / 3))
    rw [hX]
    refine h1.congr_deriv ?_
    have hl := deriv_sum_weierstrass_reflection L hz
    norm_num
    linear_combination hl
  obtain ⟨K, hK⟩ := (is_open_exceptional_set L w).exists_is_const_of_deriv_eq_zero
    (is_preconnected_of_countable_compl (exceptional_set_compl_countable L hw))
    (fun z hz => (h_mem_1673 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h_mem_1673 z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have one_sub_commutes_ad := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hPc := (analytic_at_weierstrass_sub L hw0).continuousAt
  obtain ⟨nu, h_loc_6260⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have h_cont_67 : ContinuousAt nu 0 := by rw [h_loc_6260]; exact weierstrass_intercept_identity L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -2 * nu t + t ^ 2 * nu t ^ 2 - c -
      (L.weierstrassPExcept 0 t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have hlo_107 : ContinuousAt E 0 := by
    rw [hE]
    exact ((((continuousAt_const.mul h_cont_67).add ((continuousAt_id.pow 2).mul (h_cont_67.pow 2))).sub
      continuousAt_const).sub (one_sub_commutes_ad.sub continuousAt_const)).sub (hPc.sub continuousAt_const)
  have h_loc_1940 : E 0 = PeriodPair.weierstrassP L w - c / 3 := by
    rw [hE, h_loc_6260]
    simp
    try ring
  have h_loc_16937 : ∀ z ∈ exceptional_set L w, X z = E z := by
    intro z hz
    have h_loc_8439 : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hX, hE, h_loc_6260]
    exact chord_square_sub_identity c z (orbit_coordinate_index L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z) h_loc_8439
      (sub_ne_zero.mpr hz.2.2) (weierstrass_p_split_zero L z) (deriv_weierstrass_p_split_zero L z) (deriv_sum_weierstrass_reflection L hz)
  have := nhds_within_exceptional_set_ne_bot L hw
  have h1 : Tendsto E (𝓝[exceptional_set L w] 0) (𝓝 (E 0)) := tendsto_within_of_continuous_at hlo_107
  have h2 : Tendsto E (𝓝[exceptional_set L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← h_loc_16937 z hz, hK z hz])
  have h_loc_7200 : K = PeriodPair.weierstrassP L w - c / 3 := by rw [tendsto_nhds_unique h2 h1, h_loc_1940]
  intro z hz
  have := hK z hz
  rw [hX] at this
  exact this.trans h_loc_7200

theorem weierstrass_shifted_addition (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ exceptional_set L w, -(PeriodPair.derivWeierstrassP L z / 2 + orbit_coordinate_index L w z *
      ((PeriodPair.weierstrassP L w - c / 3) - (PeriodPair.weierstrassP L z - c / 3))) =
        PeriodPair.derivWeierstrassP L w / 2 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ → ℂ, Y = fun t => -(PeriodPair.derivWeierstrassP L t / 2 +
      orbit_coordinate_index L w t * ((PeriodPair.weierstrassP L w - c / 3) -
        (PeriodPair.weierstrassP L t - c / 3))) := ⟨_, rfl⟩
  have h_le_8416 : ∀ z ∈ exceptional_set L w, HasDerivAt Y 0 z := by
    intro z hz
    have h1 := (((has_deriv_at_weierstrass_p_deriv L hz.1).div_const 2).add ((weierstrass_difference_local_relation L hz).mul
      ((hasDerivAt_const z (PeriodPair.weierstrassP L w - c / 3)).sub
        ((has_deriv_at_weierstrass_p_1 L hz.1).sub_const (c / 3))))).neg
    rw [hY]
    refine h1.congr_deriv ?_
    have hl := deriv_sum_weierstrass_reflection L hz
    have h_loc_5661 := shifted_weierstrass_addition L c hw z hz
    have e1 := L.derivWeierstrassP_sq z hz.1
    have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
    have eva_108 : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
      sub_ne_zero.mpr hz.2.2
    simp only [Pi.sub_apply]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) eva_108)
    linear_combination (-(2 * orbit_coordinate_index L w z * (PeriodPair.weierstrassP L z -
      PeriodPair.weierstrassP L (w - z)) - PeriodPair.derivWeierstrassP L z -
        PeriodPair.derivWeierstrassP L (w - z))) * hl + e1 - e2 +
      4 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) ^ 2 * h_loc_5661
  obtain ⟨K, hK⟩ := (is_open_exceptional_set L w).exists_is_const_of_deriv_eq_zero
    (is_preconnected_of_countable_compl (exceptional_set_compl_countable L hw))
    (fun z hz => (h_le_8416 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h_le_8416 z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have one_sub_commutes_ad := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have h_le_7125 := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (analytic_at_weierstrass_sub L hw0).continuousAt
  have h_loc_1476 := (analytic_at_deriv_weierstrass_p_sub L hw0).continuousAt
  obtain ⟨nu, h_loc_6260⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have h_cont_67 : ContinuousAt nu 0 := by rw [h_loc_6260]; exact weierstrass_intercept_identity L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -(L.derivWeierstrassPExcept 0 t / 2 +
      t * nu t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) -
      ((PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t +
        t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) *
          (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)) +
        (L.derivWeierstrassPExcept 0 t - PeriodPair.derivWeierstrassP L (w - t)) / 2) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) := ⟨_, rfl⟩
  have h_loc_17103 : ∀ z ∈ exceptional_set L w, Y z = E z := by
    intro z hz
    have h_loc_8439 : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hY, hE, h_loc_6260]
    exact chord_neg_identity c z (orbit_coordinate_index L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z)
      (PeriodPair.weierstrassP L w) h_loc_8439
      (sub_ne_zero.mpr hz.2.2) (weierstrass_p_split_zero L z) (deriv_weierstrass_p_split_zero L z) (deriv_sum_weierstrass_reflection L hz)
  have := nhds_within_exceptional_set_ne_bot L hw
  have hg0 := has_deriv_at_weierstrass_p_sub L (w := w) (z := 0) hw0
  have exists_bounded_automorphy_factor_1 := (hasDerivAt_iff_tendsto_slope_zero.mp hg0).neg
  have hS : Tendsto (fun t => (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t)
      (𝓝[exceptional_set L w] 0) (𝓝 (PeriodPair.derivWeierstrassP L w)) := by
    have e : ∀ t : ℂ, -(t⁻¹ • (PeriodPair.weierstrassP L (w - (0 + t)) -
        PeriodPair.weierstrassP L (w - 0))) =
        (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t := by
      intro t
      simp only [smul_eq_mul, zero_add, sub_zero]
      ring
    have h3 := exists_bounded_automorphy_factor_1.congr e
    rw [neg_neg, sub_zero] at h3
    exact h3.mono_left (nhds_within_exceptional_le L w)
  have tid : Tendsto (fun t : ℂ => t) (𝓝[exceptional_set L w] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have etale_solution_of_mem_span_pow_mul := tendsto_within_of_continuous_at (s := exceptional_set L w) one_sub_commutes_ad
  have etale_solution_span_pow := tendsto_within_of_continuous_at (s := exceptional_set L w) h_le_7125
  have eval_annihilator_eq_zero_iff := tendsto_within_of_continuous_at (s := exceptional_set L w) hPc
  have packing_degree_bound_1 := tendsto_within_of_continuous_at (s := exceptional_set L w) h_loc_1476
  have first_factor_relation_of_product := tendsto_within_of_continuous_at (s := exceptional_set L w) h_cont_67
  have mem_103 : Tendsto (fun _ : ℂ => PeriodPair.weierstrassP L w) (𝓝[exceptional_set L w] 0)
      (𝓝 (PeriodPair.weierstrassP L w)) := tendsto_const_nhds
  have h_loc_22642 := (tendsto_const_nhds (x := (1 : ℂ))).add ((tid.pow 2).mul (etale_solution_of_mem_span_pow_mul.sub eval_annihilator_eq_zero_iff))
  have h_loc_14399 : (1 : ℂ) + 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  have hlim := ((((etale_solution_span_pow.div_const 2).add ((tid.mul first_factor_relation_of_product).mul (mem_103.sub etale_solution_of_mem_span_pow_mul))).sub
    (((hS.add ((tid.mul (mem_103.sub etale_solution_of_mem_span_pow_mul)).mul (etale_solution_of_mem_span_pow_mul.sub eval_annihilator_eq_zero_iff))).add ((etale_solution_span_pow.sub packing_degree_bound_1).div_const 2)).div
      h_loc_22642 h_loc_14399))).neg
  have h2 : Tendsto E (𝓝[exceptional_set L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← h_loc_17103 z hz, hK z hz])
  rw [hE] at h2
  have wed_100 := tendsto_nhds_unique h2 hlim
  have h_loc_7200 : K = PeriodPair.derivWeierstrassP L w / 2 := by
    rw [wed_100]
    simp
    try ring
  intro z hz
  have := hK z hz
  rw [hY] at this
  exact this.trans h_loc_7200

theorem exists_not_mem_countable_complex {S : Set ℂ} (h : S.Countable) : ∃ t, t ∉ S := by
  obtain ⟨t, ht⟩ := nonempty_of_countable_compl (V := Sᶜ) (by simpa using h)
  exact ⟨t, ht⟩

theorem affine_point_congr_1 {W : WeierstrassCurve ℂ} {x y x' y' : ℂ} {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = .some x' y' h' := by
  subst hx
  subst hy
  rfl

theorem period_point_add_of_exceptional (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) {z : ℂ}
    (hz : z ∈ exceptional_set L w) :
    residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) z + residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) (w - z) =
      residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) w := by
  have hX := shifted_weierstrass_addition L c hw z hz
  have hY := weierstrass_shifted_addition L c hw z hz
  rw [weierstrass_marked_value_relation L c hz.1, weierstrass_marked_value_relation L c hz.2.1, weierstrass_marked_value_relation L c hw]
  have eva_108 : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hx : residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value L c z ≠ residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value L c (w - z) := by
    simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value]
    intro e
    exact eva_108 (by linear_combination e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have exists_bounded_automorphy_factor_1 : (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c).toAffine.slope (residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value L c z) (residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value L c (w - z))
      (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function L z) (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function L (w - z)) = orbit_coordinate_index L w z := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hx' : residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value L c z - residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value L c (w - z) ≠ 0 := sub_ne_zero.mpr hx
    unfold orbit_coordinate_index
    rw [div_eq_div_iff hx' (mul_ne_zero two_ne_zero eva_108)]
    simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value, residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function]
    ring
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  rw [exists_bounded_automorphy_factor_1]
  refine ⟨?_, ?_⟩
  · simp only [WeierstrassCurve.Affine.addX, residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve, residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value]
    linear_combination hX
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve,
      residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value, residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function]
    linear_combination hY - orbit_coordinate_index L w z * hX

theorem period_point_add_lattice (L : PeriodPair) (c z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) (z + l) =
      residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) z := by
  by_cases hz : z ∈ L.lattice
  · rw [weierstrass_period_relation_zero L c hz, weierstrass_period_relation_zero L c (L.lattice.add_mem hz hl)]
  · have h_le_1280 : z + l ∉ L.lattice := fun h => hz ((add_mem_lattice_iff L hl).mp h)
    rw [weierstrass_marked_value_relation L c hz, weierstrass_marked_value_relation L c h_le_1280]
    simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value, residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function, weierstrass_p_add_period L z hl, deriv_weierstrass_p_add_period L z hl]

theorem period_point_neg (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) (-z) =
      -residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) z := by
  have hnz : -z ∉ L.lattice := fun h => hz (by simpa using L.lattice.neg_mem h)
  rw [weierstrass_marked_value_relation L c hnz, weierstrass_marked_value_relation L c hz, WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value, residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function,
    WeierstrassCurve.Affine.negY, residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve, PeriodPair.weierstrassP_neg,
    PeriodPair.derivWeierstrassP_neg]
  refine ⟨trivial, ?_⟩
  ring

theorem period_point_addition_1 (L : PeriodPair) (c w z : ℂ) (hw : w ∉ L.lattice) :
    residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) z + residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) (w - z) =
      residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) w := by
  by_cases hz : z ∈ L.lattice
  · rw [weierstrass_period_relation_zero L c hz, zero_add, sub_eq_add_neg, period_point_add_lattice L c w (L.lattice.neg_mem hz)]
  by_cases hwz : w - z ∈ L.lattice
  · rw [weierstrass_period_relation_zero L c hwz, add_zero]
    have e : z = w + -(w - z) := by ring
    rw [e, period_point_add_lattice L c w (L.lattice.neg_mem hwz)]
  have vector_submodule_of_matrix := exceptional_set_compl_countable L hwz
  have h_loc_15405 : {t : ℂ | z + t ∈ L.lattice}.Countable := by
    refine ((period_lattice_countable_1 L).image (fun l => l - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  have h_loc_6015 : {t : ℂ | t ∈ (L.lattice : Set ℂ)ᶜ ∧
      PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L z = 0}.Countable := by
    obtain ⟨p, hp, hpne⟩ := exists_weierstrass_p_ne L (PeriodPair.weierstrassP L z)
    exact countable_zeros_of_analytic (is_preconnected_compl_countable (period_lattice_countable_1 L))
      (fun t ht => (L.analyticOnNhd_weierstrassP t ht).sub analyticAt_const) hp
      (sub_ne_zero.mpr hpne)
  have block_matrix_data : {t : ℂ | z + t ∈ (exceptional_set L w)ᶜ}.Countable := by
    refine ((exceptional_set_compl_countable L hw).image (fun u => u - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  obtain ⟨t, ht⟩ := exists_not_mem_countable_complex
    (((vector_submodule_of_matrix.union (period_lattice_countable_1 L)).union (h_loc_15405.union h_loc_6015)).union block_matrix_data)
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, not_not, Set.mem_ofPred_eq,
    SetLike.mem_coe] at ht
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ht
  have g1 := period_point_add_of_exceptional L c hwz h1
  have g2 : z ∈ exceptional_set L (z + t) := by
    refine ⟨hz, ?_, ?_⟩
    · rw [show z + t - z = t by ring]; exact h2
    · rw [show z + t - z = t by ring]
      intro e
      exact h4 ⟨h2, sub_eq_zero.mpr e.symm⟩
  have lift_compatibility_of_intertwining := period_point_add_of_exceptional L c hw h5
  have level_subgroup_of_matrix_and_polynomial := period_point_add_of_exceptional L c h3 g2
  rw [show z + t - z = t by ring] at level_subgroup_of_matrix_and_polynomial
  rw [show w - (z + t) = w - z - t by ring] at lift_compatibility_of_intertwining
  rw [← g1, ← add_assoc, level_subgroup_of_matrix_and_polynomial, lift_compatibility_of_intertwining]

theorem period_point_add (L : PeriodPair) (c a b : ℂ) :
    residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) (a + b) =
      residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) a + residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) b := by
  by_cases hab : a + b ∈ L.lattice
  · rw [weierstrass_period_relation_zero L c hab]
    by_cases ha : a ∈ L.lattice
    · have hb : b ∈ L.lattice := by
        have := L.lattice.sub_mem hab ha
        rwa [add_sub_cancel_left] at this
      rw [weierstrass_period_relation_zero L c ha, weierstrass_period_relation_zero L c hb, add_zero]
    · have hb : b = -a + (a + b) := by ring
      rw [hb, period_point_add_lattice L c (-a) hab,     period_point_neg L c ha, add_neg_cancel]
  · have := period_point_addition_1 L c (a + b) a hab
    rw [show a + b - a = b by ring] at this
    exact this.symm

theorem period_point_eq_zero_iff (L : PeriodPair) (c z : ℂ) :
    residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c) z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h => ?_, weierstrass_period_relation_zero L c⟩
  by_contra hz
  rw [weierstrass_marked_value_relation L c hz] at h
  exact WeierstrassCurve.Affine.Point.some_ne_zero _ h

theorem period_curve_pair_condition (L : PeriodPair) (c : ℂ) :
    Function.Surjective (residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L c (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L c)) := by
  intro P0
  rcases P0 with _ | ⟨x0, frame_residual, h0⟩
  · exact ⟨0, weierstrass_period_relation_zero L c (Submodule.zero_mem _)⟩
  · obtain ⟨z, hz, hPz⟩ := weierstrass_p_surjective_off_lattice L (x0 + c / 3)
    have hx : residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value L c z = x0 := by simp [residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value, hPz]
    have e1 := (weierstrass_period_relation L c hz).1
    have e0 := h0.1
    rw [WeierstrassCurve.Affine.equation_iff'] at e1 e0
    rw [hx] at e1
    simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve] at e1 e0
    have hy : (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function L z - frame_residual) * (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function L z + frame_residual) = 0 := by
      linear_combination e1 - e0
    rcases mul_eq_zero.mp hy with h | h
    · refine ⟨z, ?_⟩
      rw [weierstrass_marked_value_relation L c hz]
      exact affine_point_congr_1 hx (sub_eq_zero.mp h)
    · refine ⟨-z, ?_⟩
      rw [period_point_neg L c hz, weierstrass_marked_value_relation L c hz, WeierstrassCurve.Affine.Point.neg_some]
      refine affine_point_congr_1 hx ?_
      simp only [WeierstrassCurve.Affine.negY, residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve]
      linear_combination -h

theorem sub_mem_lattice_of_values_eq (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b)
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b) :
    a - b ∈ L.lattice := by
  have heq : residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L 0 (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L 0) a =
      residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L 0 (residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_weierstrass_curve L 0) b := by
    rw [weierstrass_marked_value_relation L 0 ha, weierstrass_marked_value_relation L 0 hb]
    simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.U.shifted_weierstrass_value, residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_pair_function, hP, hD]
  have h1 := period_point_add L 0 a (-b)
  rw [period_point_neg L 0 hb, ← heq, add_neg_cancel, ← sub_eq_add_neg] at h1
  exact (period_point_eq_zero_iff L 0 (a - b)).mp h1

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.AnalyticWeierstrass

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

theorem weierstrass_polynomial_result : residue_matrix_condition_6.WeierstrassPolynomials_1.U.zeta_curve_condition := fun L a b ha hb hP hD =>
  AnalyticWeierstrass.sub_mem_lattice_of_values_eq L a b ha hb hP hD

theorem weierstrass_zeta_identity_1 : residue_matrix_condition_6.WeierstrassPolynomials_1.U.zeta_period_condition_1 := fun L c w z hw => AnalyticWeierstrass.period_point_addition_1 L c w z hw

theorem weierstrass_zeta_estimate : residue_matrix_condition_6.WeierstrassPolynomials_1.U.zeta_weierstrass_relation := fun L c a b => AnalyticWeierstrass.period_point_add L c a b

theorem zeta_weierstrass_identity : residue_matrix_condition_6.WeierstrassPolynomials_1.U.weierstrass_p_surjectivity_outside_lattice := fun L x0 => AnalyticWeierstrass.weierstrass_p_surjective_off_lattice L x0

theorem weierstrass_analytic_differential_condition : residue_matrix_condition_6.WeierstrassPolynomials_1.U.matrix_inv_and_det_derivative_formulas := fun L c =>
  ⟨AnalyticWeierstrass.period_point_add L c, AnalyticWeierstrass.period_point_eq_zero_iff L c, AnalyticWeierstrass.period_curve_pair_condition L c⟩

end residue_matrix_condition_6.WeierstrassPolynomials_1
