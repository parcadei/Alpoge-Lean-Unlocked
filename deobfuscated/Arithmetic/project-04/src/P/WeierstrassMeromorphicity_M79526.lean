module

public import P.WeierstrassUniformizationCoordinate_M78254

public section

namespace Corollaries_1

open Filter Topology

variable (L : PeriodPair)

private lemma preconnected_lattice_compl : IsPreconnected (L.lattice : Set ℂ)ᶜ := by
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  exact ((Set.to_countable _).isConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])).isPreconnected

private lemma has_deriv_at_weierstrass_p {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  simpa using (L.differentiableOn_weierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

private lemma weierstrass_differential_identity_2 {z : ℂ} (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z *
      (deriv L.derivWeierstrassP z - (6 * L.weierstrassP z ^ 2 - L.g₂ / 2)) = 0 := by
  have hP := has_deriv_at_weierstrass_p L hz
  have hQ := (L.differentiableOn_derivWeierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
  have hsq : (fun w ↦ L.derivWeierstrassP w ^ 2) =ᶠ[𝓝 z]
      fun w ↦ 4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃ := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact L.derivWeierstrassP_sq w hw
  have h := (hQ.pow 2).unique
    ((((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃ |>.congr_of_eventuallyEq hsq)
  simp only [Nat.cast_ofNat] at h
  linear_combination h / 2

private lemma exists_deriv_weierstrass_p_ne_zero :
    ∃ z ∉ L.lattice, L.derivWeierstrassP z ≠ 0 := by
  by_contra! h
  obtain ⟨c, hc⟩ := L.isClosed_lattice.isOpen_compl.exists_is_const_of_deriv_eq_zero
    (preconnected_lattice_compl L) L.differentiableOn_weierstrassP
    fun z hz ↦ by rw [PeriodPair.deriv_weierstrassP]; exact h z hz
  have hconst : L.weierstrassP =ᶠ[𝓝[≠] 0] fun _ ↦ c := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with w hw (hw0 : w ≠ 0)
    exact hc w fun hl ↦ hw ⟨hl, hw0⟩
  have : meromorphicOrderAt L.weierstrassP 0 = ((-2 : ℤ) : WithTop ℤ) := by
    rw [L.order_weierstrassP 0 (zero_mem _)]
    norm_num
  classical
  rw [meromorphicOrderAt_congr hconst, meromorphicOrderAt_const] at this
  split_ifs at this
  · exact WithTop.top_ne_coe this
  · norm_num at this

private lemma deriv_weierstrass_p_prime {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  obtain ⟨z₀, hz₀, eva_108⟩ := exists_deriv_weierstrass_p_ne_zero L
  have hopen := L.isClosed_lattice.isOpen_compl
  have han : AnalyticOnNhd ℂ
      (fun w ↦ deriv L.derivWeierstrassP w - (6 * L.weierstrassP w ^ 2 - L.g₂ / 2))
      (L.lattice : Set ℂ)ᶜ :=
    L.analyticOnNhd_derivWeierstrassP.deriv.sub
      ((analyticOnNhd_const.mul (L.analyticOnNhd_weierstrassP.pow 2)).sub analyticOnNhd_const)
  have house_zero_2 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (preconnected_lattice_compl L) hz₀ (by
      filter_upwards [hopen.mem_nhds hz₀,
        (L.analyticOnNhd_derivWeierstrassP z₀ hz₀).continuousAt.eventually_ne eva_108] with w hw hw'
      exact (mul_eq_zero.mp (weierstrass_differential_identity_2 L hw)).resolve_left hw') hz
  exact sub_eq_zero.mp house_zero_2

theorem weierstrass_meromorphicity_1 : weierstrass_p_first_and_second_derivatives := fun L _ hz ↦
  ⟨has_deriv_at_weierstrass_p L hz, deriv_weierstrass_p_prime L hz ▸
    (L.differentiableOn_derivWeierstrassP.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt⟩

end Corollaries_1
