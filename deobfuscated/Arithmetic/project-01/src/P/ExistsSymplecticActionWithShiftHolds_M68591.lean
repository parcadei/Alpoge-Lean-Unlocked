import Mathlib
import P.ExistsSymplecticActionWithShift_M65277

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

private lemma continuous_on_residue_weight {d : Type} (R : Polynomial (MvPolynomial d ℂ))
    {D : Set (d → ℂ)} {δ : (d → ℂ) → ℂ} (hδ : ContinuousOn δ D) :
    ContinuousOn (fun w => residue_weighted_subobject R w (δ w)) D := by
  have hsum : (fun w => residue_weighted_subobject R w (δ w)) = fun w => ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval w (R.coeff i) * δ w ^ i := by
    funext w
    simp only [residue_weighted_subobject, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [hsum]
  exact continuousOn_finsetSum _ fun i _ =>
    (MvPolynomial.continuous_eval _).continuousOn.mul (hδ.pow i)

private lemma analytic_relation_local_vanishing {d : Type} [Fintype d] (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ)
    (a : ℂ → d → ℂ) (u0 : ℂ) (hD : IsOpen D) (hc : IsPreconnected D)
    (han : AnalyticOnNhd ℂ δ D) (hN : analytic_on_domain D δ) (hind : complex_family_condition_1 u0 a)
    (house_zero_2 : ∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨P, hP0, hP⟩ := hN
  obtain ⟨R, hPR, hR⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP0 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hR
  generalize P.rootMultiplicity 0 = e at hPR
  have hsplit : ∀ w ∈ D, δ w ^ e * residue_weighted_subobject R w (δ w) = 0 := by
    intro w hw
    have hw' := hP w hw
    rw [hPR] at hw'
    simpa [residue_weighted_subobject, Polynomial.map_mul, Polynomial.map_pow] using hw'
  by_contra eva_108
  have hg : ∀ z ∈ D, residue_weighted_subobject R z (δ z) = 0 := by
    intro z h_loc_5154
    have h_exists_106 : ∃ᶠ w in 𝓝 z, δ w ≠ 0 := by
      intro exi_115
      apply eva_108
      intro w hw
      have h_loc_4184 : δ =ᶠ[𝓝 z] 0 := exi_115.mono fun x hx => by simpa using hx
      simpa using han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc h_loc_5154 h_loc_4184 hw
    by_contra h_ne_zero_105
    have hcont : ContinuousAt (fun w => residue_weighted_subobject R w (δ w)) z :=
      (continuous_on_residue_weight R han.continuousOn).continuousAt (hD.mem_nhds h_loc_5154)
    obtain ⟨w, ⟨h_loc_6396, h_loc_18451⟩, h_mem_1693⟩ :=
      ((h_exists_106.and_eventually (hcont.eventually_ne h_ne_zero_105)).and_eventually (hD.mem_nhds h_loc_5154)).exists
    exact h_loc_18451 ((mul_eq_zero.mp (hsplit w h_mem_1693)).resolve_left (pow_ne_zero _ h_loc_6396))
  apply hR
  apply hind
  filter_upwards [house_zero_2] with u hu
  have hgu := hg (a u) hu.1
  rwa [hu.2, residue_weighted_subobject, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hgu

private lemma analytic_at_mv_polynomial_eval_comp {d : Type} [Fintype d] {a : ℂ → d → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ a z) (P : MvPolynomial d ℂ) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval (a w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (((ContinuousLinearMap.proj i : (d → ℂ) →L[ℂ] ℂ).analyticAt _).comp ha)

theorem exists_symplectic_action_with_shift_holds : exists_symplectic_action_with_shift := by
  intro d _
  refine ⟨fun D δ a u0 hD hc han hN hind house_zero_2 => analytic_relation_local_vanishing D δ a u0 hD hc han hN hind house_zero_2,
    ?_⟩
  intro Δ a hΔ ha hI u hu P hP
  apply hI
  intro w hw
  have hA : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (a v) P) Δ :=
    fun v wed_100 => analytic_at_mv_polynomial_eval_comp (ha v wed_100) P
  simpa using hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu hP hw

end SiegelGeometry.holds_for_admissible_forms
