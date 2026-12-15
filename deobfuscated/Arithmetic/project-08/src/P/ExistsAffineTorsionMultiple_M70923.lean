module
public import P.WeierstrassTransform_M74803
public import P.ReciprocalPolynomialAeval_M55523
public import P.RatfuncPoleExpansion_M92800
public import P.FgAdjoinAndIsTranscendenceBasis_M31528
public import P.IntegralityOfPowerRelations_M28695
public import P.InfinitePlaceLogSum_M94804

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

open Classical in
private theorem exists_affine_torsion_multiple {F : Type} [Field F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (hp : p.Prime) (h5 : 5 ≤ p)
    (hT : addOrderOf T = p) (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
    ∃ (e s : F) (h : W.toAffine.Nonsingular e s), k • T = .some e s h ∧ s ≠ 0 := by
  obtain ⟨val_151, hkp⟩ := Finset.mem_Ico.mp hk
  have eva_108 : ∀ m : ℕ, 0 < m → m < 2 * p → m ≠ p → m • T ≠ 0 := by
    intro m hm0 hm hmp h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hT] at hd
    obtain ⟨c, hc⟩ := hd
    rcases c with _ | _ | c
    · omega
    · omega
    · nlinarith
  have matrix_comparison_of_local_data : k • T ≠ 0 := eva_108 k (by omega) (by omega) (by omega)
  match hQ : k • T with
  | .zero => exact absurd hQ matrix_comparison_of_local_data
  | .some e s h =>
    refine ⟨e, s, h, rfl, fun hs => ?_⟩
    have hneg : -(k • T) = k • T := by
      rw [hQ, Affine.Point.neg_some]
      congr 1
      simp [Affine.negY, h₁, h₃, hs]
    have h2 : (2 * k) • T = 0 := by
      rw [mul_comm, mul_nsmul, two_nsmul]
      nth_rewrite 1 [← hneg]
      exact neg_add_cancel _
    refine eva_108 (2 * k) (by omega) (by omega) (fun h2p => ?_) h2
    have h_loc_17252 := hp.eq_one_or_self_of_dvd 2 ⟨k, h2p.symm⟩
    omega

open Classical in
theorem prime_curve_criterion : elliptic_series_condition := by
  intro F _ _ W p T h₁ h₂ h₃ hΔ hp h5 hT
  rw [rational_condition_iff_zero]
  refine velu_error_eq_zero_of_degree_lt _ _ _ _ (fun k hk => ?_) (num_degree_lt_denom_degree _ _ _ _)
  obtain ⟨e, s, h, hQ, hs⟩ := exists_affine_torsion_multiple W p T h₁ h₃ hp h5 hT k hk
  have hx : (k • T).xRep 0 = e := by simp [hQ, Affine.Point.xRep_some]
  have h_loc_11649 : s ^ 2 = e ^ 3 + W.a₄ * e + W.a₆ := by
    have h0 := h.1
    rw [Affine.equation_iff] at h0
    rw [h₁, h₂, h₃] at h0
    linear_combination h0
  rw [hx]
  exact field_algebra_criterion_6 F W.a₄ W.a₆ e s _ _ h_loc_11649 hs (RatFunc.isCoprime_num_denom _)
    (num_degree_lt_denom_degree _ _ _ _)
    (torsion_multiple_coordinates W p T h₁ h₂ h₃ hT k hk e s h hQ)

end Corollaries_1
