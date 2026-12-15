import P.ExistsValuationAdaptedCoordinates_M66415
import Mathlib.RingTheory.Nullstellensatz

noncomputable section

open MvPolynomial

namespace w_arith.PolynomialLinearAlgebra_1.Core

private def valuation_growth_of_transcendental {n : ℕ} (ξ η : Hyperbolic_1.Space_1 n) : MvPolynomial (Fin n) ℂ :=
  open Classical in
  if h : ∃ j, η j ≠ ξ j then X h.choose - C (η h.choose) else 1

private lemma separating_eval_self_ne_zero {n : ℕ} (ξ η : Hyperbolic_1.Space_1 n) : eval ξ (valuation_growth_of_transcendental ξ η) ≠ 0 := by
  unfold valuation_growth_of_transcendental
  split_ifs with h
  · simpa [sub_eq_zero] using (h.choose_spec).symm
  · simp

private lemma separating_eval_other_eq_zero {n : ℕ} {ξ η : Hyperbolic_1.Space_1 n} (eva_108 : η ≠ ξ) :
    eval η (valuation_growth_of_transcendental ξ η) = 0 := by
  have h : ∃ j, η j ≠ ξ j := Function.ne_iff.mp eva_108
  simp [valuation_growth_of_transcendental, h]

theorem intermediate_field_zero_locus_condition : intermediate_field_continuity_9 := by
  intro h_loc_23042 n r Y _ U g hU hg hfin x hx
  classical
  obtain ⟨I, h_loc_2541, hlo_136⟩ := h_loc_23042 n r Y U g hU hg
  set ξ := U.p x
  have hS : (U.p '' {z ∈ U.Ω | ∀ i, g i z = 0}).Finite := hfin.image _
  set s : MvPolynomial (Fin n) ℂ := ∏ η ∈ hS.toFinset, valuation_growth_of_transcendental ξ η with hs
  have h_ne_zero_865 : eval ξ s ≠ 0 := by
    rw [hs, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun η _ => separating_eval_self_ne_zero ξ η
  have h_ne_zero_880 : eval ξ U.Δ ≠ 0 := hU.2.1 x hx
  have h_loc_1568 : ∀ k, U.Δ * s * (MvPolynomial.X k - C (ξ k)) ∈ I.radical := by
    intro k
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro ζ hζ
    rw [mem_zeroLocus_iff] at hζ
    by_cases h_ne_zero_1105 : eval ζ U.Δ = 0
    · simp [h_ne_zero_1105]
    have hmem : ζ ∈ U.p '' {z ∈ U.Ω | ∀ i, g i z = 0} := by
      rw [h_loc_2541]
      exact ⟨h_ne_zero_1105, hζ⟩
    by_cases h_loc_7946 : ζ = ξ
    · simp [h_loc_7946]
    have : eval ζ s = 0 := by
      rw [hs, map_prod]
      exact Finset.prod_eq_zero (hS.mem_toFinset.mpr hmem) (separating_eval_other_eq_zero h_loc_7946)
    simp [this]
  choose m hm using fun k => (h_loc_1568 k)
  set E := ∑ k, m k
  refine ⟨E, (U.Δ * s) ^ E, ?_, fun k => ?_⟩
  · rw [map_pow, map_mul]
    exact pow_ne_zero _ (mul_ne_zero h_ne_zero_880 h_ne_zero_865)
  · have h_loc_17787 : (U.Δ * s) ^ E * (MvPolynomial.X k - C (ξ k)) ^ E ∈ I := by
      rw [← mul_pow]
      exact I.pow_mem_of_pow_mem (hm k) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    obtain ⟨a, ha, heq⟩ := hlo_136 _ h_loc_17787
    refine ⟨a, ha, fun z hz => ?_⟩
    rw [← heq z hz]
    simp

end w_arith.PolynomialLinearAlgebra_1.Core
