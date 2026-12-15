module
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.subfield_comparison
open MvPolynomial Module

theorem zero_locus_of_positive_differential_rank {E K : Type} [Field E] [IsAlgClosed E] [Field K] [Algebra E K] {n : ℕ}
    {ξ : Fin n → K} (hadj : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    (hpos : 0 < finrank K (KaehlerDifferential E K)) :
    (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K))).Infinite := by
  classical
  set I := RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K) with h_arg_6165
  have hI : I.IsPrime := RingHom.ker_isPrime _
  intro hfin
  have h_loc_1568 : vanishingIdeal E (zeroLocus E I) = I := by
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical]
  by_cases exists_ad_nilpotent_eigenvector_of_row_pairings : ∃ x ∈ zeroLocus E I, ∀ p : MvPolynomial (Fin n) E, aeval x p = 0 → aeval ξ p = 0
  · obtain ⟨x, -, hx⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings
    have h_loc_2015 : ∀ l, ξ l = algebraMap E K (x l) := fun l => by
      have := hx (X l - C (x l)) (by simp)
      simpa [sub_eq_zero] using this
    have hle : IntermediateField.adjoin E (Set.range ξ) ≤ ⊥ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      rw [h_loc_2015 l]
      exact IntermediateField.algebraMap_mem _ _
    have hsurj : Function.Surjective (algebraMap E K) := fun y =>
      IntermediateField.mem_bot.1 (hle (hadj ▸ IntermediateField.mem_top))
    haveI := KaehlerDifferential.subsingleton_of_surjective E K hsurj
    simp [Module.finrank_zero_of_subsingleton] at hpos
  · push_neg at exists_ad_nilpotent_eigenvector_of_row_pairings
    choose! p hp0 hpne using exists_ad_nilpotent_eigenvector_of_row_pairings
    have hq' : ∏ x ∈ hfin.toFinset, p x ∈ vanishingIdeal E (zeroLocus E I) := by
      intro y hy
      rw [map_prod]
      exact Finset.prod_eq_zero (hfin.mem_toFinset.2 hy) (hp0 y hy)
    have hq : ∏ x ∈ hfin.toFinset, p x ∈ I := h_loc_1568.le hq'
    have tan_101 : aeval ξ (∏ x ∈ hfin.toFinset, p x) = 0 := RingHom.mem_ker.1 hq
    rw [map_prod] at tan_101
    exact Finset.prod_ne_zero_iff.2 (fun x hx => hpne x (hfin.mem_toFinset.1 hx)) tan_101

end Corollaries_1.LogCotangent_1.subfield_comparison
