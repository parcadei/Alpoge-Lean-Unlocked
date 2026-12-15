module
public import P.SequenceBound_M90933
import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1

theorem exceptional_of_exceptional_restriction {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} {m m' : ℕ} (hx : polynomial_coordinate_family_condition T ρ x)
    (hρ : ∀ i ∉ T, Bounded_1 m (ρ i)) (hex : Exceptional_1 m' fun t : T => x t) :
    ∃ s ∈ T, ∃ ρ' : ι → MvPolynomial ι ℤ, polynomial_coordinate_family_condition (T.erase s) ρ' x ∧
      (∀ i ∉ T.erase s, Bounded_1 (joint_bound m m') (ρ' i)) ∧ ∀ i ∉ T, ρ' i = ρ i := by
  obtain ⟨H, hH, h_loc_24104, h_loc_17913⟩ := hex
  have hsize : m' * (m' + 1) ≤ (m' + 1) ^ (m' + 1) := by
    rcases Nat.eq_zero_or_pos m' with rfl | hm
    · simp
    · calc m' * (m' + 1) ≤ (m' + 1) ^ 2 := by nlinarith
        _ ≤ (m' + 1) ^ (m' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨H', s, h_loc_15332, h0, h1⟩ := h_loc_24104.exists_auxiliary_of_eval_zero hH h_loc_17913 hsize
  set P : MvPolynomial ι ℤ := rename Subtype.val H' with hP
  have hPx : aeval x P = 0 := by rw [hP, aeval_rename]; exact h0
  have hPs : aeval x (pderiv (s : ι) P) ≠ 0 := by
    rw [hP, pderiv_rename Subtype.val_injective, aeval_rename]; exact h1
  have hPl : ∀ l ∉ T, pderiv l P = 0 := by
    intro l hl
    refine pderiv_eq_zero_of_notMem_vars fun wed_100 => hl ?_
    obtain ⟨t, -, rfl⟩ := mem_vars_rename Subtype.val H' wed_100
    exact t.2
  have hPb : Bounded_1 ((m' + 1) ^ (m' + 1)) P := h_loc_15332.rename Subtype.val
  have h_loc_23778 : (s : ι) ∉ T.erase s := Finset.notMem_erase _ _
  have h_loc_21153 : ∀ i ∉ T, Function.update ρ s P i = ρ i := fun i hi =>
    Function.update_of_ne (fun (h : i = s) => hi (h ▸ s.2)) _ _
  have hnotMem : ∀ i ∉ T.erase s, i ≠ (s : ι) → i ∉ T := fun i hi his hT =>
    hi (Finset.mem_erase.mpr ⟨his, hT⟩)
  refine ⟨s, s.2, Function.update ρ s P, ⟨fun i hi => ?_, fun v wed_100 exists_det_difference_representation => ?_⟩, fun i hi => ?_,
    h_loc_21153⟩
  · by_cases his : i = s
    · rw [his, Function.update_self]; exact hPx
    · rw [h_loc_21153 i (hnotMem i hi his)]; exact hx.1 i (hnotMem i hi his)
  · have hs0 : v s = 0 := by
      have h := exists_det_difference_representation s h_loc_23778
      rw [Function.update_self, Finset.sum_eq_single (s : ι)] at h
      · exact (mul_eq_zero.mp h).resolve_right hPs
      · intro l _ hl
        by_cases h_loc_4601 : l ∈ T
        · rw [wed_100 l (Finset.mem_erase.mpr ⟨hl, h_loc_4601⟩), zero_mul]
        · rw [hPl l h_loc_4601, map_zero, mul_zero]
      · exact fun h' => absurd (Finset.mem_univ _) h'
    refine hx.2 v (fun l hl => ?_) fun i hi => ?_
    · by_cases hls : l = s
      · rw [hls]; exact hs0
      · exact wed_100 l (Finset.mem_erase.mpr ⟨hls, hl⟩)
    · have h := exists_det_difference_representation i fun h' => hi (Finset.mem_of_mem_erase h')
      rwa [h_loc_21153 i hi] at h
  · by_cases his : i = s
    · rw [his, Function.update_self]; exact Bounded_1.mono (le_max_right _ _) hPb
    · rw [h_loc_21153 i (hnotMem i hi his)]
      exact Bounded_1.mono (le_max_left _ _) (hρ i (hnotMem i hi his))

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
