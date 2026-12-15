import P.FiltrationBreakpoints_M92743
import P.RegularOnOfSubset_M50308

noncomputable section

namespace w_arith.ProjectiveHeights_1

open HeightTransfer_1 V.SchemeSetting_1

section valuation_tuple_compatibility

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def exists_balanced_affine_rescaling (A : Subalgebra k K) (O : ValuationSubring K) (hA : ∀ a : A, (a : K) ∈ O) :
    PrimeSpectrum A :=
  ⟨(IsLocalRing.maximalIdeal O).comap (((A.val : A →+* K)).codRestrict O hA), inferInstance⟩

theorem localization_subset_valuation_ring (A : Subalgebra k K) (O : ValuationSubring K)
    (hA : ∀ a : A, (a : K) ∈ O) :
    localization_at_prime_1 A (exists_balanced_affine_rescaling A O hA) ⊆ O := by
  rintro y ⟨s, hs, hsy⟩
  have hs1 : O.valuation (s : K) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hA s)) (not_lt.1 fun hlt => hs ?_)
    exact Ideal.mem_comap.2 ((O.valuation_lt_one_iff _).2 hlt)
  have h_loc_13130 := (O.valuation_le_one_iff _).2 (hA ⟨_, hsy⟩)
  rw [map_mul, hs1, one_mul] at h_loc_13130
  exact (O.valuation_le_one_iff _).1 h_loc_13130

end valuation_tuple_compatibility

variable {M : ℕ} (X : EquivariantResidueModel M)

open Classical in
def projective_image_criterion : ProjectiveImageCriterion ℚ X.K where
  M := M
  x b := if X.x b = 0 then 1 else X.x b
  x_zero := by simp [X.one]
  x_ne b := by
    by_cases h : X.x b = 0
    · simp [h]
    · simp [h]
  integral_comparison_eq := by
    rw [eq_top_iff, ← X.top]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨b, rfl⟩
    by_cases h : X.x b = 0
    · rw [h]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨b, by simp [h]⟩

theorem valuation_extension_condition_204 : number_field_generation_condition := by
  intro h_loc_5310 h_loc_1609 h_loc_2020 M X h_loc_5913
  have hT : HasTrdeg_1 ℚ X.K X.n := ⟨X.x ∘ X.T, X.basis⟩
  refine h_loc_2020.1 ℚ X.K X.n hT fun _ => ?_
  obtain ⟨-, m, ω, h_loc_10636, hω⟩ := h_loc_5913
  obtain ⟨J, A, hA, hcov⟩ := h_loc_5310 ℚ X.K X.n hT ⟨projective_image_criterion X⟩
  refine ⟨hT, m, ω, h_loc_10636, fun i O hO => ?_⟩
  obtain ⟨j, hj⟩ := hcov O hO
  exact regular_on_of_subset (localization_subset_valuation_ring (A j) O fun a => hj a a.2)
    (h_loc_1609 ℚ X.K X.n m (A j) (hA j) hT (ω i) (hω i) _)

end w_arith.ProjectiveHeights_1
