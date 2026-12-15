module

public import P.WeightBoundOfPointwiseLe_M11702

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : BlowupSequenceOpenCover L)

theorem transformed_frame_vanishes (m : ℕ) (v : PrimeSumParameters_1 L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ}
    (hV : V ∉ A) : galois_weight_pairing_2 m (E.frame_vanishing_and_independence (restrict_galois_prime_data E v A)) (E.frame_vanishing_and_independence (E.transform_prime_data v V)) = 0 := by
  classical
  have h_loc_18428 : ∀ {i i' : ℕ}, i < i' → ∀ μ, μ ∈ E.g.tendsto_centered_value_log i → μ ∈ E.g.tendsto_centered_value_log i' → False := by
    intro i i' h μ hμ hμ'
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hμ hμ'
    have hii : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
    have hle : ((i : ℝ) + 1) * E.g.η ≤ (i' : ℝ) * E.g.η :=
      mul_le_mul_of_nonneg_right hii E.g.inv_sq_pos.le
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) E.g.beta_condition.le
    linarith [hμ.2, hμ'.1]
  have hdisj : ∀ {j j' : ℕ}, j ≠ j' → ∀ μ, μ ∈ E.real_slice j → μ ∈ E.real_slice j' → False := by
    intro j j' h_loc_15441 μ hμ hμ'
    simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion] at hμ hμ'
    obtain ⟨t, ht, hμt⟩ := hμ
    obtain ⟨t', ht', h_loc_17532⟩ := hμ'
    rcases lt_trichotomy t t' with h | rfl | h
    · exact h_loc_18428 h μ hμt h_loc_17532
    · simp only [BlowupSequenceOpenCover.eli_100, Finset.mem_Ico] at ht ht'
      rcases Nat.lt_or_gt_of_ne h_loc_15441 with h | h
      · have : (j + 1) * E.N₁ ≤ j' * E.N₁ := Nat.mul_le_mul_right _ h
        omega
      · have : (j' + 1) * E.N₁ ≤ j * E.N₁ := Nat.mul_le_mul_right _ h
        omega
    · exact h_loc_18428 h μ h_loc_17532 hμt
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ τ k μ, E.frame_vanishing_and_independence (restrict_galois_prime_data E v A) τ k μ * E.frame_vanishing_and_independence (E.transform_prime_data v V) τ k μ = 0 := by
    intro τ k μ
    simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence, restrict_galois_prime_data, BlowupSequenceOpenCover.transform_prime_data]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    by_cases h_loc_15441 : j = j'
    · subst h_loc_15441
      by_cases hA : E.galois_index_step (τ, j) ∈ A
      · have eva_108 : E.galois_index_step (τ, j) ≠ V := fun h => hV (h ▸ hA)
        simp [eva_108]
      · simp [hA]
    · by_cases hμ : μ ∈ E.real_slice j
      · by_cases hμ' : μ ∈ E.real_slice j'
        · exact (hdisj h_loc_15441 μ hμ hμ').elim
        · simp [Set.indicator, hμ']
      · simp [Set.indicator, hμ]
  unfold galois_weight_pairing_2 profile_comparison
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun k _ => ?_
  have hz : ∀ μ : ℝ, ((E.frame_vanishing_and_independence (restrict_galois_prime_data E v A) τ k μ : ℝ) * (E.frame_vanishing_and_independence (E.transform_prime_data v V) τ k μ : ℝ)) / μ = 0 := by
    intro μ
    rw [← NNReal.coe_mul, exists_ad_nilpotent_eigenvector_of_row_pairings, NNReal.coe_zero, zero_div]
  simp only [hz, MeasureTheory.integral_zero]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_10

end
