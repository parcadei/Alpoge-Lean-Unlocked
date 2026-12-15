module
public import P.ExtendedAuxiliaryPolynomialBounds_M14356
public import P.IntervalIndexUnique_M43692

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_6.NormalizedLocalMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : BlowupSequenceOpenCover L}

theorem galois_index_step_idempotent_1 (x : (L ≃ₐ[ℚ] L) × ℕ) : E.galois_index_step (E.galois_index_step x) = E.galois_index_step x := by
  have hm : 0 < E.m₁ := E.one_le_initial_index
  have hq : (E.preserves_product_and_polynomial - 1 - (E.galois_index_step x).2) / E.m₁ = 0 := by
    show (E.preserves_product_and_polynomial - 1 - (x.2 + (E.preserves_product_and_polynomial - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.preserves_product_and_polynomial - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.galois_index_step (E.galois_index_step x) = (E.DifferentialGeneratingSystem⁻¹ ^ ((E.preserves_product_and_polynomial - 1 - (E.galois_index_step x).2) / E.m₁) * (E.galois_index_step x).1,
    (E.galois_index_step x).2 + (E.preserves_product_and_polynomial - 1 - (E.galois_index_step x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem weighted_prime_data_le_one (F : E.ArithmeticMeasureIndices) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.weighted_prime_data F.σ F.r F.V τ j k ≤ 1 := by
  unfold BlowupSequenceOpenCover.weighted_prime_data
  split_ifs
  · have h1 : F.σ k / (E.A : ℝ) ≤ 1 := div_le_one_of_le₀ (F.sigma_le_beta_mul_z k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

theorem arithmetic_weight_le_majorant (F : E.ArithmeticMeasureIndices) : ∀ τ k μ, F.y τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [ArithmeticMeasureIndices.y, ArithmeticMeasureIndices.s, BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem, Pi.add_apply]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    omega
  · exact zero_le
  · exact le_rfl

theorem intertwiner_weight_le (F : E.ArithmeticMeasureIndices) : ∀ τ k μ, F.exists_rational_intertwiner_of_weight_vanishing τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [ArithmeticMeasureIndices.exists_rational_intertwiner_of_weight_vanishing, ArithmeticMeasureIndices.s, BlowupSequenceOpenCover.frame_vanishing_and_independence, BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hc : (τ, j) = F.V ∧ k < F.r
  · have h_le_3296 := hc.2
    have hV : galois_polynomial_bounds F.V.1 F.V.2 F.r τ j = F.r := by
      unfold galois_polynomial_bounds
      rw [if_pos ⟨congrArg Prod.fst hc.1, congrArg Prod.snd hc.1⟩]
    have h1 := weighted_prime_data_le_one F τ j k
    split_ifs with hk
    · calc E.weighted_prime_data F.σ F.r F.V τ j k * (E.real_slice j).indicator 1 μ
          ≤ 1 * (E.real_slice j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 (zero_le)
        _ = _ := one_mul _
    · exfalso
      apply hk
      simp only [Pi.add_apply, hV]
      omega
  · have h0 : E.weighted_prime_data F.σ F.r F.V τ j k = 0 := by
      unfold BlowupSequenceOpenCover.weighted_prime_data
      rw [if_neg hc]
    rw [h0, zero_mul]
    exact zero_le

theorem arithmetic_index_eq_add (F : E.ArithmeticMeasureIndices) : F.residue_factors_through_zmod = F.exists_rational_intertwiner_of_weight_vanishing + F.c := by
  funext τ k μ
  simp only [ArithmeticMeasureIndices.residue_factors_through_zmod, ArithmeticMeasureIndices.exists_rational_intertwiner_of_weight_vanishing, ArithmeticMeasureIndices.c, BlowupSequenceOpenCover.frame_vanishing_and_independence, Pi.add_apply,
    ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  by_cases h : (τ, j) = F.V
  · have hj' := Finset.mem_range.mp hj
    have hV : E.galois_index_step (τ, j) = (τ, j) := by
      rw [h]
      exact galois_index_step_idempotent_1 (F.τ, F.i)
    rw [if_pos h, add_zero, NumberFieldDistributions.NumberFieldMeasures_1.interval_weight_eq]
    simp only [BlowupSequenceOpenCover.weighted_prime_data]
    by_cases hk : k < F.r
    · rw [if_pos ⟨hj', hV, hk⟩, if_pos ⟨h, hk⟩]
    · rw [if_neg (fun hc => hk hc.2.2), if_neg (fun hc => hk hc.2)]
  · have h0 : E.weighted_prime_data F.σ F.r F.V τ j k = 0 := by
      simp only [BlowupSequenceOpenCover.weighted_prime_data]
      rw [if_neg (fun hc => h hc.1)]
    rw [if_neg h, h0, zero_add]

theorem order (F : E.ArithmeticMeasureIndices) :
    (∀ τ j μ, F.y τ j μ ≤ F.s τ j μ) ∧ (∀ τ j μ, F.exists_rational_intertwiner_of_weight_vanishing τ j μ ≤ F.s τ j μ) ∧ F.residue_factors_through_zmod = F.exists_rational_intertwiner_of_weight_vanishing + F.c :=
  ⟨arithmetic_weight_le_majorant F, intertwiner_weight_le F, arithmetic_index_eq_add F⟩

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_6.NormalizedLocalMeasure

end
