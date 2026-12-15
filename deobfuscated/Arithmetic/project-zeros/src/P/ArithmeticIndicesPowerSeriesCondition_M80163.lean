module

public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.IntervalIndexUnique_M43692
public import P.WeightBoundOfPointwiseLe_M11702

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.ArithmeticMeasures_1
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

theorem arithmetic_index_lt_bound (F : E.ArithmeticMeasureIndices) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.one_le_initial_index
  have hq : 0 < (E.preserves_product_and_polynomial - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.relfinrank_and_pow_lt_char; omega) hm
  show F.i < F.i + (E.preserves_product_and_polynomial - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.preserves_product_and_polynomial - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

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

theorem weight_sequence_evaluation_condition (F : E.ArithmeticMeasureIndices) : galois_weight_type.power_series_evaluation_condition E.g F.m F.exists_rational_intertwiner_of_weight_vanishing := by
  unfold ArithmeticMeasureIndices.exists_rational_intertwiner_of_weight_vanishing
  refine NumberFieldDistributions.NumberFieldMeasures_1.frame_power_series_condition_1 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · simp only [BlowupSequenceOpenCover.weighted_prime_data]
    split_ifs
    · exact (Real.toNNReal_le_toNNReal (div_le_one_of_le₀ (F.sigma_le_beta_mul_z k) E.A.coe_nonneg)).trans_eq
        Real.toNNReal_one
    · exact zero_le_one
  · simp only [BlowupSequenceOpenCover.weighted_prime_data]
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, by have := hc.2; omega⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.scale_witness (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · simp only [BlowupSequenceOpenCover.weighted_prime_data]
    rw [if_neg]
    rintro ⟨_, h⟩
    have := F.r_le
    omega

theorem galois_power_series_condition (F : E.ArithmeticMeasureIndices) : galois_weight_type.power_series_evaluation_condition E.g F.m F.c := by
  unfold ArithmeticMeasureIndices.c
  refine NumberFieldDistributions.NumberFieldMeasures_1.frame_power_series_condition_1 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact NumberFieldDistributions.NumberFieldMeasures_1.galois_weight_le_one E F.r (fun _ _ k => F.sigma_le_beta_mul_z k) τ j k
  · split_ifs
    · exact le_rfl
    · exact NumberFieldDistributions.NumberFieldMeasures_1.prime_data_succ_le E F.r (fun _ _ => F.scale_witness) τ j k
  · split_ifs
    · rfl
    · exact NumberFieldDistributions.NumberFieldMeasures_1.prime_data_eq_zero_of_le E _ (F.r_le.trans hk) τ j

theorem arithmetic_indices_power_series_condition (F : E.ArithmeticMeasureIndices) : galois_weight_type.power_series_evaluation_condition E.g F.m F.y := by
  refine NumberFieldMeasure_10.weight_bound_of_pointwise_le E (fun τ j => ?_)
  simp only [galois_polynomial_bounds]
  split_ifs
  · exact F.valuation_eval_le_one.trans F.r_le
  · exact Nat.zero_le _

theorem arithmetic_indices_evaluation (F : E.ArithmeticMeasureIndices) : galois_weight_type.power_series_evaluation_condition E.g F.m F.s := by
  refine NumberFieldMeasure_10.weight_bound_of_pointwise_le E (fun τ j => ?_)
  have hV := arithmetic_index_lt_bound F
  have hf := F.valuation_eval_le_one
  have hr := F.r_le
  simp only [Pi.add_apply, galois_polynomial_bounds]
  split_ifs with h1 h2 <;> omega

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.ArithmeticMeasures_1

end
