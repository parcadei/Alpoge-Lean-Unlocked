module
public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.WeightBoundOfPointwiseLe_M11702
public import P.IntervalIndexUnique_M43692

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section h_arg_3795

private theorem one_le_ultrascale_y (sc : RationalUltrascale) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.seven_le_mem P hP
  linarith [(sc.exists_computable_growth_exponent P hP).2]

private theorem galois_step_snd_ne {E : BlowupSequenceOpenCover L} {τ : L ≃ₐ[ℚ] L} {i : ℕ} (hi : i + E.m₁ < E.preserves_product_and_polynomial) :
    (E.galois_index_step (τ, i)).2 ≠ i := by
  have h1 := E.one_le_initial_index
  have hk : 1 ≤ (E.preserves_product_and_polynomial - 1 - i) / E.m₁ := by
    rw [Nat.one_le_div_iff (by omega)]
    omega
  have h2 : 1 * E.m₁ ≤ (E.preserves_product_and_polynomial - 1 - i) / E.m₁ * E.m₁ := Nat.mul_le_mul_right _ hk
  simp only [BlowupSequenceOpenCover.galois_index_step]
  omega

private theorem galois_polynomial_add_le {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) (τ' : L ≃ₐ[ℚ] L) (j : ℕ) :
    (galois_polynomial_bounds F.τ F.i F.f + galois_polynomial_bounds F.V.1 F.V.2 F.r) τ' j ≤ F.m := by
  have eva_108 : F.V.2 ≠ F.i := galois_step_snd_ne (E := E) (τ := F.τ) F.relfinrank_and_pow_lt_char
  have hf := F.valuation_eval_le_one
  have hr := F.r_le
  simp only [Pi.add_apply, galois_polynomial_bounds]
  by_cases h1 : τ' = F.τ ∧ j = F.i
  · have h2 : ¬ (τ' = F.V.1 ∧ j = F.V.2) := fun h2 => eva_108 (h2.2.symm.trans h1.2)
    rw [if_pos h1, if_neg h2]
    omega
  · rw [if_neg h1]
    split_ifs <;> omega

private theorem arithmetic_indices_power_series_condition {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) : galois_weight_type.power_series_evaluation_condition E.g F.m F.y := by
  have hf := F.valuation_eval_le_one
  have hr := F.r_le
  refine NumberFieldMeasure_10.weight_bound_of_pointwise_le E fun τ' j => ?_
  simp only [galois_polynomial_bounds]
  split_ifs <;> omega

private theorem arithmetic_indices_evaluation {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) : galois_weight_type.power_series_evaluation_condition E.g F.m F.s :=
  NumberFieldMeasure_10.weight_bound_of_pointwise_le E fun τ' j => galois_polynomial_add_le F τ' j

private theorem weighted_prime_data_le_one {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.weighted_prime_data F.σ F.r F.V τ j k ≤ 1 := by
  unfold BlowupSequenceOpenCover.weighted_prime_data
  split_ifs
  · have h1 : F.σ k / (E.A : ℝ) ≤ 1 := div_le_one_of_le₀ (F.sigma_le_beta_mul_z k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

private theorem weight_sequence_evaluation_condition {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) : galois_weight_type.power_series_evaluation_condition E.g F.m F.exists_rational_intertwiner_of_weight_vanishing := by
  unfold ArithmeticMeasureIndices.exists_rational_intertwiner_of_weight_vanishing
  apply NumberFieldDistributions.NumberFieldMeasures_1.frame_power_series_condition_1 E
  · exact weighted_prime_data_le_one F
  · intro τ j k
    unfold BlowupSequenceOpenCover.weighted_prime_data
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, Nat.lt_of_succ_lt hc.2⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.scale_witness (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · intro τ j k hk
    have hr := F.r_le
    unfold BlowupSequenceOpenCover.weighted_prime_data
    rw [if_neg]
    rintro ⟨-, h⟩
    omega

private theorem galois_power_series_condition {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) : galois_weight_type.power_series_evaluation_condition E.g F.m F.c := by
  unfold ArithmeticMeasureIndices.c
  apply NumberFieldDistributions.NumberFieldMeasures_1.frame_power_series_condition_1 E
  · intro τ j k
    split_ifs
    · exact zero_le_one
    · exact NumberFieldDistributions.NumberFieldMeasures_1.galois_weight_le_one E F.r (fun _ _ k => F.sigma_le_beta_mul_z k) τ j k
  · intro τ j k
    split_ifs
    · exact le_rfl
    · exact NumberFieldDistributions.NumberFieldMeasures_1.prime_data_succ_le E F.r (fun _ _ => F.scale_witness) τ j k
  · intro τ j k hk
    split_ifs
    · rfl
    · exact NumberFieldDistributions.NumberFieldMeasures_1.prime_data_eq_zero_of_le E _ (le_trans F.r_le hk) τ j

private theorem exists_small_range_sequence_constant {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) : SmallRangeSequence E.w E.sc F.m F.q₁ := by
  obtain ⟨h1, h2⟩ := F.adm
  obtain ⟨hs, -, -⟩ := F.side
  have hY : (1 : ℝ) ≤ E.sc.Y ^ F.m := one_le_pow₀ (one_le_ultrascale_y E.sc)
  have h_lt_915 : 0 < F.q₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_le_1413 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have h_loc_7122 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hlo : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.lower_scale_sq_le_prime_pow
    unfold BlowupSequenceOpenCover.Υ
    push_cast
    exact this
  refine ⟨?_, ?_⟩
  · rcases Nat.lt_or_ge E.Υ 2 with h_le_468 | h_le_468
    · have h_le_6670 : E.Υ = 1 := by omega
      have hq : F.q₁ = F.q := by    rw [F.q₁_eq, h_le_6670, Nat.div_one]
      rw [hq]
      exact h1
    · have hu : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_468
      have hlt : F.q < (F.q₁ + 1) * E.Υ := by
        rw [F.q₁_eq]
        exact Nat.lt_div_mul_add h_loc_7122 |>.trans_eq (by ring)
      have hlt' : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by exact_mod_cast hlt
      have h_le_4469 : E.sc.lo ≤ (E.Υ : ℝ) := by
        rcases le_or_gt E.sc.lo 1 with h | h
        · linarith
        · nlinarith
      have e1 : E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3 < (F.q₁ : ℝ) + 1 := by
        have h4 : (E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3) * (E.Υ : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by
          calc (E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3) * (E.Υ : ℝ) = E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 4 := by ring
            _ ≤ (F.q : ℝ) := hs
            _ < _ := hlt'
        exact lt_of_mul_lt_mul_right h4 (by positivity)
      have e2 : (E.Υ : ℝ) + 1 ≤ (E.Υ : ℝ) ^ 3 := by
        have hu0 : (0 : ℝ) ≤ E.Υ := by positivity
        have hsq : (4 : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
        have h3 : (E.Υ : ℝ) * 4 ≤ (E.Υ : ℝ) * (E.Υ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq hu0
        nlinarith
      have spe_100 : E.sc.Y ^ F.m * E.sc.lo ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) :=
        mul_le_mul_of_nonneg_left h_le_4469 (by positivity)
      have finite_prime_condition_of_max_valuation_diff : E.sc.Y ^ F.m * ((E.Υ : ℝ) + 1) ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
      nlinarith
  · have exh_100 : Real.log F.q₁ ≤ Real.log F.q :=
      Real.log_le_log (by exact_mod_cast h_lt_915) (by exact_mod_cast h_le_1413)
    calc (Fintype.card E.w.D : ℝ) * Real.log F.q₁ ≤ (Fintype.card E.w.D : ℝ) * Real.log F.q :=
          mul_le_mul_of_nonneg_left exh_100 (by positivity)
      _ ≤ E.sc.T := h2

end h_arg_3795

theorem encoding_size_bounds : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices,
    E.EncodingSizeBounds F.m F.y F.q ∧ E.EncodingSizeBounds F.m F.y F.q₁ ∧ E.EncodingSizeBounds F.m F.exists_rational_intertwiner_of_weight_vanishing F.q ∧ E.EncodingSizeBounds F.m F.s F.q₁ ∧ E.EncodingSizeBounds F.m F.c F.q := by
  refine ⟨0, fun E _ F => ?_⟩
  have base : 1 ≤ F.m ∧ F.m ≤ E.sc.n ∧ (F.m : ℝ) ≤ E.Z := ⟨F.one_le_m, F.m_le_n, F.m_le_z⟩
  exact ⟨⟨base.1, base.2.1, base.2.2, arithmetic_indices_power_series_condition F, F.adm⟩, ⟨base.1, base.2.1, base.2.2, arithmetic_indices_power_series_condition F, exists_small_range_sequence_constant F⟩,
    ⟨base.1, base.2.1, base.2.2, weight_sequence_evaluation_condition F, F.adm⟩, ⟨base.1, base.2.1, base.2.2, arithmetic_indices_evaluation F, exists_small_range_sequence_constant F⟩,
    ⟨base.1, base.2.1, base.2.2, galois_power_series_condition F, F.adm⟩⟩

theorem intertwiner_weight_le {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) : ∀ τ k μ, F.exists_rational_intertwiner_of_weight_vanishing τ k μ ≤ F.s τ k μ := by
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

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasure_1

end
