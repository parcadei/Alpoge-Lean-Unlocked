module

public import P.ExistsPolynomialLiftWithSupport_M87576

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.ArithmeticMeasures_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem one_le_scale_lo (E : BlowupSequenceOpenCover L) : 1 ≤ E.sc.lo := by
  obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.log_terms_le_fractional_powers
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_le_1699 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
  have h_mem_2083 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  exact le_trans (one_le_pow₀ h_mem_2083) hlo

theorem exists_small_range_sequence_constant : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, ExtendedRiemannHypothesis_1.SmallRangeSequence E.w E.sc F.m F.q₁ := by
  refine ⟨0, fun E _ F => ?_⟩
  have h_le_1780 := one_le_scale_lo E
  have h_le_3419 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have h := E.lower_scale_sq_le_prime_pow
    unfold BlowupSequenceOpenCover.Υ
    push_cast
    exact h
  have h_le_6670 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_le_2317 : 1 ≤ F.q₁ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_loc_4636 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have h_lt_619 : F.q < (F.q₁ + 1) * E.Υ := by
    rw [F.q₁_eq]
    have h1 := Nat.div_add_mod F.q E.Υ
    have h2 := Nat.mod_lt F.q (show 0 < E.Υ by omega)
    nlinarith
  have hadm := F.adm
  unfold ExtendedRiemannHypothesis_1.SmallRangeSequence at hadm ⊢
  obtain ⟨-, h_loc_4516⟩ := hadm
  obtain ⟨h_le_8100, -, -⟩ := F.side
  refine ⟨?_, ?_⟩
  · have hlt : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by exact_mod_cast h_lt_619
    have val_151 : (1 : ℝ) ≤ F.q₁ := by exact_mod_cast h_le_2317
    have h_loc_16326 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_6670
    have h_le_8717 : E.sc.lo ≤ E.Υ := by nlinarith
    rcases le_or_gt (E.sc.Y ^ F.m) 0 with ha | ha
    · have h := mul_le_mul_of_nonneg_right ha (le_trans zero_le_one h_le_1780)
      linarith
    · rcases Nat.lt_or_ge E.Υ 2 with h_le_468 | h_le_468
      · have h_loc_18739 : E.Υ = 1 := by omega
        have h_loc_24194 : F.q₁ = F.q :=  by rw [F.q₁_eq, h_loc_18739, Nat.div_one]
        rw [h_loc_18739] at h_le_8100 h_le_8717
        rw [h_loc_24194]
        push_cast at h_le_8100 h_le_8717
        have h := mul_le_mul_of_nonneg_left h_le_8717 ha.le
        linarith
      · have h_loc_19922 : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_468
        set a := E.sc.Y ^ F.m with h_arg_1638
        set u : ℝ := (E.Υ : ℝ) with hu
        set k : ℝ := (F.q₁ : ℝ) with hk
        have h1 : a * u ^ 3 < k + 1 := by
          by_contra hc
          push_neg at hc
          have := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ u by linarith)
          nlinarith
        have h2 : 4 * u ≤ u ^ 3 := by
          have hu2 : 4 ≤ u ^ 2 := by nlinarith
          have h := mul_le_mul_of_nonneg_left hu2 (by linarith : (0 : ℝ) ≤ u)
          calc 4 * u = u * 4 := by ring
            _ ≤ u * u ^ 2 := h
            _ = u ^ 3 := by ring
        have h3 : a * E.sc.lo ≤ a * u :=    mul_le_mul_of_nonneg_left h_le_8717 ha.le
        have h4 : a * (4 * u) ≤ a * u ^     3 := mul_le_mul_of_nonneg_left h2 ha.le
        nlinarith
  · have h_ne_zero_1000 : (0 : ℝ) < F.q₁ := by exact_mod_cast h_le_2317
    have exh_100 : Real.log F.q₁ ≤ Real.log F.q := Real.log_le_log h_ne_zero_1000 (by exact_mod_cast h_loc_4636)
    exact le_trans (mul_le_mul_of_nonneg_left exh_100 (Nat.cast_nonneg _)) h_loc_4516

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.ArithmeticMeasures_1

end
