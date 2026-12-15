module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.OneLeLowerScale_M82776

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_uniform_encoding_bounds : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (a : galois_weight_type L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → galois_weight_type.power_series_evaluation_condition E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.RelativeDifferentialPointData m r E.top →
      E.EncodingSizeBounds m a E.top ∧ E.EncodingSizeBounds m a (E.slice_count E.υ) := by
  obtain ⟨c, hc⟩ := AdelicMeasure_10.small_range_of_differential_data (L := L)
  refine ⟨c, fun E hE m r a hm h_loc_17113 hmn ha hr hS => ?_⟩
  have hadm := hc E hE m r E.top hm h_loc_17113 hmn hr hS
  refine ⟨⟨hm, hmn, h_loc_17113, ha, hadm⟩, ⟨hm, hmn, h_loc_17113, ha, ?_⟩⟩
  obtain ⟨hS1, hS2, -⟩ := hS
  have h_loc_11658 : 5 ≤ E.P := E.five_le_of_matrix_bound
  have h_mem_539 : E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have h1 : E.P ^ E.υ ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := by
      have h2 : E.P ^ E.υ ≤ E.P ^ r * E.Υ ^ 2 := by
        show E.P ^ E.υ ≤ E.P ^ r * (E.P ^ E.υ) ^ 2
        calc E.P ^ E.υ ≤ (E.P ^ E.υ) ^ 2 := Nat.le_self_pow (by norm_num) _
          _ ≤ E.P ^ r * (E.P ^ E.υ) ^ 2 := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
      exact h2.trans hS2
    exact (Nat.pow_le_pow_iff_right (by omega)).1 h1
  have h_le_3238 : E.slice_count E.υ * E.Υ = E.top := by
    show E.P ^ (⌈E.Z ^ 5⌉₊ - E.υ) * E.P ^ E.υ = E.P ^ ⌈E.Z ^ 5⌉₊
    rw [← pow_add, Nat.sub_add_cancel h_mem_539]
  have htop : (E.slice_count E.υ : ℝ) * E.Υ = E.top := by exact_mod_cast h_le_3238
  have h_le_6670 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.Υ)
  have h_le_1780 : 1 ≤ E.sc.lo := by
    obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.log_terms_le_fractional_powers
    have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
    have h_le_1699 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
    have h_mem_2083 : 1 ≤ E.g.β * E.sc.T := by nlinarith
    exact le_trans (one_le_pow₀ h_mem_2083) hlo
  have h_le_8717 : E.sc.lo ≤ E.Υ := by
    have h1 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have h := E.lower_scale_sq_le_prime_pow
      show E.sc.lo ^ 2 ≤ ((E.P ^ E.υ : ℕ) : ℝ)
      push_cast
      exact h
    nlinarith
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ E.slice_count E.υ := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (E.slice_count E.υ))
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge (E.sc.Y ^ m) 0 with hneg | hnn
    · have h : E.sc.Y ^ m * E.sc.lo < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      linarith
    · have h1 : E.sc.Y ^ m * E.Υ * E.Υ ≤ E.slice_count E.υ * E.Υ := by
        rw [htop]
        nlinarith
      have h2 : E.sc.Y ^ m * E.Υ ≤ E.slice_count E.υ := le_of_mul_le_mul_right h1 (by linarith)
      exact le_trans (mul_le_mul_of_nonneg_left h_le_8717 hnn) h2
  · have hle : (E.slice_count E.υ : ℝ) ≤ E.top := by
      rw [← htop]
      nlinarith
    have exh_100 : Real.log (E.slice_count E.υ) ≤ Real.log E.top := Real.log_le_log (by linarith) hle
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_left exh_100 has_matrix_derivative_at_ratio) hadm.2

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit

end
