module

public import P.ScaledCoordinateMeasure_M95856
public import P.GaloisFieldMeasureCondition_M09036
public import P.FinsetSumMemCone_M52545

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDensity
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_specialization_matrix_condition (E : BlowupSequenceOpenCover L) {r q : ℕ} (hr : 1 ≤ r) (t : ℝ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) :
    E.scaled_coordinate_measure (fun j => if j < r then max t 0 else 0) r X = t.toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk : k ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
  have h0 : ∀ i ∈ Finset.range (k + 1), i ≠ k →
      ((fun j : ℕ => if j < k + 1 then max t 0 else 0) i -
          (fun j : ℕ => if j < k + 1 then max t 0 else 0) (i + 1)).toNNReal •
        witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (i + 1) X) = 0 := by
    intro i hi hik
    have h1 : i < k + 1 := Finset.mem_range.1 hi
    have h2 : i + 1 < k + 1 := by omega
    simp only [if_pos h1, if_pos h2, sub_self, Real.toNNReal_zero]
    exact MetricCone.zero_smul' _
  unfold ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.scaled_coordinate_measure
  rw [com_125.finset_sum_character_eq_single _ _ hk h0]
  simp only [if_pos (Nat.lt_succ_self k), if_neg (lt_irrefl (k + 1)), sub_zero]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal', Real.coe_toNNReal', max_eq_left (le_max_right t 0)]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDensity

end

