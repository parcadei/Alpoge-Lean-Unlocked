module

public import P.RationalUltrascale_M24752
public import P.NumberFieldCoordinateConditions_M81766
public import P.FrameMatrixMulApplyMono_M48652

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.ResidueMeasure_8

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem wrap_probability_le_div_modulus {Q Q₂ : ℕ} [NeZero Q₂] {B₂ : characteristic_locus → ZMod Q₂} (hB : siegel_uniformization_1 B₂) {V : characteristic_locus → ℕ}
    (hV : ∀ o, V o < Q) :
    thi_100 (fun o => (((B₂ o + (V o : ZMod Q₂)).val : ℕ) : ℤ) ≠ ((B₂ o).val : ℤ) + (V o : ℤ)) ≤ (Q : ℝ) / Q₂ := by
  classical
  have himp : ∀ o, ((((B₂ o + (V o : ZMod Q₂)).val : ℕ) : ℤ) ≠ ((B₂ o).val : ℤ) + (V o : ℤ)) →
      Q₂ ≤ (B₂ o).val + Q := by
    intro o h
    by_contra hlt
    push_neg at hlt
    have h_lt_1177 : V o < Q₂ := by have := hV o; omega
    have wed_100 : ((V o : ℕ) : ZMod Q₂).val = V o := ZMod.val_natCast_of_lt h_lt_1177
    have hsum : (B₂ o).val + ((V o : ℕ) : ZMod Q₂).val < Q₂ := by rw [wed_100]; have := hV o; omega
    apply h
    rw [ZMod.val_add_of_lt hsum, wed_100]
    push_cast
    ring
  refine le_trans (com_125.frame_matrix_mul_apply_mono himp) ?_
  have hc := com_125.ModularIntegration.probability_le_card_div hB (fun b : ZMod Q₂ => Q₂ ≤ b.val + Q) Q (by
    intro _
    calc (Finset.univ.filter fun b : ZMod Q₂ => Q₂ ≤ b.val + Q).card
        ≤ (Finset.Ico (Q₂ - Q) Q₂).card := by
          refine Finset.card_le_card_of_injOn ZMod.val (fun b hb => ?_) (fun b _ b' _ h => ZMod.val_injective Q₂ h)
          have hb' := (Finset.mem_filter.1 hb).2
          have hlt := ZMod.val_lt b
          simp only [Finset.coe_Ico, Set.mem_Ico]
          omega
      _ = Q₂ - (Q₂ - Q) := Nat.card_Ico _ _
      _ ≤ Q := by omega)
  rwa [ZMod.card] at hc

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.ResidueMeasure_8
