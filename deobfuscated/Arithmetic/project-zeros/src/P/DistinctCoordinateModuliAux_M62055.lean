module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.LocalExponentSumSubCorrection_M52190
public import P.ValuationMatrixNormLeSqrt_M12812

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.DyadicResidues

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

def split (n k : ℕ) (x : ZMod (2 ^ k)) : ZMod (2 ^ n) × ZMod (2 ^ (k - n)) :=
  ((x.val : ZMod (2 ^ n)), ((x.val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n))))

theorem split_bijective {n k : ℕ} (hn : n ≤ k) : Function.Bijective (split n k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, ?_⟩
  · simp only [split, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : x.val % 2 ^ n = y.val % 2 ^ n := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
    have e2 : x.val / 2 ^ n = y.val / 2 ^ n := by
      have h3 := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt (com_125.val_div_pow_lt_pow_sub hn x), ZMod.val_natCast_of_lt (com_125.val_div_pow_lt_pow_sub hn y)]
        at h3
    apply ZMod.val_injective
    rw [← Nat.div_add_mod x.val (2 ^ n), ← Nat.div_add_mod y.val (2 ^ n), e1, e2]
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add, Nat.add_sub_cancel' hn]

theorem distinct_coordinate_moduli_aux {n k : ℕ} (hn : n ≤ k) {B : characteristic_locus → ZMod (2 ^ k)} (hB : siegel_uniformization_1 B) :
    siegel_uniformization_1 (exi_114 (fun o => ((B o).val : ZMod (2 ^ n))) fun o => (((B o).val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n)))) :=
  PrimeIndexedMeasures.uniform_comp_bijective hB (split_bijective hn)

theorem residual_additivity_exception {K : Type} [Field K] (W : NormalizedMeasureAction K) {n k : ℕ} (hn : n ≤ k) (B : characteristic_locus → ZMod (2 ^ k)) :
    witt_lift_matrix_condition W (exi_114 (fun o => ((B o).val : ZMod (2 ^ n))) fun o => (((B o).val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n)))) =
      witt_lift_matrix_condition W B := by
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => (split_bijective hn).1 h)
  show split n k (B ω) = split n k (B ω')
  rw [h]

end ExtendedRiemannHypothesis_1.Filter.DyadicResidues
