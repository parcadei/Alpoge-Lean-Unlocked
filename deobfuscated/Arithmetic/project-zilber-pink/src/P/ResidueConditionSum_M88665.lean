module
public import P.GaloisProfileBaseChangeBound_M70160
public import P.UniformSingleCoordinate_M19535
public import P.ProfileSequenceBound_M29175
public import P.ObservableRelationPrimePowerZeroOne_M54326

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem constant_family_bound {w : FlatUltrafilterModel L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : characteristic_locus → 𝓞 L} (h : w.prime_power_lift_condition_1 P n τ E V) :
    w.prime_power_residue_condition_1 P n τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨com_125.uniform_single_coordinate h.1, fun _ => h.2⟩

theorem residue_condition_sum {w : FlatUltrafilterModel L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E E' : characteristic_locus → ZMod ((P : ℕ) ^ n)} {V V' : characteristic_locus → 𝓞 L} (h : w.prime_power_lift_condition_1 P n τ E V) (h' : w.prime_power_lift_condition_1 P n τ E' V')
    (hp : siegel_uniformization_1 (exi_114 E E')) :
    w.prime_power_residue_condition_1 P n τ (Sum.elim (fun _ : Unit => E) (fun _ : Unit => E')) (Sum.elim (fun _ => V) (fun _ => V')) := by
  refine ⟨com_125.uniform_sum_pair hp, fun α => ?_⟩
  cases α with
  | inl _ => exact h.2
  | inr _ => exact h'.2

theorem FlatUltrafilterModel.indicator_transform_le_sqrt_log (w : FlatUltrafilterModel L) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (h_le_3720 : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : characteristic_locus → ZMod (P : ℕ)} (he : siegel_uniformization_1 e) :
    isi_100 (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P γ e) ≤ Real.sqrt (Real.log P) :=
  com_125.FlatUltrafilterModel.indicator_transform_le_sqrt_log w.exists_derivation_over_algebraic_extension P h_le_3720 hγ he

end com_125.Field.Quantitative_1
