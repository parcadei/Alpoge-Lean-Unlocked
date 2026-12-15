module
public import P.ErrorBoundTransform_M77087
public import P.CommonProfileLocalBound_M70405

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem FlatUltrafilterModel.prime_local_mean_square_bound (w : FlatUltrafilterModel) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (h_loc_18809 : Ari_102.Pri_101.ima_100 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ≥0}
    (hγ : measurable_bounded_on_fundamental_interval (P : ℕ) γ) (h_loc_1431 : measurable_bounded_on_fundamental_interval (P : ℕ) (mat_100 (P : ℕ) γ)) {e : characteristic_locus → ZMod (P : ℕ)} (he : siegel_uniformization_1 e) :
    l.toNNReal • w.indicator_transform_at_six P (fun μ => mat_100 (P : ℕ) γ μ / l.toNNReal) e = w.weighted_residue_function P γ e := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hl' : l.toNNReal ≠ 0 := by simpa using hl
  have hcc : mat_100 (P : ℕ) (fun μ => mat_100 (P : ℕ) γ μ / l.toNNReal) = (l.toNNReal)⁻¹ • mat_100 (P : ℕ) γ := by
    funext μ
    unfold mat_100
    by_cases h : μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ)
    · simp only [Set.indicator_of_mem h, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_inv_mul]
    · simp only [Set.indicator_of_notMem h, Pi.smul_apply, smul_eq_mul, mul_zero]
  unfold FlatUltrafilterModel.indicator_transform_at_six FlatUltrafilterModel.weighted_residue_function
  rw [hcc, (w.digits P).smul h_loc_1431 he, (w.core P).map_nnreal_smul, smul_smul, mul_inv_cancel₀ hl', one_smul,
    CommonMeasureFamily.common_profile_local_bound (w.digits P) (by omega) h_loc_18809 hγ h_loc_1431 he]

end com_125
