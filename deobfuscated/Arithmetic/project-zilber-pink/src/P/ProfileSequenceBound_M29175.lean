module
public import P.ErrorBoundTransform_M77087
public import P.ConeOfNonnegativeFamily_M90789
public import P.SumCharacterMap_M52599
public import P.FinsetSumCharacterCongr_M50030

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem profile_sequence_bound {γ : ℝ → ℝ≥0} (h_le_3720 : Measurable γ) (h_le_3021 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    nonnegative_function_family_bound 1 (profile_sequence γ) := by
  obtain ⟨B, hB⟩ := h_le_3021
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases h : m = 0
    · simp [profile_sequence, h, h_le_3720]
    · simp only [profile_sequence, h, if_false]
      exact measurable_const
  · by_cases h : m = 0
    · simp [profile_sequence, h, hB μ]
    · simp [profile_sequence, h]
  · by_cases h : m = 0
    · simp [profile_sequence, h]
    · simp [profile_sequence, h]
  · have : m ≠ 0 := by omega
    simp [profile_sequence, this]

theorem FlatUltrafilterModel.cone_eq_indicator_transform (w : FlatUltrafilterModel) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {γ : ℝ → ℝ≥0}
    (h_le_3720 : Measurable γ) (h_le_3021 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {E : characteristic_locus → ZMod ((P : ℕ) ^ 1)} (hE : siegel_uniformization_1 E) :
    w.con_100 P 1 (profile_sequence γ) E = w.indicator_transform_at_six P γ (admissible_ray_of_local_bounds (P : ℕ) 0 ∘ E) := by
  unfold FlatUltrafilterModel.con_100 FlatUltrafilterModel.indicator_transform_at_six
  rw [dif_pos hP, Cone.local_ray_mean_square (w.sys P hP) (profile_sequence_bound h_le_3720 h_le_3021) (by simp [profile_sequence]) le_rfl hE]
  simp [profile_sequence]

theorem FlatUltrafilterModel.cone_unit_eq (w : FlatUltrafilterModel) (P : Nat.Primes) (n : ℕ) (a : Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit → characteristic_locus → ZMod ((P : ℕ) ^ n)) : w.homogeneous_mem_span_of_degree_gt P n a E = w.con_100 P n (a ()) (E ()) := by
  unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt
  rw [Finset.univ_unique]
  exact finset_sum_character_singleton _ _

theorem FlatUltrafilterModel.two_component_family_eq_cone_add (w : FlatUltrafilterModel) (P : Nat.Primes) (n : ℕ) (a : Unit ⊕ Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit ⊕ Unit → characteristic_locus → ZMod ((P : ℕ) ^ n)) :
    w.homogeneous_mem_span_of_degree_gt P n a E = w.con_100 P n (a (.inl ())) (E (.inl ())) ⊞₂ w.con_100 P n (a (.inr ())) (E (.inr ())) := by
  unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt
  have hu : (Finset.univ : Finset (Unit ⊕ Unit)) = {Sum.inl (), Sum.inr ()} := by decide
  rw [hu]
  exact PrimeIndexedMeasures.sum_pair_eq_binary_sum (by simp) _

end com_125
