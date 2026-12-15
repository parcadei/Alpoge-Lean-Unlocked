module
public import P.IntegrableCoeOfBounded_M89815

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeIntegrals_2.GeneralPosition_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {J : Type}

theorem exists_local_profile_bound (h_loc_18809 : MeasurableSet (ima_100 p)) {x : ℕ → ℝ → ℝ≥0} (hx : nonnegative_function_family_bound n x) (j : ℕ) :
    Measurable (com_125.mat_100 p (x j)) ∧ ∃ B : ℝ≥0, ∀ μ, com_125.mat_100 p (x j) μ ≤ B := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hx
  refine ⟨(hm j).indicator h_loc_18809, B, fun μ => ?_⟩
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
    exact hB j μ
  · simp only [com_125.mat_100, Set.indicator_of_notMem hμ]
    exact zero_le

variable {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

end com_125.Cone.PrimeIntegrals_2.GeneralPosition_1
