module
public import P.FlatUltrafilterModel_M04735
public import P.ConeOfNonnegativeFamily_M90789
public import P.MapFinsetSum_M10057

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field.Quantitative_1.ResidueDistribution_8
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem cone_mem_polar (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) : mem_polar_cone_1 (w.con_100 P n a E) := by
  unfold FlatUltrafilterModel.con_100
  split_ifs with h
  · have hN : mem_polar_cone_1 (sum_filtration_increments (w.sys P h) n a E) := (com_125.Cone.equivariant_sum_filtration_increments (w.sys P h) ha).preserved_under_nonneg_shift E hE
    rw [mem_polar_cone_iff_pairing_eq_zero] at hN ⊢
    rw [← com_125.kernel_projector_map, hN, Core.relation_at_zero]
  · intro q _
    simp

end com_125.Field.Quantitative_1.ResidueDistribution_8
