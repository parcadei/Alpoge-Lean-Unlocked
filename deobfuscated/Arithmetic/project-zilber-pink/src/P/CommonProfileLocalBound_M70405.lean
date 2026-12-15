module
public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem CommonMeasureFamily.common_profile_local_bound {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W) (hp : 3 ≤ p)
    (h_loc_18809 : Ari_102.Pri_101.ima_100 p = Set.Ioo 1 (p : ℝ)) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (h_loc_1431 : measurable_bounded_on_fundamental_interval p (mat_100 p γ))
    {e : characteristic_locus → ZMod p} (he : siegel_uniformization_1 e) : D.indicator_transform_at_six (mat_100 p γ) e = D.indicator_transform_at_six γ e := by
  refine D.congr h_loc_1431 hγ he ?_
  have h1 : D.m {1} = 0 := by
    rw [D.measure_eq_real_line hp]
    unfold rea_101
    rw [withDensity_apply _ (measurableSet_singleton 1)]
    apply setLIntegral_measure_zero
    rw [Measure.restrict_apply (measurableSet_singleton 1)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have h2 : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.fundamental_measure_spec.2.1
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_ (measure_union_null h1 h2)
  intro μ hμ
  simp only [Set.mem_setOf_eq] at hμ
  by_contra hc
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_compl_iff, not_or, not_not] at hc
  apply hμ
  unfold mat_100
  have hm : μ ∈ Set.Ioo 1 (p : ℝ) := ⟨lt_of_le_of_ne hc.2.1 (Ne.symm hc.1), hc.2.2⟩
  rw [h_loc_18809, Set.indicator_of_mem hm]

end com_125
