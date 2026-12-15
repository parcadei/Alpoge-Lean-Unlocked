module
public import P.ExistsEventuallyZeroProfileMass_M12837
public import P.ExistsLocalProfileBound_M68806

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeIntegrals_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem local_family_profile_estimate (hW : pri_102) (hA : nonnegative_function_family_bound n A) (hC : nonnegative_function_family_bound n C)
    (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : local_family_condition p δ' f U) {b : ℕ → ℝ → ℝ≥0} (hb : nonnegative_function_family_bound n b) :
    sum_100 p n b C = sum_100 p n b (combine_profiles n U A C) +
      ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (indexed_profile_mass n U A C q.1 q.2 : ℝ) * sum_100 p n b (pri_103 q.1 (recursive_weight_bound (U q.2))) := by
  have h_loc_18809 : MeasurableSet (ima_100 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  obtain ⟨hpos, hUI, -⟩ := exists_eventually_zero_profile_mass (A := A) (C := C) (n := n) hU
  have hφ := disjoint_partition_estimate hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  unfold sum_100
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hH, h_loc_24104⟩ := GeneralPosition_1.exists_local_profile_bound h_loc_18809 hb j
  obtain ⟨hP, hPb⟩ := GeneralPosition_1.exists_local_profile_bound h_loc_18809 hφ j
  have e := GeneralPosition_1.bounded_measurable_weighted_sum (p := p) (Finset.range n ×ˢ Finset.univ)
    (fun q => indexed_profile_mass n U A C q.1 q.2) hH h_loc_24104 hP hPb
    (g := fun q => com_125.mat_100 p (pri_103 q.1 (recursive_weight_bound (U q.2)) j))
    (fun q _ => (GeneralPosition_1.exists_local_profile_bound h_loc_18809 (prime_projection_estimate (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl) j).1)
    (fun q _ => (GeneralPosition_1.exists_local_profile_bound h_loc_18809 (prime_projection_estimate (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl) j).2)
  trans pri_101 p (com_125.mat_100 p (b j)) (com_125.mat_100 p (combine_profiles n U A C j) +
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, indexed_profile_mass n U A C q.1 q.2 • com_125.mat_100 p (pri_103 q.1 (recursive_weight_bound (U q.2)) j))
  · congr 1
    funext μ
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, com_125.mat_100]
    by_cases hμ : μ ∈ ima_100 p
    · simp only [Set.indicator_of_mem hμ]
      rw [← piecewise_profile_of_indexed_mass hU.2.1 hpos hU.2.2.1 hAC j μ]
      unfold piecewise_weighted_profile weighted_set_profile
      rw [Finset.sum_product, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [pri_103]
      split_ifs <;> simp
    · simp [Set.indicator_of_notMem hμ]
  · rw [e]

end com_125.Cone.PrimeIntegrals_2
