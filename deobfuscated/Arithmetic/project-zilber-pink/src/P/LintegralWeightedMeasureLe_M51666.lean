module
public import P.ExistsLocalFamily_M35080

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeIntegrals_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem weighted_profile_zero_outside (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : ∀ i, μ ∉ U i) : weighted_set_profile U γ m μ = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [recursive_weight_bound, Set.indicator_of_notMem (hμ i)]

omit [Fact p.Prime] in
theorem weighted_set_profile_of_mem (pairwise_disjoint_1 : Pairwise (Function.onFun Disjoint U)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) {i : ι} {μ : ℝ}
    (hμ : μ ∈ U i) : weighted_set_profile U γ m μ = γ m i * μ.toNNReal := by
  unfold weighted_set_profile
  rw [Finset.sum_eq_single i]
  · simp [recursive_weight_bound, Set.indicator_of_mem hμ]
  · intro j _ hj
    have : μ ∉ U j := fun h => Set.disjoint_left.1 (pairwise_disjoint_1 hj) h hμ
    simp [recursive_weight_bound, Set.indicator_of_notMem this]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [Fact p.Prime] in
theorem indexed_profile_mass_mul_le_sub {m : ℕ} (hm : m < n) {i : ι} {μ : ℝ} (hμ : μ ∈ U i) (hpos : 0 < μ) :
    indexed_profile_mass n U A C m i * μ.toNNReal ≤ A m μ - C m μ := by
  unfold indexed_profile_mass
  rw [if_pos hm]
  have h := ciInf_le (OrderBot.bddBelow (Set.range fun μ : U i => (A m μ - C m μ) / (μ : ℝ).toNNReal))
    (⟨μ, hμ⟩ : U i)
  have eva_108 : μ.toNNReal ≠ 0 := by simpa using hpos
  calc (⨅ μ : U i, (A m μ - C m μ) / (μ : ℝ).toNNReal) * μ.toNNReal
      ≤ (A m μ - C m μ) / μ.toNNReal * μ.toNNReal := mul_le_mul_of_nonneg_right h zero_le
    _ = A m μ - C m μ := div_mul_cancel₀ _ eva_108

omit [Fact p.Prime] in
theorem filter_range_gt_eq_ico (n j : ℕ) : (Finset.range n).filter (j < ·) = Finset.Ico (j + 1) n := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

omit [Fact p.Prime] in
theorem weighted_profile_le_sub (pairwise_disjoint_1 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (m : ℕ) (μ : ℝ) :
    weighted_set_profile U (indexed_profile_mass n U A C) m μ ≤ A m μ - C m μ := by
  by_cases hμ : ∃ i, μ ∈ U i
  · obtain ⟨i, hi⟩ := hμ
    rw [weighted_set_profile_of_mem pairwise_disjoint_1 _ _ hi]
    by_cases hm : m < n
    · exact indexed_profile_mass_mul_le_sub hm hi (hpos i μ hi)
    · simp [indexed_profile_mass, hm]
  · push_neg at hμ
    rw [weighted_profile_zero_outside _ _ hμ]
    exact zero_le

omit [Fact p.Prime] in
theorem lintegral_weighted_measure_le (pairwise_disjoint_1 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = ima_100 p) (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (j : ℕ) (μ : ℝ) :
    ∑ m ∈ (Finset.range n).filter (j < ·), weighted_set_profile U (indexed_profile_mass n U A C) m μ ≤ C j μ := by
  by_cases h_loc_18809 : μ ∈ ima_100 p
  · rw [filter_range_gt_eq_ico]
    induction h : n - j using Nat.strong_induction_on generalizing j with
    | _ k ih =>
      by_cases hj : j + 1 < n
      · rw [Finset.sum_eq_sum_Ico_succ_bot hj]
        have h1 := ih (n - (j + 1)) (by omega) (j + 1) rfl
        have h2 := weighted_profile_le_sub (A := A) (C := C) (n := n) pairwise_disjoint_1 hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ h_loc_18809).1
        have h4 := (hAC j μ h_loc_18809).2
        calc weighted_set_profile U (indexed_profile_mass n U A C) (j + 1) μ + ∑ m ∈ Finset.Ico (j + 1 + 1) n, weighted_set_profile U (indexed_profile_mass n U A C) m μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 h1
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
        exact zero_le
  · have hμ : ∀ i, μ ∉ U i := fun i hi => h_loc_18809 (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
    rw [Finset.sum_eq_zero fun m _ => weighted_profile_zero_outside _ m hμ]
    exact zero_le

omit [Fact p.Prime] in
theorem piecewise_profile_of_indexed_mass (pairwise_disjoint_1 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = ima_100 p) (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (j : ℕ) (μ : ℝ) :
    piecewise_weighted_profile n U (indexed_profile_mass n U A C) (combine_profiles n U A C) j μ = C j μ :=
  tsub_add_cancel_of_le (lintegral_weighted_measure_le pairwise_disjoint_1 hpos hUc hAC j μ)

omit [Fact p.Prime] in
theorem measurable_weighted_set_profile (h_loc_6669 : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) :
    Measurable (weighted_set_profile U γ m) := by
  unfold weighted_set_profile
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (Measurable.indicator measurable_real_toNNReal (h_loc_6669 i))

omit [Fact p.Prime] in
theorem disjoint_partition_estimate (hC : nonnegative_function_family_bound n C) (h_loc_6669 : ∀ i, MeasurableSet (U i))
    (pairwise_disjoint_1 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = ima_100 p)
    (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) : nonnegative_function_family_bound n (combine_profiles n U A C) := by
  obtain ⟨mem_of_coeff_mem, ⟨B, hB⟩, h_mem_1968, h_loc_13822⟩ := hC
  refine ⟨fun j => (mem_of_coeff_mem j).sub (Finset.measurable_sum _ fun m _ => measurable_weighted_set_profile h_loc_6669 _ m),
    ⟨B, fun j μ => tsub_le_self.trans (hB j μ)⟩, fun j μ => ?_, fun j hj => ?_⟩
  · by_cases h_loc_18809 : μ ∈ ima_100 p
    · by_cases hj : j + 1 < n
      · unfold combine_profiles
        rw [filter_range_gt_eq_ico n j, Finset.sum_eq_sum_Ico_succ_bot hj, ← filter_range_gt_eq_ico n (j + 1)]
        have hS := lintegral_weighted_measure_le (n := n) pairwise_disjoint_1 hpos hUc hAC (j + 1) μ
        have h_le_2559 := lintegral_weighted_measure_le (n := n) pairwise_disjoint_1 hpos hUc hAC j μ
        rw [filter_range_gt_eq_ico n j, Finset.sum_eq_sum_Ico_succ_bot hj, ← filter_range_gt_eq_ico n (j + 1)] at h_le_2559
        have h2 := weighted_profile_le_sub (A := A) (C := C) (n := n) pairwise_disjoint_1 hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ h_loc_18809).1
        have h4 := (hAC j μ h_loc_18809).2
        rw [le_tsub_iff_right h_le_2559, ← add_assoc, add_comm (C (j + 1) μ - _) _, add_assoc,
          tsub_add_cancel_of_le hS]
        calc weighted_set_profile U (indexed_profile_mass n U A C) (j + 1) μ + C (j + 1) μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 le_rfl
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · unfold combine_profiles
        rw [h_loc_13822 (j + 1) (by omega)]
        simp
    · have hμ : ∀ i, μ ∉ U i := fun i hi => h_loc_18809 (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
      unfold combine_profiles
      simp only [weighted_profile_zero_outside _ _ hμ, Finset.sum_const_zero, tsub_zero]
      exact h_mem_1968 j μ
  · funext μ
    unfold combine_profiles
    rw [h_loc_13822 j hj]
    simp

end com_125.Cone.PrimeIntegrals_2
