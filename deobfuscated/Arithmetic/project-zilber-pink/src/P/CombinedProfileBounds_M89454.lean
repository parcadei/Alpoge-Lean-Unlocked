module
public import P.MeasurableSetPrimeRegion_M53516

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeSampling
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {N : Finset (OnePoint (ZMod p))} {n : ℕ}
  {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ} {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem weighted_projective_profile_comparison (H : ProjectiveWeightBounds N n a c U ω) {μ : ℝ} (hμ : μ ∈ ima_100 p) (j : ℕ) :
    sequence_error_term n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (projective_family_weight N (a - c) j μ : ℝ)) (fun j => (weighted_set_profile U (projective_weight_transform N n ω) j μ : ℝ)) (j + 1) ≤ sequence_error_term n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (projective_family_weight N (a - c) j μ : ℝ)) (fun j => (weighted_set_profile U (projective_weight_transform N n ω) j μ : ℝ)) j ∧
      0 ≤ sequence_error_term n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (projective_family_weight N (a - c) j μ : ℝ)) (fun j => (weighted_set_profile U (projective_weight_transform N n ω) j μ : ℝ)) j := by
  have hμ1 := one_lt_parameter H.hW hμ
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast H.hk
  have h_le_8696 : ∀ j, (1 - 2 * (N.card : ℝ)⁻¹) * (weighted_set_profile U (projective_weight_transform N n ω) j μ : ℝ) = projective_family_weight N (a - c) j μ := by
    intro j
    rw [← coe_one_sub_two_inv_card N H.hk, ← NNReal.coe_mul, projective_profile_eq_difference H j hμ]
  have h_loc_23239 : ∀ j, (weighted_set_profile U (projective_weight_transform N n ω) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
    intro j
    have hb := card_mul_projective_weight_le N (a - c) j (by linarith : (0 : ℝ) < μ) H.hk
    have hs : ∑ v ∈ N, (((a - c) v j μ : ℝ≥0) : ℝ) = ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      show ((a v j μ - c v j μ : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_sub ((H.hac v j μ hμ).1)]
    rw [hs] at hb
    have e := h_le_8696 j
    have h_lt_380 : (0 : ℝ) < N.card := by linarith
    have e2 : (N.card : ℝ) * (projective_family_weight N (a - c) j μ : ℝ) = (N.card - 2) * (weighted_set_profile U (projective_weight_transform N n ω) j μ : ℝ) := by
      rw [← e]
      field_simp
    rw [e2] at hb
    exact le_of_mul_le_mul_left hb (by linarith)
  have hz : ∀ j, n ≤ j → (∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) = 0 ∧ (projective_family_weight N (a - c) j μ : ℝ) = 0 ∧
      (weighted_set_profile U (projective_weight_transform N n ω) j μ : ℝ) = 0 := by
    intro j hj
    have ht : weighted_set_profile U (projective_weight_transform N n ω) j μ = 0 := by
      simp [weighted_set_profile, projective_weight_transform, not_lt.2 hj]
    refine ⟨?_, ?_, by rw [ht]; rfl⟩
    · refine Finset.sum_eq_zero fun v _ => ?_
      rw [(H.ha v).2.2.2 j hj, (H.hc v).2.2.2 j hj]
      simp
    · rw [← h_le_8696 j, ht]
      simp
  exact tail_vanishes n (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ)) (fun j => (projective_family_weight N (a - c) j μ : ℝ)) (fun j => (weighted_set_profile U (projective_weight_transform N n ω) j μ : ℝ)) h_le_8696 (fun j => NNReal.coe_nonneg _) h_loc_23239
    (sum_profile_difference_le N (fun v j => H.hac v j μ hμ)) hz j


theorem combined_profile_bounds (H : ProjectiveWeightBounds N n a c U ω) {μ : ℝ} (hμ : μ ∈ ima_100 p) (j : ℕ) :
    ((N.card : ℝ≥0)⁻¹ * weighted_set_profile U (projective_weight_transform N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), weighted_set_profile U (projective_weight_transform N n ω) m μ) ≤ aggregate_projective_profiles N a c j μ ∧
      ((combined_prime_profile N n a c U (projective_weight_transform N n ω)) j μ : ℝ) = sequence_error_term n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (projective_family_weight N (a - c) j μ : ℝ)) (fun j => (weighted_set_profile U (projective_weight_transform N n ω) j μ : ℝ)) j := by
  have hr := (weighted_projective_profile_comparison H hμ j).2
  unfold sequence_error_term at hr
  have hle : ((N.card : ℝ≥0)⁻¹ * weighted_set_profile U (projective_weight_transform N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), weighted_set_profile U (projective_weight_transform N n ω) m μ) ≤ aggregate_projective_profiles N a c j μ := by
    rw [← NNReal.coe_le_coe, aggregate_profile_eq_half_sub H j hμ]
    push_cast
    linarith
  refine ⟨hle, ?_⟩
  unfold combined_prime_profile sequence_error_term
  rw [NNReal.coe_sub hle, aggregate_profile_eq_half_sub H j hμ]
  push_cast
  ring

theorem projective_profile_eq_aggregate (H : ProjectiveWeightBounds N n a c U ω) {μ : ℝ} (hμ : μ ∈ ima_100 p) (j : ℕ) :
    piecewise_weighted_profile n U (projective_weight_transform N n ω) (combined_prime_profile N n a c U (projective_weight_transform N n ω)) j μ + (N.card : ℝ≥0)⁻¹ * weighted_set_profile U (projective_weight_transform N n ω) j μ =
      aggregate_projective_profiles N a c j μ := by
  have hle := (combined_profile_bounds H hμ j).1
  unfold piecewise_weighted_profile combined_prime_profile
  rw [add_assoc, add_comm (∑ m ∈ (Finset.range n).filter (j < ·), weighted_set_profile U (projective_weight_transform N n ω) m μ),
    tsub_add_cancel_of_le hle]

theorem aggregate_profiles_eq_zero_of_le (H : ProjectiveWeightBounds N n a c U ω) {j : ℕ} (hj : n ≤ j) : aggregate_projective_profiles N a c j = 0 := by
  funext μ
  have ha0 : ∀ v, a v j = 0 := fun v => (H.ha v).2.2.2 j hj
  have hc0 : ∀ v, c v j = 0 := fun v => (H.hc v).2.2.2 j hj
  simp [aggregate_projective_profiles, com_125.mat_100, Set.indicator_apply, ha0, hc0]

theorem measurable_aggregate_profiles (H : ProjectiveWeightBounds N n a c U ω) (j : ℕ) : Measurable (aggregate_projective_profiles N a c j) := by
  have h_le_8298 : ∀ v, Measurable (a v j) := fun v => (H.ha v).1 j
  have h_lt_825 : ∀ v, Measurable (c v j) := fun v => (H.hc v).1 j
  have h_le_3673 : ∀ v, Measurable fun μ => (((a - c) v j μ : ℝ≥0) : ℝ) :=
    fun v => ((h_le_8298 v).sub (h_lt_825 v)).coe_nnreal_real
  have hg : Measurable (projective_family_weight N (a - c) j) := by
    unfold projective_family_weight
    refine Measurable.real_toNNReal (Measurable.sub (Finset.measurable_sum _ fun v _ => ?_)
      (measurable_const.mul measurable_id))
    exact (measurable_const.mul ((h_le_3673 v).min measurable_id)).sub (h_le_3673 v)
  unfold aggregate_projective_profiles com_125.mat_100
  refine Measurable.indicator ?_ (mea_101 H.hW)
  exact ((Finset.measurable_sum _ fun v _ => (h_le_8298 v).add (h_lt_825 v)).sub hg).div_const _

theorem measurable_weighted_set_profile_1 {U : ι → Set ℝ} (h_loc_6669 : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) :
    Measurable (weighted_set_profile U γ m) := by
  unfold weighted_set_profile
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_real_toNNReal.indicator (h_loc_6669 i))

theorem combined_prime_profile_bounded (H : ProjectiveWeightBounds N n a c U ω) (h_loc_6669 : ∀ i, MeasurableSet (U i)) :
    nonnegative_function_family_bound n (combined_prime_profile N n a c U (projective_weight_transform N n ω)) := by
  classical
  choose Dua_101 h_le_6021 using fun v => (H.ha v).2.1
  choose Int_101 hBc using fun v => (H.hc v).2.1
  refine ⟨fun j => ?_, ⟨∑ v ∈ N, (Dua_101 v + Int_101 v), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold combined_prime_profile
    exact (measurable_aggregate_profiles H j).sub ((measurable_const.mul (measurable_weighted_set_profile_1 h_loc_6669 _ j)).add
      (Finset.measurable_sum _ fun m _ => measurable_weighted_set_profile_1 h_loc_6669 _ m))
  · unfold combined_prime_profile aggregate_projective_profiles com_125.mat_100
    refine tsub_le_self.trans ?_
    rw [Set.indicator_apply]
    split_ifs
    · refine (NNReal.half_le_self _).trans (tsub_le_self.trans (Finset.sum_le_sum fun v _ => ?_))
      exact add_le_add (h_le_6021 v j μ) (hBc v j μ)
    · exact bot_le
  · by_cases hμ : μ ∈ ima_100 p
    · rw [← NNReal.coe_le_coe, (combined_profile_bounds H hμ (j + 1)).2, (combined_profile_bounds H hμ j).2]
      exact (weighted_projective_profile_comparison H hμ j).1
    · have : aggregate_projective_profiles N a c (j + 1) μ = 0 := by
        simp [aggregate_projective_profiles, com_125.mat_100, Set.indicator_of_notMem hμ]
      simp [combined_prime_profile, this]
  · funext μ
    simp [combined_prime_profile, aggregate_profiles_eq_zero_of_le H hj]

end com_125.Cone.PrimeSampling
