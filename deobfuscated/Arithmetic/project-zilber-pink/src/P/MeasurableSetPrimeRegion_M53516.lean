module
public import P.DisjointFamilyEstimate_M10878
public import P.ProjectiveFamilyWeightLeSum_M50291
public import P.SumTailEqHeadAddTail_M51932

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeSampling
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (N : Finset (OnePoint (ZMod p)))

def projective_weight_profile (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) (m : ℕ) (i : ι) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2)

def projective_weight_transform (n : ℕ) (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : ℕ → ι → ℝ≥0 :=
  fun m i => if m < n then projective_weight_profile N ω m i / (1 - 2 * (N.card : ℝ≥0)⁻¹) else 0

def combined_prime_profile (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) :
    ℕ → ℝ → ℝ≥0 :=
  fun j μ => aggregate_projective_profiles N a c j μ - ((N.card : ℝ≥0)⁻¹ * weighted_set_profile U γ j μ +
    ∑ m ∈ (Finset.range n).filter (j < ·), weighted_set_profile U γ m μ)

theorem one_lt_parameter (hW : pri_102) {μ : ℝ} (hμ : μ ∈ ima_100 p) : 1 < μ := by
  rw [hW.1 p] at hμ
  exact hμ.1

theorem mea_101 (hW : pri_102) : MeasurableSet (ima_100 p) := by
  rw [hW.1 p]
  exact measurableSet_Ioo

theorem profile_difference_on_cell {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal)
    (m : ℕ) (i : ι) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ∈ U i) :
    projective_family_weight N (a - c) m μ = projective_weight_profile N ω m i * μ.toNNReal := by
  unfold projective_family_weight projective_weight_profile
  have hd : ∀ v ∈ N, (((a - c) v m μ : ℝ≥0) : ℝ) = ω v m i * μ := by
    intro v wed_100
    have : (a - c) v m μ = a v m μ - c v m μ := rfl
    rw [this, hω v wed_100 m i μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have hsum : ∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
      μ * ∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v wed_100 => ?_
    rw [hd v wed_100]
    have : min ((ω v m i : ℝ) * μ) μ = min (ω v m i : ℝ) 1 * μ := by
      rw [min_mul_of_nonneg _ _ hμ0.le, one_mul]
    rw [this]
    ring
  rw [hsum, show μ * (∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2 * μ =
      μ * ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2) by ring, Real.toNNReal_mul hμ0.le, mul_comm]

theorem weighted_profile_apply {U : ι → Set ℝ} (pairwise_disjoint_1 : Pairwise (Function.onFun Disjoint U)) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) {i : ι} {μ : ℝ} (hμ : μ ∈ U i) : weighted_set_profile U γ m μ = γ m i * μ.toNNReal := by
  classical
  unfold weighted_set_profile
  rw [Finset.sum_eq_single i]
  · simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
  · intro i' _ hi'
    have hd : Disjoint (U i') (U i) := pairwise_disjoint_1 hi'
    have : μ ∉ U i' := fun h => Set.disjoint_left.1 hd h hμ
    simp [recursive_weight_bound, Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_univ i) h


structure ProjectiveWeightBounds (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ)
    (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : Prop where
  hW : pri_102
  ha : ∀ v, nonnegative_function_family_bound n (a v)
  hc : ∀ v, nonnegative_function_family_bound n (c v)
  hac : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ
  hk : 3 ≤ N.card
  pairwise_disjoint_1 : Pairwise (Function.onFun Disjoint U)
  hUc : ⋃ i, U i = ima_100 p
  hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal

theorem two_mul_inv_card_lt_one (hk : 3 ≤ N.card) : (2 : ℝ≥0) * (N.card : ℝ≥0)⁻¹ < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  rw [← div_eq_mul_inv, div_lt_one (by linarith)]
  linarith

theorem coe_one_sub_two_inv_card (hk : 3 ≤ N.card) :
    ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * (N.card : ℝ)⁻¹ := by
  rw [NNReal.coe_sub (two_mul_inv_card_lt_one N hk).le]
  push_cast
  ring

variable {N} {n : ℕ} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
  {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem projective_profile_eq_difference (H : ProjectiveWeightBounds N n a c U ω) (m : ℕ) {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    (1 - 2 * (N.card : ℝ≥0)⁻¹) * weighted_set_profile U (projective_weight_transform N n ω) m μ = projective_family_weight N (a - c) m μ := by
  have hμ1 := one_lt_parameter H.hW hμ
  obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := by
    rw [← H.hUc] at hμ
    exact Set.mem_iUnion.1 hμ
  rw [weighted_profile_apply H.pairwise_disjoint_1 _ m hi]
  by_cases hm : m < n
  · rw [profile_difference_on_cell N H.hω m i (by linarith) hi]
    simp only [projective_weight_transform, if_pos hm]
    have eva_108 : (1 - 2 * (N.card : ℝ≥0)⁻¹) ≠ 0 := (tsub_pos_of_lt (two_mul_inv_card_lt_one N H.hk)).ne'
    rw [← mul_assoc]
    congr 1
    rw [mul_div_assoc', mul_comm (1 - 2 * (N.card : ℝ≥0)⁻¹) (projective_weight_profile N ω m i), mul_div_assoc, div_self eva_108, mul_one]
  · have h0 : ∀ v, (((a - c) v m μ : ℝ≥0) : ℝ) = 0 := by
      intro v
      have ha0 : a v m = 0 := (H.ha v).2.2.2 m (not_lt.1 hm)
      have hc0 : c v m = 0 := (H.hc v).2.2.2 m (not_lt.1 hm)
      show ((a v m μ - c v m μ : ℝ≥0) : ℝ) = 0
      rw [ha0, hc0]
      simp
    simp only [projective_weight_transform, if_neg hm, zero_mul, mul_zero]
    symm
    unfold projective_family_weight
    apply Real.toNNReal_of_nonpos
    simp only [h0, min_eq_left (by linarith : (0 : ℝ) ≤ μ), mul_zero, sub_zero, Finset.sum_const_zero]
    linarith

theorem projective_sub_weight_le (H : ProjectiveWeightBounds N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    (projective_family_weight N (a - c) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ) := by
  have hμ1 := one_lt_parameter H.hW hμ
  refine (projective_family_weight_le_sum N (a - c) j (by linarith) H.hk).trans (Finset.sum_le_sum fun v _ => ?_)
  have : (((a - c) v j μ : ℝ≥0) : ℝ) ≤ a v j μ := NNReal.coe_le_coe.2 tsub_le_self
  have h2 : (0 : ℝ) ≤ c v j μ := NNReal.coe_nonneg _
  linarith

theorem aggregate_profile_eq_half_sub (H : ProjectiveWeightBounds N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    (aggregate_projective_profiles N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) - projective_family_weight N (a - c) j μ) / 2 := by
  have hle : projective_family_weight N (a - c) j μ ≤ ∑ v ∈ N, (a v j μ + c v j μ) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact projective_sub_weight_le H j hμ
  unfold aggregate_projective_profiles com_125.mat_100
  rw [Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub hle]
  push_cast
  ring

theorem pair_sum_eq_half_total (H : ProjectiveWeightBounds N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    (combine_point_weights N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) + projective_family_weight N (a - c) j μ) / 2 := by
  unfold combine_point_weights com_125.mat_100
  rw [Set.indicator_of_mem hμ, NNReal.coe_div]
  push_cast
  ring

end com_125.Cone.PrimeSampling
