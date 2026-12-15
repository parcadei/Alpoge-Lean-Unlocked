module
public import P.CombinedProfileBounds_M89454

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

theorem two_term_weight_sum {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0) (t : ℝ≥0) (i : ℕ) (μ : ℝ)
    (f : Set ℝ → ℕ → ℝ≥0 → ℕ → ℝ → ℝ≥0)
    (hf : ∀ V m j, f V m t j = if j < m then recursive_weight_bound V else if j = m then t • recursive_weight_bound V else 0) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * f (U q.2) q.1 t i μ =
      ∑ m ∈ (Finset.range n).filter (i < ·), weighted_set_profile U γ m μ + t * weighted_set_profile U γ i μ := by
  classical
  rw [Finset.sum_product]
  have inner : ∀ m, ∑ i' : ι, γ m i' * f (U i') m t i μ =
      (if i < m then weighted_set_profile U γ m μ else 0) + (if i = m then t * weighted_set_profile U γ m μ else 0) := by
    intro m
    simp only [hf]
    by_cases h1 : i < m
    · have h2 : i ≠ m := by omega
      simp [h1, h2, weighted_set_profile]
    · by_cases h2 : i = m
      · subst h2
        simp [weighted_set_profile, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun m _ => inner m, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have : n ≤ i := by simpa using h
    simp [weighted_set_profile, hγ i this]

theorem inverse_card_profile_estimate (H : ProjectiveWeightBounds N n a c U ω) (i : ℕ) :
    com_125.mat_100 p (combine_point_weights N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (projective_weight_transform N n ω) q.1 q.2 • com_125.mat_100 p (interval_weight_sequence (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + com_125.mat_100 p ((combined_prime_profile N n a c U (projective_weight_transform N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (projective_weight_transform N n ω) m = 0 := fun m hm => by
    funext i'
    simp [projective_weight_transform, not_lt.2 hm]
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
    have hs := two_term_weight_sum (U := U) hγ (1 - (N.card : ℝ≥0)⁻¹) i μ (fun V m _ => interval_weight_sequence V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [interval_weight_sequence])
    rw [hs]
    have hr := (combined_profile_bounds H hμ i).2
    have h_le_8696 := projective_profile_eq_difference H i hμ
    have h_loc_15953 : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
      have := two_mul_inv_card_lt_one N H.hk
      rw [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe] at *
      push_cast at *
      linarith [inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) N.card)]
    rw [← NNReal.coe_inj]
    push_cast [NNReal.coe_sub h_loc_15953]
    have h_loc_17938 : (1 - 2 * (N.card : ℝ)⁻¹) * (weighted_set_profile U (projective_weight_transform N n ω) i μ : ℝ) = (projective_family_weight N (a - c) i μ : ℝ) := by
      rw [← coe_one_sub_two_inv_card N H.hk, ← NNReal.coe_mul, h_le_8696]
    rw [pair_sum_eq_half_total H i hμ, hr]
    unfold sequence_error_term
    push_cast
    linear_combination (-1 : ℝ) * h_loc_17938
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

theorem inverse_card_profile_sum_bound (H : ProjectiveWeightBounds N n a c U ω) (i : ℕ) :
    com_125.mat_100 p (aggregate_projective_profiles N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (projective_weight_transform N n ω) q.1 q.2 • com_125.mat_100 p (scale_weight_1 (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + com_125.mat_100 p ((combined_prime_profile N n a c U (projective_weight_transform N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (projective_weight_transform N n ω) m = 0 := fun m hm => by
    funext i'
    simp [projective_weight_transform, not_lt.2 hm]
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
    have hs := two_term_weight_sum (U := U) hγ (N.card : ℝ≥0)⁻¹ i μ (fun V m _ => scale_weight_1 V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [scale_weight_1])
    rw [hs]
    have e := projective_profile_eq_aggregate H hμ i
    unfold piecewise_weighted_profile at e
    rw [← e]
    ring
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

theorem local_mean_square_add_bound (H : ProjectiveWeightBounds N n a c U ω) (i : ℕ) :
    com_125.mat_100 p (combine_point_weights N a c i) + com_125.mat_100 p (aggregate_projective_profiles N a c i) =
      ∑ v ∈ N, (com_125.mat_100 p (a v i) + com_125.mat_100 p (c v i)) := by
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply]
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
    rw [← NNReal.coe_inj]
    push_cast
    rw [pair_sum_eq_half_total H i hμ, aggregate_profile_eq_half_sub H i hμ]
    ring
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

end com_125.Cone.PrimeSampling
