module
public import P.LocalExponentSumSubCorrection_M52190
public import P.IndexedPresentationEstimate_M10356

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

namespace MeasuredFinset

theorem family_bound_component {n j : ℕ} (hj : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) :
    nonnegative_function_family_bound n (bal_100 j I) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold bal_100
    split_ifs
    · exact measurable_one.indicator hI
    · exact measurable_const
  · unfold bal_100
    split_ifs
    · by_cases h : μ ∈ I <;> simp [Set.indicator, h]
    · simp
  · unfold bal_100
    split_ifs with h1 h2 h2 <;> first | exact le_rfl | omega | exact zero_le _ | simp
  · unfold bal_100
    simp [show ¬ m < j by omega]

theorem ball_endpoint_succ_le (g : FiniteSetWithZeroAndFinset) {i i' : ℕ} (h : i < i') :
    g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have h1 : ((i : ℝ) + 1) ≤ i' := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 g.inv_sq_pos.le)) g.beta_condition.le

theorem interval_index_unique_1 (g : FiniteSetWithZeroAndFinset) {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.tendsto_centered_value_log i) (h' : μ ∈ g.tendsto_centered_value_log i') :
    i = i' := by
  by_contra eva_108
  rcases Nat.lt_or_gt_of_ne eva_108 with hlt | hlt
  · linarith [h.2, h'.1, ball_endpoint_succ_le g hlt]
  · linarith [h.1, h'.2, ball_endpoint_succ_le g hlt]

theorem sum_tail_sub_telescoping (b : ℕ → ℝ) (m : ℕ) : ∀ n, ∑ j ∈ Finset.range n,
    (if m < j + 1 then b j - b (j + 1) else 0) = b (min m n) - b n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_tail_sub_telescoping b m n]
    by_cases h : m < n + 1
    · simp only [h, ↓reduceIte]
      rw [min_eq_left (by omega), min_eq_left (by omega)]; ring
    · simp only [h, ↓reduceIte]
      rw [min_eq_right (by omega), min_eq_right (by omega)]; ring

theorem sample_size_bounds {T : ℝ} {n K N : ℕ} (hT : 100 ≤ T) (hn : (n : ℝ) ≤ T) (hK : (K : ℝ) ≤ T)
    (hN : N = n * K + 1) : (1 : ℝ) ≤ N ∧ (N : ℝ) ≤ 2 * T ^ 2 := by
  have log_size_le : (N : ℝ) = n * K + 1 := by rw [hN]; push_cast; ring
  have h_loc_18405 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h0K : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  rw [log_size_le]
  constructor
  · nlinarith [mul_nonneg h_loc_18405 h0K]
  · nlinarith [mul_le_mul hn hK h0K (by linarith)]

theorem log_scale_product_bounds {T S : ℝ} {d c₁ : ℕ} (hT : 100 ≤ T) (hS1 : 1 ≤ S) (hS2 : S ≤ T ^ (d + 3)) :
    0 ≤ Real.log (2 * S * T ^ (c₁ + 4)) ∧ Real.log (2 * S * T ^ (c₁ + 4)) ≤ T ^ (d + c₁ + 8) := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h1 : (1 : ℝ) ≤ T ^ (c₁ + 4) := one_le_pow₀ pol_110
  have tangent_size_one_of_height_axioms : 1 ≤ 2 * S * T ^ (c₁ + 4) := by nlinarith
  refine ⟨Real.log_nonneg tangent_size_one_of_height_axioms, ?_⟩
  calc Real.log (2 * S * T ^ (c₁ + 4)) ≤ 2 * S * T ^ (c₁ + 4) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    _ ≤ 2 * T ^ (d + 3) * T ^ (c₁ + 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 * T ^ (d + c₁ + 7) := by ring
    _ ≤ T * T ^ (d + c₁ + 7) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = T ^ (d + c₁ + 8) := by ring

theorem weighted_sample_bound_nonneg {T β N S L : ℝ} {d c₁ : ℕ} (hT : 100 ≤ T) (h_le_1699 : 1 ≤ β) (lie_103 : 0 ≤ N) (hN2 : N ≤ 2 * T ^ 2)
    (h_arg_10407 : 0 ≤ S) (hS2 : S ≤ T ^ (d + 3)) (h_lt_325 : 0 ≤ L) (hL : L ≤ T ^ (d + c₁ + 8)) :
    0 ≤ N * (β * T * T ^ d) + 2000 * N * S * L ∧
      N * (β * T * T ^ d) + 2000 * N * S * L ≤ β * T ^ (2 * d + c₁ + 16) := by
  have adj_101 : (0 : ℝ) < T := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_ne_zero_1056 : (0 : ℝ) < β := by linarith
  have mono : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b h => pow_le_pow_right₀ pol_110 h
  have hle_101 : N * (β * T * T ^ d) ≤ β * T ^ (2 * d + c₁ + 15) := by
    calc N * (β * T * T ^ d) ≤ (2 * T ^ 2) * (β * T * T ^ d) :=
          mul_le_mul_of_nonneg_right hN2 (by positivity)
      _ = β * (2 * T ^ (d + 3)) := by ring
      _ ≤ β * (T * T ^ (d + 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h_ne_zero_1056.le
      _ = β * T ^ (d + 4) := by ring
      _ ≤ β * T ^ (2 * d + c₁ + 15) := mul_le_mul_of_nonneg_left (mono _ _ (by omega)) h_ne_zero_1056.le
  have hle_122 : 2000 * N * S * L ≤ T ^ (2 * d + c₁ + 15) := by
    calc 2000 * N * S * L ≤ 2000 * (2 * T ^ 2) * T ^ (d + 3) * T ^ (d + c₁ + 8) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hN2 (by norm_num)) hS2 h_arg_10407 (by positivity))
            hL h_lt_325 (by positivity)
      _ = 4000 * T ^ (2 * d + c₁ + 13) := by ring
      _ ≤ T ^ 2 * T ^ (2 * d + c₁ + 13) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = T ^ (2 * d + c₁ + 15) := by ring
  have h3 : T ^ (2 * d + c₁ + 15) ≤ β * T ^ (2 * d + c₁ + 15) := le_mul_of_one_le_left (by positivity) h_le_1699
  refine ⟨by positivity, ?_⟩
  calc N * (β * T * T ^ d) + 2000 * N * S * L ≤ β * T ^ (2 * d + c₁ + 15) * 2 := by linarith
    _ ≤ β * T ^ (2 * d + c₁ + 15) * T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = β * T ^ (2 * d + c₁ + 16) := by ring

theorem binary_entropy_le_sqrt {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Real.binEntropy x ≤ 2 * Real.sqrt x + x := by
  rcases h0.eq_or_lt with h | hx
  · rw [← h]; simp
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold Real.negMulLog
  have hr0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hrx : Real.sqrt x ^ 2 = x := Real.sq_sqrt h0
  have hA : -x * Real.log x ≤ 2 * Real.sqrt x := by
    have hl : Real.log x = 2 * Real.log (Real.sqrt x) := by
      conv_lhs => rw [← hrx]
      rw [Real.log_pow]; push_cast; ring
    have exc_100 : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hr0)
    rw [Real.log_inv] at exc_100
    have hm : Real.sqrt x ^ 2 * (Real.sqrt x)⁻¹ = Real.sqrt x := by field_simp
    have hk := mul_le_mul_of_nonneg_left exc_100 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt x ^ 2)
    have hx' : -x * (2 * Real.log (Real.sqrt x)) = 2 * Real.sqrt x ^ 2 * -Real.log (Real.sqrt x) := by
      rw [hrx]; ring
    rw [hl, hx']
    nlinarith [sq_nonneg (Real.sqrt x)]
  have hB : -(1 - x) * Real.log (1 - x) ≤ x := by
    have h1x : 0 < 1 - x := by linarith
    have h_ne_95 : 1 - x ≠ 0 := h1x.ne'
    have exc_100 : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 h1x)
    rw [Real.log_inv] at exc_100
    have hk := mul_le_mul_of_nonneg_left exc_100 h1x.le
    have e : (1 - x) * ((1 - x)⁻¹ - 1) = x := by
      field_simp
      ring
    nlinarith
  linarith

theorem entropy_sqrt_bound {T τ τ' : ℝ} {c₁ : ℕ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ τ')
    (hτ' : τ' = (T ^ (4 * c₁ + 4))⁻¹) : 4 * exists_uniform_approximation_exponent (τ + τ') T ≤ (T ^ c₁)⁻¹ / 4 := by
  have adj_101 : 0 < T := by linarith
  set t := T⁻¹ with ht
  have exc_101 : 0 < t := inv_pos.2 adj_101
  have htT : t * T = 1 := inv_mul_cancel₀ adj_101.ne'
  have mem_base_of_mem_dvr_localizations : t ≤ 1 / 100 := by nlinarith
  set s := t ^ c₁ with hs
  have hs0 : 0 < s := pow_pos exc_101 _
  have hs1 : s ≤ 1 := pow_le_one₀ exc_101.le (by linarith)
  have h_loc_23778 : (T ^ c₁)⁻¹ = s := by rw [hs, ht, inv_pow]
  have h_loc_15286 : τ' = (s ^ 2 * t ^ 2) ^ 2 := by rw [hτ', ← inv_pow, hs, ht]; ring
  rw [h_loc_23778]
  set x := τ + τ' with hx
  set u := s ^ 2 * t ^ 2 with hu
  have height_pair_one : t ^ 2 ≤ 1 / 10000 := by nlinarith
  have hu0 : 0 < u := by positivity
  have h_subset_95 : u ≤ s ^ 2 / 10000 := by
    have := mul_le_mul_of_nonneg_left height_pair_one (by positivity : (0 : ℝ) ≤ s ^ 2)
    rw [hu]; linarith
  have det_eq_weight_two_minor : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hu1 : u ≤ 1 / 10000 := by nlinarith
  have h_le_6719 : 0 < τ' := by rw [h_loc_15286]; positivity
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 * u ^ 2 := by linarith
  have shifted_commutator_sandwich_eq_zero : u ^ 2 ≤ u := by nlinarith
  have hx1 : x < 1 := by nlinarith
  have h_loc_10850 := binary_entropy_le_sqrt hx0 hx1
  have hsq : Real.sqrt x ≤ 2 * u := by
    rw [show 2 * u = Real.sqrt ((2 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h_loc_6446 : x * T ≤ 2 * s ^ 4 * t ^ 3 := by
    have h1 : x * T ≤ 2 * u ^ 2 * T := mul_le_mul_of_nonneg_right hx2 adj_101.le
    have h2 : 2 * u ^ 2 * T = 2 * s ^ 4 * t ^ 3 * (t * T) := by rw [hu]; ring
    rw [h2, htT, mul_one] at h1
    exact h1
  have mul_106 : s ^ 4 * t ^ 3 ≤ u := by
    have h1 : s ^ 2 * t ≤ 1 := by nlinarith
    have h2 : s ^ 4 * t ^ 3 = u * (s ^ 2 * t) := by rw [hu]; ring
    rw [h2]; nlinarith
  have h_loc_1568 : Real.binEntropy x + x * T ≤ (s / 16) ^ 2 := by
    have h_loc_7607 : (s / 16) ^ 2 = s ^ 2 / 256 := by ring
    rw [h_loc_7607]; linarith
  have hf : exists_uniform_approximation_exponent x T ≤ s / 16 := by
    unfold exists_uniform_approximation_exponent
    rw [show s / 16 = Real.sqrt ((s / 16) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_loc_1568
  linarith

end MeasuredFinset

end com_125
