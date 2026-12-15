module
public import Mathlib

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1.IntegerSeparation
open Finset

def bivariate_series_value (γ : ℕ → ℕ → ℝ) (u v : ℝ) : ℝ :=
  ∑ i ∈ range 5, ∑ j ∈ range 4, γ i j * u ^ i * v ^ j

def transform_polynomial_atlas (γ : ℕ → ℕ → ℝ) (k l : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ range 5, ∑ j ∈ range 4,
    γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l)

def iterated_polynomial_condition_1 (γ : ℕ → ℕ → ℝ) (W : ℕ) : Prop := ∀ i j, γ i j ≠ 0 → 12 * i + 18 * j ≤ W

def homogeneous_coefficient_bound (γ : ℕ → ℕ → ℝ) : ℝ := ∑ i ∈ range 5, ∑ j ∈ range 4, |γ i j| * 2 ^ i * 2 ^ j

def truncated_weight_sum (γ : ℕ → ℕ → ℝ) (N : ℕ) (u v m t : ℝ) : ℝ :=
  ∑ k ∈ range 5, ∑ l ∈ range 4, if k + l < N then transform_polynomial_atlas γ k l u v * m ^ l * t ^ (k + l) else 0

theorem transform_zero_zero (γ : ℕ → ℕ → ℝ) (u v : ℝ) :
    transform_polynomial_atlas γ 0 0 u v = bivariate_series_value γ u v := by
  simp [transform_polynomial_atlas, bivariate_series_value]

theorem add_pow_sum_range {i n : ℕ} (hi : i < n) (x y : ℝ) :
    (x + y) ^ i = ∑ k ∈ range n, (i.choose k : ℝ) * x ^ (i - k) * y ^ k := by
  rw [add_comm, add_pow]
  have hsub : range (i + 1) ⊆ range n := range_subset_range.2 (by omega)
  rw [← sum_subset hsub]
  · exact sum_congr rfl fun k _ => by ring
  · intro k _ hk
    rw [mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem bivariate_taylor_expansion (γ : ℕ → ℕ → ℝ) (u v a b : ℝ) :
    bivariate_series_value γ (u + a) (v + b) =
      ∑ k ∈ range 5, ∑ l ∈ range 4, transform_polynomial_atlas γ k l u v * a ^ k * b ^ l := by
  unfold bivariate_series_value transform_polynomial_atlas
  calc ∑ i ∈ range 5, ∑ j ∈ range 4, γ i j * (u + a) ^ i * (v + b) ^ j
      = ∑ i ∈ range 5, ∑ j ∈ range 4, ∑ k ∈ range 5, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := by
        refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        rw [add_pow_sum_range (mem_range.1 hi), add_pow_sum_range (mem_range.1 hj), mul_assoc,
          sum_mul_sum, mul_sum]
        exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    _ = ∑ i ∈ range 5, ∑ k ∈ range 5, ∑ j ∈ range 4, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range 5, ∑ i ∈ range 5, ∑ j ∈ range 4, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_comm
    _ = ∑ k ∈ range 5, ∑ i ∈ range 5, ∑ l ∈ range 4, ∑ j ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range 5, ∑ l ∈ range 4, ∑ i ∈ range 5, ∑ j ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_congr rfl fun k _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
        rw [sum_mul, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul, sum_mul]

theorem transform_zero_of_weight_lt {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : iterated_polynomial_condition_1 γ W) {k l : ℕ}
    (exists_compatible_local_transform : W < 12 * k + 18 * l) (u v : ℝ) : transform_polynomial_atlas γ k l u v = 0 := by
  unfold transform_polynomial_atlas
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hγ : γ i j = 0
  · simp [hγ]
  have hw := h i j hγ
  by_cases hk : i < k
  · simp [Nat.choose_eq_zero_of_lt hk]
  by_cases hl : j < l
  · simp [Nat.choose_eq_zero_of_lt hl]
  omega

theorem homogeneous_coefficient_bound_nonneg (γ : ℕ → ℕ → ℝ) : 0 ≤ homogeneous_coefficient_bound γ := by
  unfold homogeneous_coefficient_bound
  positivity

theorem abs_binomial_term_le {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : iterated_polynomial_condition_1 γ W) {i j : ℕ} (hi : i < 5)
    (hj : j < 4) (k l : ℕ) {K s u v : ℝ} (hK : 1 ≤ K) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (wed_100 : |v| ≤ K * s ^ 18) :
    |γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l)| ≤
      |γ i j| * 2 ^ i * 2 ^ j * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by
  have hs0 : 0 ≤ s := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hR : 0 ≤ |γ i j| * 2 ^ i * 2 ^ j * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by positivity
  by_cases hγ : γ i j = 0
  · simp [hγ]
  have hw := h i j hγ
  by_cases hk : i < k
  · simpa [Nat.choose_eq_zero_of_lt hk] using hR
  by_cases hl : j < l
  · simpa [Nat.choose_eq_zero_of_lt hl] using hR
  have hc1 : (i.choose k : ℝ) ≤ 2 ^ i := by exact_mod_cast Nat.choose_le_two_pow i k
  have nor_101 : (j.choose l : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow j l
  have hu' : |u| ^ (i - k) ≤ (K * s ^ 12) ^ (i - k) := pow_le_pow_left₀ (abs_nonneg _) hu _
  have hv' : |v| ^ (j - l) ≤ (K * s ^ 18) ^ (j - l) := pow_le_pow_left₀ (abs_nonneg _) wed_100 _
  have polynomial_height_condition_holds_8 : K ^ (i - k + (j - l)) ≤ K ^ 7 := pow_le_pow_right₀ hK (by omega)
  have lie_weight_generator : s ^ (12 * (i - k) + 18 * (j - l)) ≤ s ^ (W - 12 * k - 18 * l) :=
    pow_le_pow_right₀ hs (by omega)
  have height_bound_scaled_monomial : (K * s ^ 12) ^ (i - k) * (K * s ^ 18) ^ (j - l) =
      K ^ (i - k + (j - l)) * s ^ (12 * (i - k) + 18 * (j - l)) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]
    ring
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast]
  calc |γ i j| * (i.choose k : ℝ) * (j.choose l : ℝ) * |u| ^ (i - k) * |v| ^ (j - l)
      = |γ i j| * (i.choose k : ℝ) * (j.choose l : ℝ) * (|u| ^ (i - k) * |v| ^ (j - l)) := by
        ring
    _ ≤ |γ i j| * 2 ^ i * 2 ^ j * ((K * s ^ 12) ^ (i - k) * (K * s ^ 18) ^ (j - l)) := by
        gcongr
    _ = |γ i j| * 2 ^ i * 2 ^ j * (K ^ (i - k + (j - l)) * s ^ (12 * (i - k) + 18 * (j - l))) := by
        rw [height_bound_scaled_monomial]
    _ ≤ |γ i j| * 2 ^ i * 2 ^ j * (K ^ 7 * s ^ (W - 12 * k - 18 * l)) := by
        gcongr
    _ = _ := by ring

theorem abs_transform_polynomial_atlas_le {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : iterated_polynomial_condition_1 γ W) (k l : ℕ) {K s u v : ℝ}
    (hK : 1 ≤ K) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12) (wed_100 : |v| ≤ K * s ^ 18) :
    |transform_polynomial_atlas γ k l u v| ≤ homogeneous_coefficient_bound γ * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by
  unfold transform_polynomial_atlas homogeneous_coefficient_bound
  rw [sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  exact abs_binomial_term_le h (mem_range.1 hi) (mem_range.1 hj) k l hK hs hu wed_100

theorem scaled_polynomial_ideal_bound {γ : ℕ → ℕ → ℝ} {W N : ℕ} (h : iterated_polynomial_condition_1 γ W) (hN : 12 * N ≤ W)
    {K L s u v m t : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (wed_100 : |v| ≤ K * s ^ 18) (hm : |m| ≤ L * s ^ 6) (ht : |t| ≤ s ^ 12) {k l : ℕ} (hl : l < 4) :
    |transform_polynomial_atlas γ k l u v * t ^ k * (m * t) ^ l -
        (if k + l < N then transform_polynomial_atlas γ k l u v * m ^ l * t ^ (k + l) else 0)| ≤
      homogeneous_coefficient_bound γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by
  have hs0 : 0 ≤ s := by linarith
  have hK0 : 0 ≤ K := by linarith
  have h_lt_325 : 0 ≤ L := by linarith
  have hB := homogeneous_coefficient_bound_nonneg γ
  have hR : 0 ≤ homogeneous_coefficient_bound γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by positivity
  by_cases exists_compatible_local_transform : k + l < N
  · simp only [exists_compatible_local_transform, ↓reduceIte]
    have hz : transform_polynomial_atlas γ k l u v * t ^ k * (m * t) ^ l -
        transform_polynomial_atlas γ k l u v * m ^ l * t ^ (k + l) = 0 := by ring
    rw [hz, abs_zero]
    exact hR
  simp only [exists_compatible_local_transform, ↓reduceIte, sub_zero]
  by_cases hw : W < 12 * k + 18 * l
  · rw [transform_zero_of_weight_lt h hw, zero_mul, zero_mul, abs_zero]
    exact hR
  have hT := abs_transform_polynomial_atlas_le h k l hK hs hu wed_100
  have hm' : |m| ^ l ≤ L ^ 3 * s ^ (6 * l) := by
    calc |m| ^ l ≤ (L * s ^ 6) ^ l := pow_le_pow_left₀ (abs_nonneg _) hm _
      _ = L ^ l * s ^ (6 * l) := by rw [mul_pow, ← pow_mul]
      _ ≤ L ^ 3 * s ^ (6 * l) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by omega)) (by positivity)
  have ht' : |t| ^ (k + l - N) ≤ (s ^ 12) ^ (k + l - N) := pow_le_pow_left₀ (abs_nonneg _) ht _
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : W - 12 * k - 18 * l + 6 * l + 12 * (k + l - N) = W - 12 * N := by omega
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_mul]
  calc |transform_polynomial_atlas γ k l u v| * |t| ^ k * (|m| * |t|) ^ l
      = |transform_polynomial_atlas γ k l u v| * |m| ^ l * (|t| ^ N * |t| ^ (k + l - N)) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : N ≤ k + l), mul_pow, pow_add]
        ring
    _ ≤ (homogeneous_coefficient_bound γ * K ^ 7 * s ^ (W - 12 * k - 18 * l)) * (L ^ 3 * s ^ (6 * l)) *
          (|t| ^ N * (s ^ 12) ^ (k + l - N)) := by
        gcongr
    _ = homogeneous_coefficient_bound γ * K ^ 7 * L ^ 3 * |t| ^ N *
          s ^ (W - 12 * k - 18 * l + 6 * l + 12 * (k + l - N)) := by
        rw [← pow_mul, pow_add, pow_add]
        ring
    _ = _ := by rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]

theorem weighted_polynomial_estimate_1 {γ : ℕ → ℕ → ℝ} {W N : ℕ} (h : iterated_polynomial_condition_1 γ W) (hN : 12 * N ≤ W)
    {K L s u v m t : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (wed_100 : |v| ≤ K * s ^ 18) (hm : |m| ≤ L * s ^ 6) (ht : |t| ≤ s ^ 12) :
    |bivariate_series_value γ (u + t) (v + m * t) - truncated_weight_sum γ N u v m t| ≤
      20 * homogeneous_coefficient_bound γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by
  rw [bivariate_taylor_expansion]
  unfold truncated_weight_sum
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc |∑ k ∈ range 5, ∑ l ∈ range 4, (transform_polynomial_atlas γ k l u v * t ^ k * (m * t) ^ l -
          if k + l < N then transform_polynomial_atlas γ k l u v * m ^ l * t ^ (k + l) else 0)|
      ≤ ∑ k ∈ range 5, ∑ l ∈ range 4, |transform_polynomial_atlas γ k l u v * t ^ k * (m * t) ^ l -
          if k + l < N then transform_polynomial_atlas γ k l u v * m ^ l * t ^ (k + l) else 0| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k ∈ range 5, ∑ l ∈ range 4,
          homogeneous_coefficient_bound γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) :=
        sum_le_sum fun k _ => sum_le_sum fun l hl =>
          scaled_polynomial_ideal_bound h hN hK hL hs hu wed_100 hm ht (mem_range.1 hl)
    _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring

theorem series_at_unit_scale (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    truncated_weight_sum γ 1 u v m t = bivariate_series_value γ u v := by
  simp [truncated_weight_sum, sum_range_succ, transform_zero_zero]

theorem linear_part_along_slope (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    truncated_weight_sum γ 2 u v m t =
      bivariate_series_value γ u v + (transform_polynomial_atlas γ 1 0 u v + transform_polynomial_atlas γ 0 1 u v * m) * t := by
  simp [truncated_weight_sum, sum_range_succ, transform_zero_zero]
  ring

theorem quadratic_directional_expansion (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    truncated_weight_sum γ 3 u v m t =
      bivariate_series_value γ u v + (transform_polynomial_atlas γ 1 0 u v + transform_polynomial_atlas γ 0 1 u v * m) * t +
        (transform_polynomial_atlas γ 2 0 u v + transform_polynomial_atlas γ 1 1 u v * m + transform_polynomial_atlas γ 0 2 u v * m ^ 2) *
          t ^ 2 := by
  simp [truncated_weight_sum, sum_range_succ, transform_zero_zero]
  ring

theorem bivariate_series_add (γ δ : ℕ → ℕ → ℝ) (u v : ℝ) :
    bivariate_series_value (γ + δ) u v = bivariate_series_value γ u v + bivariate_series_value δ u v := by
  simp only [bivariate_series_value, Pi.add_apply, add_mul, sum_add_distrib]

theorem transform_coefficient_add (γ δ : ℕ → ℕ → ℝ) (k l : ℕ) (u v : ℝ) :
    transform_polynomial_atlas (γ + δ) k l u v = transform_polynomial_atlas γ k l u v + transform_polynomial_atlas δ k l u v := by
  simp only [transform_polynomial_atlas, Pi.add_apply, add_mul, sum_add_distrib]

theorem iterated_polynomial_condition_1.add {γ δ : ℕ → ℕ → ℝ} {W : ℕ} (hγ : iterated_polynomial_condition_1 γ W) (hδ : iterated_polynomial_condition_1 δ W) :
    iterated_polynomial_condition_1 (γ + δ) W := by
  intro i j hij
  by_cases h0 : γ i j = 0
  · refine hδ i j fun hd => hij ?_
    simp [h0, hd]
  · exact hγ i j h0

theorem iterated_polynomial_condition_1.mono {γ : ℕ → ℕ → ℝ} {W W' : ℕ} (h : iterated_polynomial_condition_1 γ W) (hW : W ≤ W') :
    iterated_polynomial_condition_1 γ W' :=
  fun i j hij => (h i j hij).trans hW

end w_arith.Deduction_1.BinaryValues_1.IntegerSeparation
