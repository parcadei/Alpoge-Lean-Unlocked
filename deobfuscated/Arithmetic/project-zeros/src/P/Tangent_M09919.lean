module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import P.ExistsExtensionCoveringPoint_M39926

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExtendedRiemannHypothesis_1.Local_1.finite_norm_estimate

def sequence_index (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ k ∈ Finset.range i, f k

def finsum_sigma_of_finite_support (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range h, μ i * ((sequence_index f (i + 1) - max j (sequence_index f i) : ℕ) : ℝ)

def indexed_level_weight (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (i : ℕ) : ℝ :=
  finsum_sigma_of_finite_support h f μ (sequence_index f (i + 1)) + (sequence_index f (i + 1) : ℝ) * μ i

def tangent_1 (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (i j : ℕ) : ℝ :=
  max 0 (indexed_level_weight h f μ i - (j : ℝ) * μ i)

variable {h : ℕ} {f : ℕ → ℕ} {μ : ℕ → ℝ}

theorem sequence_index_succ (i : ℕ) : sequence_index f (i + 1) = sequence_index f i + f i := Finset.sum_range_succ _ _

theorem sequence_index_monotone : Monotone (sequence_index f) :=
  monotone_nat_of_le_succ fun n => by rw [sequence_index_succ]; omega

theorem coordinate_map_expansion {n k : ℕ} (hk : k < sequence_index f n) : ∃ i < n, sequence_index f i ≤ k ∧ k < sequence_index f (i + 1) := by
  induction n with
  | zero => simp [sequence_index] at hk
  | succ n ih =>
    by_cases hk' : k < sequence_index f n
    · obtain ⟨i, hi, h1, h2⟩ := ih hk'
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, hk⟩

private theorem sub_max_eq_succ_add_indicator (a b j : ℕ) :
    b - max j a = b - max (j + 1) a + (if a ≤ j ∧ j < b then 1 else 0) := by
  simp only [Nat.max_def]
  split_ifs <;> omega

private theorem profile_sub_succ_eq_sum (j : ℕ) :
    finsum_sigma_of_finite_support h f μ j - finsum_sigma_of_finite_support h f μ (j + 1) =
      ∑ k ∈ Finset.range h, μ k * (if sequence_index f k ≤ j ∧ j < sequence_index f (k + 1) then 1 else 0) := by
  unfold finsum_sigma_of_finite_support
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sub_max_eq_succ_add_indicator (sequence_index f k) (sequence_index f (k + 1)) j]
  push_cast; ring

theorem finsum_succ_sub_eq_mass {i j : ℕ} (hi : i < h) (hj : sequence_index f i ≤ j) (hj' : j < sequence_index f (i + 1)) :
    finsum_sigma_of_finite_support h f μ j - finsum_sigma_of_finite_support h f μ (j + 1) = μ i := by
  rw [profile_sub_succ_eq_sum, Finset.sum_eq_single i]
  · rw [if_pos ⟨hj, hj'⟩, mul_one]
  · intro k _ hki
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · have := sequence_index_monotone (f := f) (show k + 1 ≤ i by omega); omega
    · have := sequence_index_monotone (f := f) (show i + 1 ≤ k by omega); omega
  · intro hi'; exact absurd (Finset.mem_range.2 hi) hi'

theorem finsum_zero_of_index_le {j : ℕ} (hj : sequence_index f h ≤ j) : finsum_sigma_of_finite_support h f μ j = 0 := by
  unfold finsum_sigma_of_finite_support
  refine Finset.sum_eq_zero fun i hi => ?_
  have := sequence_index_monotone (f := f) (show i + 1 ≤ h from Finset.mem_range.1 hi)
  rw [Nat.sub_eq_zero_of_le (le_trans (le_trans this hj) (le_max_left _ _)), Nat.cast_zero, mul_zero]

theorem smul_zero_eq_three : finsum_sigma_of_finite_support h f μ 0 = ∑ i ∈ Finset.range h, (f i : ℝ) * μ i := by
  unfold finsum_sigma_of_finite_support
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [max_eq_right (Nat.zero_le _), sequence_index_succ, Nat.add_sub_cancel_left]
  ring

theorem finite_support_sigma_sum_nonneg (hμ : ∀ i < h, 0 ≤ μ i) (j : ℕ) : 0 ≤ finsum_sigma_of_finite_support h f μ j := Finset.sum_nonneg fun i hi => mul_nonneg (hμ i (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)

theorem antitone_weighted_finsum (hμ : ∀ i < h, 0 ≤ μ i) : Antitone (finsum_sigma_of_finite_support h f μ) := by
  intro a b hab
  unfold finsum_sigma_of_finite_support
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hμ i (Finset.mem_range.1 hi))
  exact_mod_cast Nat.sub_le_sub_left (max_le_max hab le_rfl) _

theorem finsum_successive_difference_ge (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {j k : ℕ} (hjk : j ≤ k) :
    finsum_sigma_of_finite_support h f μ k - finsum_sigma_of_finite_support h f μ (k + 1) ≤ finsum_sigma_of_finite_support h f μ j - finsum_sigma_of_finite_support h f μ (j + 1) := by
  by_cases hk : sequence_index f h ≤ k
  · rw [finsum_zero_of_index_le hk, finsum_zero_of_index_le (show sequence_index f h ≤ k + 1 by omega), sub_zero]
    exact sub_nonneg.2 (antitone_weighted_finsum hμ (Nat.le_succ j))
  · push_neg at hk
    obtain ⟨b, hb, hb1, hb2⟩ := coordinate_map_expansion hk
    obtain ⟨a, ha, harnack_imaginary_part, polynomial_differentiation⟩ := coordinate_map_expansion (lt_of_le_of_lt hjk hk)
    rw [finsum_succ_sub_eq_mass hb hb1 hb2, finsum_succ_sub_eq_mass ha harnack_imaginary_part polynomial_differentiation]
    apply hanti a b _ hb
    by_contra hc
    have := sequence_index_monotone (f := f) (show b + 1 ≤ a by omega)
    omega

theorem finsum_le_index_mul_initial (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i) (j : ℕ) :
    finsum_sigma_of_finite_support h f μ j ≤ (sequence_index f h : ℝ) * μ 0 := by
  calc finsum_sigma_of_finite_support h f μ j ≤ finsum_sigma_of_finite_support h f μ 0 := antitone_weighted_finsum hμ (Nat.zero_le j)
    _ = ∑ i ∈ Finset.range h, (f i : ℝ) * μ i := smul_zero_eq_three
    _ ≤ ∑ i ∈ Finset.range h, (f i : ℝ) * μ 0 :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hanti 0 i (Nat.zero_le i) (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)
    _ = (sequence_index f h : ℝ) * μ 0 := by unfold sequence_index; rw [Nat.cast_sum, Finset.sum_mul]

theorem finsum_sigma_interval_formula {i j : ℕ} (hi : i < h) (hj : sequence_index f i ≤ j) (hj' : j ≤ sequence_index f (i + 1)) :
    finsum_sigma_of_finite_support h f μ j = indexed_level_weight h f μ i - (j : ℝ) * μ i := by
  have key : ∀ d j, j + d = sequence_index f (i + 1) → sequence_index f i ≤ j →
      finsum_sigma_of_finite_support h f μ j = finsum_sigma_of_finite_support h f μ (sequence_index f (i + 1)) + (d : ℝ) * μ i := by
    intro d; induction d with
    | zero => intro j hj _; rw [← hj]; simp
    | succ d ih =>
      intro j hj hj0
      have hs := finsum_succ_sub_eq_mass (μ := μ) hi hj0 (show j < sequence_index f (i + 1) by omega)
      have h1 := ih (j + 1) (by omega) (by omega)
      have h2 : finsum_sigma_of_finite_support h f μ j = finsum_sigma_of_finite_support h f μ (j + 1) + μ i := by linarith
      rw [h2, h1]
      push_cast
      ring
  rw [key (sequence_index f (i + 1) - j) j (by omega) hj]
  unfold indexed_level_weight; rw [Nat.cast_sub hj']; ring

private theorem profile_difference_le_slope (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i j : ℕ} (hi : i < h) (hj : sequence_index f (i + 1) ≤ j) :
    finsum_sigma_of_finite_support h f μ j - finsum_sigma_of_finite_support h f μ (j + 1) ≤ μ i := by
  by_cases h_loc_23651 : sequence_index f h ≤ j
  · rw [finsum_zero_of_index_le h_loc_23651, finsum_zero_of_index_le (show sequence_index f h ≤ j + 1 by omega), sub_zero]
    exact hμ i hi
  · push_neg at h_loc_23651
    obtain ⟨k, hk, h1, h2⟩ := coordinate_map_expansion h_loc_23651
    rw [finsum_succ_sub_eq_mass hk h1 h2]
    apply hanti i k _ hk
    by_contra hc
    have := sequence_index_monotone (f := f) (show k + 1 ≤ i + 1 by omega)
    omega

private theorem slope_le_profile_difference (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i j : ℕ} (hi : i < h) (hj : j < sequence_index f i) :
    μ i ≤ finsum_sigma_of_finite_support h f μ j - finsum_sigma_of_finite_support h f μ (j + 1) := by
  obtain ⟨k, hk, h1, h2⟩ := coordinate_map_expansion (lt_of_lt_of_le hj (sequence_index_monotone (f := f) hi.le))
  rw [finsum_succ_sub_eq_mass hk h1 h2]
  apply hanti k i _ hi
  by_contra hc
  have := sequence_index_monotone (f := f) (show i ≤ k by omega)
  omega

theorem affine_minorant_le_profile (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i : ℕ} (hi : i < h) (j : ℕ) : indexed_level_weight h f μ i - (j : ℝ) * μ i ≤ finsum_sigma_of_finite_support h f μ j := by
  have height_linear_forms_le : ∀ d, indexed_level_weight h f μ i - ((sequence_index f (i + 1) + d : ℕ) : ℝ) * μ i ≤
      finsum_sigma_of_finite_support h f μ (sequence_index f (i + 1) + d) := by
    intro d; induction d with
    | zero =>
      simp only [add_zero]; exact (finsum_sigma_interval_formula hi (sequence_index_monotone (Nat.le_succ i)) le_rfl).ge
    | succ d ih =>
      have hs := profile_difference_le_slope hμ hanti hi (show sequence_index f (i + 1) ≤ sequence_index f (i + 1) + d by omega)
      rw [← add_assoc]
      push_cast at ih hs ⊢
      linarith
  have h_loc_3218 : ∀ d, d ≤ sequence_index f i → indexed_level_weight h f μ i - ((sequence_index f i - d : ℕ) : ℝ) * μ i ≤
      finsum_sigma_of_finite_support h f μ (sequence_index f i - d) := by
    intro d; induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]; exact (finsum_sigma_interval_formula hi le_rfl (sequence_index_monotone (Nat.le_succ i))).ge
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hs := slope_le_profile_difference hanti hi (show sequence_index f i - (d + 1) < sequence_index f i by omega)
      rw [show sequence_index f i - (d + 1) + 1 = sequence_index f i - d by omega] at hs
      rw [Nat.cast_sub (by omega : d ≤ sequence_index f i)] at ih'
      rw [Nat.cast_sub hd]
      push_cast at ih' ⊢
      linarith
  rcases le_total j (sequence_index f i) with hj | hj
  · have := h_loc_3218 (sequence_index f i - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj] at this
  · by_cases hj2 : j ≤ sequence_index f (i + 1)
    · exact (finsum_sigma_interval_formula hi hj hj2).ge
    · have := height_linear_forms_le (j - sequence_index f (i + 1))
      rwa [show sequence_index f (i + 1) + (j - sequence_index f (i + 1)) = j by omega] at this

theorem tangent_le_profile (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i : ℕ} (hi : i < h) (j : ℕ) : tangent_1 h f μ i j ≤ finsum_sigma_of_finite_support h f μ j := by
  unfold tangent_1
  exact max_le (finite_support_sigma_sum_nonneg hμ j) (affine_minorant_le_profile hμ hanti hi j)

theorem tangent_nonneg (i j : ℕ) : 0 ≤ tangent_1 h f μ i j := by unfold tangent_1; exact le_max_left _ _

theorem tangent_eq_affine (hμ : ∀ i < h, 0 ≤ μ i) {i j : ℕ} (hi : i < h) (hj : j < f i) :
    tangent_1 h f μ i j = indexed_level_weight h f μ i - (j : ℝ) * μ i := by
  unfold tangent_1
  apply max_eq_right
  have h1 : (j : ℝ) ≤ sequence_index f (i + 1) := by exact_mod_cast (show j ≤ sequence_index f (i + 1) by rw [sequence_index_succ]; omega)
  have h2 := mul_le_mul_of_nonneg_right h1 (hμ i hi)
  have h3 := finite_support_sigma_sum_nonneg (f := f) hμ (sequence_index f (i + 1))
  unfold indexed_level_weight
  linarith

theorem tangent_antitone {i : ℕ} (h_loc_12518 : 0 ≤ μ i) : Antitone (tangent_1 h f μ i) := by
  intro a b hab
  unfold tangent_1
  apply max_le_max le_rfl
  have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h2 := mul_le_mul_of_nonneg_right h1 h_loc_12518
  linarith

theorem tangent_sub_bounds {i : ℕ} (h_loc_12518 : 0 ≤ μ i) (j : ℕ) :
    0 ≤ tangent_1 h f μ i j - tangent_1 h f μ i (j + 1) ∧
      tangent_1 h f μ i j - tangent_1 h f μ i (j + 1) ≤ μ i := by
  have e : tangent_1 h f μ i (j + 1) = max 0 ((indexed_level_weight h f μ i - (j : ℝ) * μ i) - μ i) := by
    unfold tangent_1; congr 1; push_cast; ring
  rw [e]
  unfold tangent_1
  exact ExtendedRiemannHypothesis_1.Local_1.FiniteRealSums_3.exists_extension_covering_point h_loc_12518

theorem tangent_sub_eq_or_next_zero {i : ℕ} (h_loc_12518 : 0 ≤ μ i) (j : ℕ) :
    tangent_1 h f μ i j - tangent_1 h f μ i (j + 1) = μ i ∨ tangent_1 h f μ i (j + 1) = 0 := by
  have e : tangent_1 h f μ i (j + 1) = max 0 ((indexed_level_weight h f μ i - (j : ℝ) * μ i) - μ i) := by
    unfold tangent_1; congr 1; push_cast; ring
  rw [e]
  unfold tangent_1
  exact ExtendedRiemannHypothesis_1.Local_1.FiniteRealSums_3.positive_part_sub_dichotomy h_loc_12518

theorem sum_tangent_eq_sub_choose (hμ : ∀ i < h, 0 ≤ μ i) {i : ℕ} (hi : i < h) :
    ∑ j ∈ Finset.range (f i), tangent_1 h f μ i j =
      (f i : ℝ) * indexed_level_weight h f μ i - μ i * ((f i).choose 2 : ℝ) := by
  have e : ∀ j ∈ Finset.range (f i), tangent_1 h f μ i j = indexed_level_weight h f μ i - (j : ℝ) * μ i :=
    fun j hj => tangent_eq_affine hμ hi (Finset.mem_range.1 hj)
  rw [Finset.sum_congr rfl e,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
    ExtendedRiemannHypothesis_1.Local_1.FiniteRealSums_3.sum_range_cast_eq_choose_two]
  ring

theorem sum_profile_block_eq_add_choose {i : ℕ} (hi : i < h) :
    ∑ j ∈ Finset.Ico (sequence_index f i) (sequence_index f (i + 1)), finsum_sigma_of_finite_support h f μ j =
      (f i : ℝ) * finsum_sigma_of_finite_support h f μ (sequence_index f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ) := by
  have hc := sequence_index_succ (f := f) i
  rw [Finset.sum_Ico_eq_sum_range, show sequence_index f (i + 1) - sequence_index f i = f i by omega]
  have e : ∀ k ∈ Finset.range (f i), finsum_sigma_of_finite_support h f μ (sequence_index f i + k) =
      finsum_sigma_of_finite_support h f μ (sequence_index f (i + 1)) + ((f i : ℝ) * μ i - (k : ℝ) * μ i) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [finsum_sigma_interval_formula (j := sequence_index f i + k) hi (by omega) (by omega)]
    unfold indexed_level_weight
    rw [hc]
    push_cast; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.sum_mul, ExtendedRiemannHypothesis_1.Local_1.FiniteRealSums_3.sum_range_cast_eq_choose_two,
    Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
  push_cast; ring

theorem sum_sigma_1 :
    ∑ j ∈ Finset.range (sequence_index f h), finsum_sigma_of_finite_support h f μ j =
      ∑ i ∈ Finset.range h,
        ((f i : ℝ) * finsum_sigma_of_finite_support h f μ (sequence_index f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ)) := by
  have key : ∀ n ≤ h, ∑ j ∈ Finset.range (sequence_index f n), finsum_sigma_of_finite_support h f μ j =
      ∑ i ∈ Finset.range n,
        ((f i : ℝ) * finsum_sigma_of_finite_support h f μ (sequence_index f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ)) := by
    intro n; induction n with
    | zero => intro _; simp [sequence_index]
    | succ n ih =>
      intro hn
      rw [← Finset.sum_range_add_sum_Ico _ (sequence_index_monotone (f := f) (Nat.le_succ n)), ih (by omega),
        sum_profile_block_eq_add_choose (i := n) (by omega), Finset.sum_range_succ]
  exact key h le_rfl

theorem finsum_eq_weighted_index_sum (hμ : ∀ i < h, 0 ≤ μ i) :
    ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range (f i), tangent_1 h f μ i j -
        ∑ j ∈ Finset.range (sequence_index f h), finsum_sigma_of_finite_support h f μ j =
      ∑ i ∈ Finset.range h, (f i : ℝ) * μ i * (sequence_index f i : ℝ) := by
  rw [sum_sigma_1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_tangent_eq_sub_choose hμ (Finset.mem_range.1 hi)]
  unfold indexed_level_weight
  rw [sequence_index_succ, Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
  push_cast; ring

open scoped Classical in
def drop (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  if Int.fract (indexed_level_weight h f μ i / μ i) * μ i < t then Int.fract (indexed_level_weight h f μ i / μ i) * μ i else 0

def interval_pair_weight (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (t : ℝ) (i j : ℕ) : ℝ :=
  max 0 (indexed_level_weight h f μ i - (j : ℝ) * μ i - drop h f μ t i)

private theorem drop_nonneg {t : ℝ} {i : ℕ} (h_loc_12518 : 0 ≤ μ i) : 0 ≤ drop h f μ t i := by
  unfold drop
  split_ifs
  · exact mul_nonneg (Int.fract_nonneg _) h_loc_12518
  · exact le_rfl

private theorem drop_lt_threshold {t : ℝ} (ht : 0 < t) (i : ℕ) : drop h f μ t i < t := by
  unfold drop
  split_ifs with hc
  · exact hc
  · exact ht

theorem rounded_tangent_le {t : ℝ} {i : ℕ} (h_loc_12518 : 0 ≤ μ i) (j : ℕ) :
    interval_pair_weight h f μ t i j ≤ tangent_1 h f μ i j := by
  unfold interval_pair_weight tangent_1
  have := drop_nonneg (h := h) (f := f) (t := t) h_loc_12518
  exact max_le_max le_rfl (by linarith)

theorem tangent_sub_lt_rounded {t : ℝ} (ht : 0 < t) {i : ℕ} (h_loc_12518 : 0 ≤ μ i) (j : ℕ) :
    tangent_1 h f μ i j - t < interval_pair_weight h f μ t i j := by
  unfold interval_pair_weight tangent_1
  have hd := drop_lt_threshold (h := h) (f := f) (μ := μ) ht i
  rcases le_total 0 (indexed_level_weight h f μ i - (j : ℝ) * μ i) with hx | hx
  · rw [max_eq_right hx]
    have := le_max_right 0 (indexed_level_weight h f μ i - (j : ℝ) * μ i - drop h f μ t i)
    linarith
  · rw [max_eq_left hx]
    have := le_max_left 0 (indexed_level_weight h f μ i - (j : ℝ) * μ i - drop h f μ t i)
    linarith

theorem rounded_tangent_step_cases (hμ : ∀ i < h, 0 ≤ μ i) {t : ℝ} (ht : 0 < t) {i : ℕ} (hi : i < h)
    (htμ : t ≤ μ i) (j : ℕ) :
    interval_pair_weight h f μ t i j - interval_pair_weight h f μ t i (j + 1) = 0 ∨
      (t ≤ interval_pair_weight h f μ t i j - interval_pair_weight h f μ t i (j + 1) ∧
        interval_pair_weight h f μ t i j - interval_pair_weight h f μ t i (j + 1) ≤ μ i) := by
  have level_ne_one : interval_pair_weight h f μ t i (j + 1) =
      max 0 (indexed_level_weight h f μ i - (j : ℝ) * μ i - drop h f μ t i - μ i) := by
    unfold interval_pair_weight; congr 1; push_cast; ring
  rw [level_ne_one]
  exact ExtendedRiemannHypothesis_1.Local_1.FiniteRealSums_3.shifted_positive_part_step_cases ht htμ j _ rfl

theorem sum_tangent_sub_le {t : ℝ} (ht : 0 < t) {i : ℕ} (h_loc_12518 : 0 ≤ μ i) :
    ∑ j ∈ Finset.range (f i), tangent_1 h f μ i j - (f i : ℝ) * t ≤
      ∑ j ∈ Finset.range (f i), interval_pair_weight h f μ t i j := by
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (f i)) =>
    (tangent_sub_lt_rounded (h := h) (f := f) (μ := μ) ht h_loc_12518 j).le
  rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this

end ExtendedRiemannHypothesis_1.Local_1.finite_norm_estimate

