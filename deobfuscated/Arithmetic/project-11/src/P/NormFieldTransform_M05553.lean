import P.HeightSquareAndProduct_M70007
import P.FiniteValuationNeOne_M68527
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldIdeals_2

open NumberField Module

section Complex

private theorem norm_field_transform (z : ℂ) : ‖field_transform z‖ = 4 * ‖z‖ / ‖1 + z‖ ^ 2 := by
  simp [field_transform]

private theorem norm_field_transform_mul_le {z : ℂ} (hz : 2 ≤ ‖z‖) : ‖field_transform z‖ * ‖z‖ ≤ 16 := by
  have h : ‖z‖ ≤ ‖1 + z‖ + 1 := by simpa using norm_sub_le (1 + z) 1
  rw [norm_field_transform, div_mul_eq_mul_div, div_le_iff₀ (by nlinarith)]
  nlinarith

private theorem norm_field_transform_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖field_transform z‖ ≤ 16 * ‖z‖ := by
  have h : 1 ≤ ‖1 + z‖ + ‖z‖ := by simpa using norm_sub_le (1 + z) z
  rw [norm_field_transform, div_le_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg (norm_nonneg z) (mul_nonneg (by linarith : 0 ≤ 2 * ‖1 + z‖ - 1)
    (by linarith : 0 ≤ 2 * ‖1 + z‖ + 1))]

private theorem norm_iterate_transform_mul_le {d : ℕ} {z : ℂ} (hz : 2 * 16 ^ d < ‖z‖) :
    ∀ m < d, ‖field_transform^[m + 1] z‖ * ‖z‖ ≤ 16 ^ (m + 1) := by
  have h_lt_382 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero => intro _; simpa using norm_field_transform_mul_le (by linarith)
  | succ m ih =>
    intro hm
    have h_le_3601 := ih (by omega)
    have ten_101 : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hm
    have h_loc_18716 : ‖field_transform^[m + 1] z‖ ≤ 1 / 2 := by
      by_contra! hc
      nlinarith
    rw [Function.iterate_succ_apply']
    calc ‖field_transform (field_transform^[m + 1] z)‖ * ‖z‖ ≤ 16 * ‖field_transform^[m + 1] z‖ * ‖z‖ := by
          gcongr; exact norm_field_transform_le h_loc_18716
      _ ≤ 16 * 16 ^ (m + 1) := by rw [mul_assoc]; gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

private theorem norm_iterate_after_large_le {d i j : ℕ} {z : ℂ} (hij : i < j) (h_loc_2026 : j ≤ i + d)
    (hi : 2 * 16 ^ d < ‖field_transform^[i] z‖) : ‖field_transform^[j] z‖ ≤ 2 * 16 ^ d := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 + i := ⟨j - i - 1, by omega⟩
  rw [Function.iterate_add_apply]
  have hb := norm_iterate_transform_mul_le hi m (by omega)
  have ten_101 : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_lt_382 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  by_contra! hc
  nlinarith

end Complex

private theorem transform_threshold_le_exp (d : ℕ) :
    (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (16 : ℝ) ≤ Real.exp 1 ^ 3 :=
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  calc (2 : ℝ) * 16 ^ d ≤ Real.exp 1 * (Real.exp 1 ^ 3) ^ d := by
        gcongr; linarith
    _ = Real.exp (3 * d + 1) := by
        rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf

private theorem semiconj_field_transform {K L : Type} [Field K] [Field L] (φ : K →+* L) :
    Function.Semiconj φ field_transform field_transform := fun X => by
  simp [field_transform, map_ofNat]

section Field

variable {F : Type} [Field F]

private theorem place_iterate_transform (w : InfinitePlace F) (k : ℕ) (x : F) :
    w (field_transform^[k] x) = ‖field_transform^[k] (w.embedding x)‖ := by
  rw [← InfinitePlace.norm_embedding_eq, (semiconj_field_transform w.embedding).iterate_right k x]

variable [NumberField F]

private theorem ne_zero_one_neg_one_of_height_ge {X : F} (h : 5 ≤ AbcStatement_1.ht X) :
    X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> unfold AbcStatement_1.ht at h <;>
    norm_num [Height.logHeight₁_neg] at h

private theorem card_infinite_place_le_finrank : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

private theorem exists_bounded_transform_iterate (x : F) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    w (field_transform^[k] x) ≤ 2 * 16 ^ finrank ℚ F := by
  by_contra! h
  choose g hg using fun k : Fin (finrank ℚ F + 1) => h k (Nat.lt_succ_iff.mp k.isLt)
  obtain ⟨i, j, eva_108, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    simpa using Nat.lt_succ_of_le (card_infinite_place_le_finrank (F := F)))
  wlog hij : i < j generalizing i j
  · exact this j i eva_108.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij) eva_108.symm)
  have hi := hg i
  have hj := hg j
  rw [place_iterate_transform] at hi hj
  rw [← heq] at hj
  exact (norm_iterate_after_large_le (Fin.lt_def.mp hij) (by omega) hi).not_gt hj

private theorem iterate_height_radical_gap (x : F) (hx : 5 ≤ AbcStatement_1.ht x) (k : ℕ) :
    AbcStatement_1.ht x ≤ AbcStatement_1.ht (field_transform^[k] x) ∧
      AbcStatement_1.ht (field_transform^[k] x) + 5 ≤ 2 ^ k * (AbcStatement_1.ht x + 5) ∧
      AbcStatement_1.ht x - AbcStatement_1.logarithmicRadical_1 x - 7 * k ≤
        AbcStatement_1.ht (field_transform^[k] x) - AbcStatement_1.logarithmicRadical_1 (field_transform^[k] x) := by
  induction k with
  | zero =>
    dsimp only [Function.iterate_zero, id]
    rw [pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨hle, height_linear_forms_le, weight_difference_bound⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := ne_zero_one_neg_one_of_height_ge (hx.trans hle)
    have hH := field_transform_height_bounds _ hm1
    have hN := field_transform_radical_le _ h0 h1 hm1
    rw [Function.iterate_succ_apply', pow_succ, Nat.cast_succ]
    refine ⟨by linarith [hH.1], by linarith [hH.2], by linarith [hH.1]⟩

end Field

private theorem height_gap_transfer {d k : ℕ} (hk : k ≤ d) {δ h n H N : ℝ} (prime_bound_le : 0 ≤ δ)
    (hh : 5 ≤ h) (hn : n ≤ (1 - δ) * h) (hH : H + 5 ≤ 2 ^ k * (h + 5))
    (weight_difference_bound : h - n - 7 * k ≤ H - N) : δ / 2 ^ (d + 2) * H - (7 * d + 5) ≤ H - N := by
  have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
  have h_loc_4741 : (2 : ℝ) ^ k ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hk
  have h_loc_20960 : H ≤ 2 ^ d * (h + 5) := by
    nlinarith [mul_le_mul_of_nonneg_right h_loc_4741 (by linarith : (0 : ℝ) ≤ h + 5)]
  have hc : δ / 2 ^ (d + 2) * H ≤ δ * (h + 5) / 4 :=
    calc _ ≤ δ / 2 ^ (d + 2) * (2 ^ d * (h + 5)) := by gcongr
      _ = δ * (h + 5) / 4 := by rw [pow_add]; field_simp; ring
  nlinarith [mul_nonneg prime_bound_le (by linarith : 0 ≤ h)]

theorem exists_bounded_place_witness {F : Type} [Field F] [NumberField F] (x : F) (δ : ℝ)
    (prime_bound_le : 0 ≤ δ) (h_arg_11713 : δ ≤ 1) (h_loc_1568 : AbcStatement_1.logarithmicRadical_1 x ≤ (1 - δ) * AbcStatement_1.ht x)
    (hx : 5 ≤ AbcStatement_1.ht x) :
    ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
      AbcStatement_1.ht x ≤ AbcStatement_1.ht X ∧
      δ / 2 ^ (finrank ℚ F + 2) * AbcStatement_1.ht X - (7 * finrank ℚ F + 5) ≤
        AbcStatement_1.ht X - AbcStatement_1.logarithmicRadical_1 X := by
  obtain ⟨k, hk, hw⟩ := exists_bounded_transform_iterate x
  obtain ⟨hle, height_linear_forms_le, weight_difference_bound⟩ := iterate_height_radical_gap x hx k
  obtain ⟨h0, h1, -⟩ := ne_zero_one_neg_one_of_height_ge (hx.trans hle)
  exact ⟨field_transform^[k] x, h0, h1, fun w => (hw w).trans (transform_threshold_le_exp _), hle,
    height_gap_transfer hk prime_bound_le hx h_loc_1568 height_linear_forms_le weight_difference_bound⟩

end ExplicitBounds_1.NumberFieldIdeals_2
