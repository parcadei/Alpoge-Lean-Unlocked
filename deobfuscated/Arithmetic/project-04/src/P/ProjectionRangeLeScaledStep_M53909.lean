module

public import P.CoreHypotheses_M23456
public import P.TransformSubmoduleBot_M50951
import P.InfStepLeSumStep_M77897

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone
namespace weighted_atlas_transform
namespace PolynomialMatrix_10
open int_102 int_102.Sub
variable {K : Type} [Field K] {M : Fin_101.{0} K}

section Cells
variable {c : CoreHypotheses M} {π : ℤ → M.toint_102.admissible_endomorphisms}

theorem projection_range_le_scaled_step (prime_degree_bounds_map_cast_int_matrix : ∀ m, Sub.transform_submodule (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) (n : ℕ) (m : ℤ) :
    Sub.transform_submodule (π m) ⊤ ≤ ((n : ℝ≥0) • c.z).step (n * m) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Mri_100.zero_step]
  · rw [prime_degree_bounds_map_cast_int_matrix, Mri_100.smul_step_bounds (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
    exact inf_le_left

theorem projection_vanishes_above_scaled_weight (ske_100 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.transform_submodule (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).transform_submodule (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, MetricCone.zero_smul', Mri_100.zero_eq_mk_zero, Mri_100.const_step_eq_bot_of_lt (by simpa using hb), Sub.transform_submodule_bot]
  · have lt : m < ⌈b / n⌉ := Int.lt_ceil.2 ((lt_div_iff₀' (Nat.cast_pos.2 hn.bot_lt)).2 hb)
    rw [Mri_100.smul_step_bounds (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, c.int.1, steps, Fin_101.transform_i_sup]
    refine iSup_eq_bot.2 fun i => ?_
    rw [Fin_101.transform_i_sup]
    exact iSup_eq_bot.2 fun hi => by rw [← transform_submodule_mul, ske_100 m i (lt.trans_le hi).ne, transform_zero]

theorem step_transform_comparison (ske_100 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.transform_submodule (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).transform_submodule (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  rw [← transform_submodule_one (x.step a ⊓ _), ← total]
  refine transform_sum_le fun m _ => ?_
  rcases le_or_gt b (n * m) with hb | hb
  · exact (transform_submodule_mono _ inf_le_left).trans ((h m a).trans (y.anti (add_le_add_right hb a)))
  · exact (transform_submodule_mono _ inf_le_right).trans ((projection_vanishes_above_scaled_weight ske_100 steps n hb).trans_le bot_le)

theorem scaled_step_le_convolution (prime_degree_bounds_map_cast_int_matrix : ∀ m, Sub.transform_submodule (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).transform_submodule (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.represents_ultralimit_scalar_action (n * m : ℤ)).step a).transform_submodule (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  have box := Mri_100.inf_step_le_sum_step_1 x ((n : ℝ≥0) • c.z) (a - n * m) (n * m)
  rw [sub_add_cancel] at box
  rw [Mri_100.shift_step, Int.cast_mul, Int.cast_natCast]
  exact (le_inf (keep _ m) ((transform_submodule_mono _ le_top).trans (projection_range_le_scaled_step prime_degree_bounds_map_cast_int_matrix n m))).trans box
end Cells

end PolynomialMatrix_10
end weighted_atlas_transform
end Ari_102
