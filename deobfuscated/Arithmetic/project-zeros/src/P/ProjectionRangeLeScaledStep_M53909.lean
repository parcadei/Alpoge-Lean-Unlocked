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
  rw [prime_degree_bounds_map_cast_int_matrix]; refine inf_le_left.trans ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Mri_100.zero_step]
  · rw [Mri_100.smul_step_bounds (by exact_mod_cast hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (by exact_mod_cast hn)]

theorem projection_vanishes_above_scaled_weight (ske_100 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.transform_submodule (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).transform_submodule (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul] at hb
    simp [Mri_100.zero_step, not_le.2 hb, int_102.Sub.transform_submodule_bot]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hle : ((n : ℝ≥0) • c.z).step b ≤ c.z.step (m + 1 : ℤ) := by
    rw [Mri_100.smul_step_bounds (by exact_mod_cast hn), NNReal.coe_natCast, c.int.1]
    exact c.z.anti (Int.cast_le.2 (Int.lt_ceil.2 ((lt_div_iff₀ hn').2 (by linarith))))
  refine le_bot_iff.1 ((Sub.transform_submodule_galois_connection _).le_iff_le.2 (hle.trans ?_))
  rw [steps]; refine iSup₂_le fun i hi => (Sub.transform_submodule_galois_connection _).le_iff_le.1 ?_
  rw [← Sub.transform_submodule_mul, ske_100 m i (by omega), Sub.transform_zero]

theorem step_transform_comparison (ske_100 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.transform_submodule (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).transform_submodule (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  refine (Sub.transform_submodule_one _).symm.le.trans (total ▸ transform_sum_le fun m _ => ?_)
  by_cases hm : (n : ℝ) * m < b
  · exact ((Sub.transform_submodule_galois_connection _).monotone_l inf_le_right).trans
      ((projection_vanishes_above_scaled_weight ske_100 steps n hm).le.trans bot_le)
  · exact ((Sub.transform_submodule_galois_connection _).monotone_l inf_le_left).trans ((h m a).trans (y.anti (by linarith)))

theorem scaled_step_le_convolution (prime_degree_bounds_map_cast_int_matrix : ∀ m, Sub.transform_submodule (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).transform_submodule (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.represents_ultralimit_scalar_action (n * m : ℤ)).step a).transform_submodule (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  rw [Mri_100.shift_step]
  refine (le_inf (keep _ m) (((Sub.transform_submodule_galois_connection _).monotone_l le_top).trans (projection_range_le_scaled_step prime_degree_bounds_map_cast_int_matrix n m))).trans ?_
  convert Mri_100.inf_step_le_sum_step_1 x _ (a - ((n * m : ℤ) : ℝ)) (n * m) using 2; push_cast; ring
end Cells
end PolynomialMatrix_10
end weighted_atlas_transform
end Ari_102
