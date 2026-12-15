module
public import P.LocalComponentLifting_M51577
public import Mathlib.Analysis.Complex.ExponentialBounds

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem log_le_three_quarters_sqrt {S : ℝ} (hS : 100 ≤ S) : Real.log S ≤ 3 / 4 * Real.sqrt S := by
  have hS0 : 0 < S := by linarith
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0.le
  have hx : 0 ≤ 3 / 4 * Real.sqrt S := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hx 4
  rw [Real.log_le_iff_le_exp hS0]
  refine le_trans ?_ h1
  have h4 : (3 / 4 * Real.sqrt S) ^ 4 = 81 / 256 * S ^ 2 := by
    rw [mul_pow, show Real.sqrt S ^ 4 = (Real.sqrt S ^ 2) ^ 2 by ring, hsq]; norm_num
  have h_loc_19667 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4, h_loc_19667, le_div_iff₀ (by norm_num)]
  nlinarith

theorem ten_le_sqrt {S : ℝ} (hS : 100 ≤ S) : 10 ≤ Real.sqrt S := by
  rw [show (10 : ℝ) = Real.sqrt 100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt hS

theorem log_product_sqrt_bounds {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν) (h_loc_12526 : ν ≤ S ^ 2) :
    1 ≤ 1 + Real.log (ν * S) ∧ 1 + Real.log (ν * S) ≤ 47 / 20 * Real.sqrt S := by
  have hS0 : 0 < S := by linarith
  have h_lt_1264 : 0 < ν * S := by positivity
  have h1 : 1 ≤ ν * S := by nlinarith
  refine ⟨by linarith [Real.log_nonneg h1], ?_⟩
  have h3 : Real.log (ν * S) ≤ Real.log (S ^ 3) :=
    Real.log_le_log h_lt_1264 (by nlinarith)
  rw [Real.log_pow] at h3
  have := log_le_three_quarters_sqrt hS
  have := ten_le_sqrt hS
  push_cast at h3
  nlinarith

theorem sqrt_log_le_cubic_sub {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν) (h_loc_12526 : ν ≤ S ^ 2) :
    20 * ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 3 - 2 * S ^ 2 := by
  obtain ⟨coefficient_norm_4, hL⟩ := log_product_sqrt_bounds hS hν h_loc_12526
  have hs := ten_le_sqrt hS
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt (by linarith)
  have hu : 0 ≤ Real.sqrt S - 10 := by linarith
  have hc0 : 0 ≤ Real.sqrt S ^ 2 / 20 - 1 / 10 := by nlinarith
  have hLc : 1 + Real.log (ν * S) ≤ (Real.sqrt S ^ 2 / 20 - 1 / 10) ^ 2 := by
    nlinarith [mul_nonneg hu hu, mul_nonneg (mul_nonneg hu hu) hu,
      mul_nonneg (mul_nonneg hu hu) (mul_nonneg hu hu)]
  have ht : Real.sqrt (1 + Real.log (ν * S)) ≤ S / 20 - 1 / 10 := by
    calc Real.sqrt (1 + Real.log (ν * S)) ≤ Real.sqrt ((Real.sqrt S ^ 2 / 20 - 1 / 10) ^ 2) :=
          Real.sqrt_le_sqrt hLc
      _ = Real.sqrt S ^ 2 / 20 - 1 / 10 := Real.sqrt_sq hc0
      _ = S / 20 - 1 / 10 := by rw [hsq]
  have exc_101 : 0 ≤ Real.sqrt (1 + Real.log (ν * S)) := Real.sqrt_nonneg _
  have h1 : ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 2 * Real.sqrt (1 + Real.log (ν * S)) :=
    mul_le_mul_of_nonneg_right h_loc_12526 exc_101
  have h2 : S ^ 2 * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 2 * (S / 20 - 1 / 10) :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  nlinarith

theorem quartic_le_hundred_pow {y : ℝ} (hy : 1 ≤ y) {k : ℕ} (hk : 1 + Real.log y ≤ k) : 100 * y ^ 4 ≤ (100 : ℝ) ^ k := by
  have hy0 : 0 < y := by linarith
  have submodule_criterion_eq : Real.exp 4 ≤ 100 := by
    have h := Real.exp_one_lt_d9
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    calc Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := by gcongr
      _ ≤ 100 := by norm_num
  have val_151 : 1 ≤ k := by
    have := Real.log_nonneg hy
    exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : Real.log y ≤ m := by push_cast at hk; linarith
  have h_le_1393 : y ^ 4 = Real.exp (4 * Real.log y) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hy0]
  have h1 : Real.exp (4 * Real.log y) ≤ Real.exp (4 * m) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (4 * m) = Real.exp 4 ^ m := by rw [mul_comm, Real.exp_nat_mul]
  have h3 : Real.exp 4 ^ m ≤ (100 : ℝ) ^ m := by gcongr
  rw [pow_succ (100 : ℝ) m, h_le_1393]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 100 by norm_num) m]

theorem gaussian_tail_scale_bound {L : Type} [CompleteValuedLattice L] {x : Mri_100 L} (hx : filtration_integrability_condition x) {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν)
    (h_loc_12526 : ν ≤ S ^ 2) (hn : isi_100 x ≤ ν) :
    dist x (x.prime_weight_bound_of_uniform_estimate (20 * ν * Real.sqrt (1 + Real.log (ν * S))).toNNReal) ≤ 1 / (3 * S) := by
  obtain ⟨coefficient_norm_4, hL⟩ := log_product_sqrt_bounds hS hν h_loc_12526
  have hs := ten_le_sqrt hS
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt (by linarith)
  have hS0 : 0 < S := by linarith
  have hy1 : 1 ≤ ν * S := by nlinarith
  obtain ⟨k, val_151, h_le_3510, h_arg_2711⟩ : ∃ k : ℕ, 1 ≤ k ∧ 1 + Real.log (ν * S) ≤ k ∧ (k : ℝ) ≤ 1 + Real.log (ν * S) + 1 :=
    ⟨⌈1 + Real.log (ν * S)⌉₊, Nat.one_le_iff_ne_zero.2 (by intro h; rw [Nat.ceil_eq_zero] at h; linarith),
      Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le⟩
  have hyk := quartic_le_hundred_pow hy1 h_le_3510
  generalize h_loc_21268 : 1 + Real.log (ν * S) = Λ at coefficient_norm_4 hL h_le_3510 h_arg_2711 ⊢
  have h_loc_18440 : Real.sqrt Λ ^ 2 = Λ := Real.sq_sqrt (by linarith)
  have h_le_2284 : 1 ≤ Real.sqrt Λ := by have := Real.sqrt_le_sqrt coefficient_norm_4; rwa [Real.sqrt_one] at this
  have ha0 : 0 < 20 * ν * Real.sqrt Λ := by positivity
  have polynomial_differentiation : (20 * ν * Real.sqrt Λ) ^ 2 = 400 * ν ^ 2 * Λ := by rw [mul_pow, mul_pow, h_loc_18440]; ring
  generalize ha : 20 * ν * Real.sqrt Λ = a at ha0 polynomial_differentiation ⊢
  have idempotent_1 : ((a.toNNReal : ℝ≥0) : ℝ) = a := Real.coe_toNNReal _ ha0.le
  have h_lt_942 : 0 < a.toNNReal := Real.toNNReal_pos.2 ha0
  have h := hx.dist_sq_approx_le_pow hn h_lt_942 val_151
  rw [idempotent_1] at h
  have hq : 2 * k * ν ^ 2 / a ^ 2 ≤ 1 / 100 := by
    rw [polynomial_differentiation, div_le_iff₀ (by positivity)]; nlinarith
  have tan_101 : 0 ≤ 2 * k * ν ^ 2 / a ^ 2 := by positivity
  have hr : a ^ 2 * (2 * k * ν ^ 2 / a ^ 2) ^ k ≤ a ^ 2 * (1 / 100) ^ k := by gcongr
  have hrk : (1 / 100 : ℝ) ^ k * (100 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hr0 : 0 ≤ (1 / 100 : ℝ) ^ k := by positivity
  have e1 : (1 / 100 : ℝ) ^ k * (100 * (ν * S) ^ 4) ≤ 1 := by
    calc (1 / 100 : ℝ) ^ k * (100 * (ν * S) ^ 4) ≤ (1 / 100 : ℝ) ^ k * (100 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hyk hr0
      _ = 1 := hrk
  have e2 : 36 * Λ ≤ ν ^ 2 * S ^ 2 := by
    have h_loc_21707 : 36 * Λ ≤ 85 * Real.sqrt S := by linarith
    have h_le_7763 : 85 * Real.sqrt S ≤ S ^ 2 := by nlinarith
    have h_le_6071 : 1 ≤ ν ^ 2 := by nlinarith
    have : S ^ 2 ≤ ν ^ 2 * S ^ 2 := le_mul_of_one_le_left (by positivity) h_le_6071
    linarith
  have hlo_102 : a ^ 2 * (1 / 100) ^ k * (9 * S ^ 2) ≤ 1 := by
    rw [polynomial_differentiation]
    calc 400 * ν ^ 2 * Λ * (1 / 100 : ℝ) ^ k * (9 * S ^ 2)
        = (100 * (1 / 100 : ℝ) ^ k * ν ^ 2 * S ^ 2) * (36 * Λ) := by ring
      _ ≤ (100 * (1 / 100 : ℝ) ^ k * ν ^ 2 * S ^ 2) * (ν ^ 2 * S ^ 2) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = (1 / 100 : ℝ) ^ k * (100 * (ν * S) ^ 4) := by ring
      _ ≤ 1 := e1
  have analytic_norm_bound_eq : dist x (x.prime_weight_bound_of_uniform_estimate a.toNNReal) ^ 2 * (9 * S ^ 2) ≤ 1 := by
    have h_loc_102 : (0 : ℝ) ≤ 9 * S ^ 2 := by positivity
    calc dist x (x.prime_weight_bound_of_uniform_estimate a.toNNReal) ^ 2 * (9 * S ^ 2) ≤ a ^ 2 * (1 / 100) ^ k * (9 * S ^ 2) :=
          mul_le_mul_of_nonneg_right (h.trans hr) h_loc_102
      _ ≤ 1 := hlo_102
  have hfin : dist x (x.prime_weight_bound_of_uniform_estimate a.toNNReal) ^ 2 ≤ (1 / (3 * S)) ^ 2 := by
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    nlinarith
  have hc : 0 ≤ 1 / (3 * S) := by positivity
  calc dist x (x.prime_weight_bound_of_uniform_estimate a.toNNReal) = Real.sqrt (dist x (x.prime_weight_bound_of_uniform_estimate a.toNNReal) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt ((1 / (3 * S)) ^ 2) := Real.sqrt_le_sqrt hfin
    _ = 1 / (3 * S) := Real.sqrt_sq hc

end com_125
