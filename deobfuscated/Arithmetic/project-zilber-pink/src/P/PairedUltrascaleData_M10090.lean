module
public import P.LocalExponentSumSubCorrection_M52190
public import P.IndexedPresentationEstimate_M79081
public import P.ExistsSmallStepParameters_M10694
public import P.LogPowEventuallyLeSelf_M92776
public import P.FiltrationScaleEstimate_M66152

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102

structure PairedUltrascaleData (c c' block_matrix_complexity_bound cH m : ℕ) where
  sc : RationalUltrascale
  sc₁ : RationalUltrascale
  g : FiniteSetWithZeroAndFinset
  L : ℕ
  q₀ : Nat.Primes
  ℓ : ℝ
  b : ℕ
  level_1 : ℕ
  k : ℕ
  T' : ℝ
  n_eq : sc.n = 2 * m
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  exponent_le : c' ≤ m
  two_le_level : 2 ≤ ℓ
  scale_bounds_1 : sc.Y ≤ 4 * sc.lo
  scale_bounds : FiniteMeasureScaleBounds c' sc g
  parameter_eq : Real.log sc.Y ≤ ℓ
  ell_le_m : ℓ ≤ m
  length_pow_le : ℓ ^ c ≤ m
  scale_eq_4 : g.η ≤ ((m : ℝ) ^ c')⁻¹
  logarithmic_bound_2 : (m : ℝ) ^ c' ≤ Real.exp (L * g.η)
  exp_growth_le : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  pow_le_scale : (m : ℝ) ^ c' ≤ sc.T
  scale_product_le_pow : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ k
  mul_log_base_le : k * Real.log q₀ ≤ m * ℓ ^ 2
  indexed_scale_bounds : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ (n + level_1 + b) ∧
    Real.exp (ℓ ^ c) ≤ (q₀ : ℝ) ^ (n + level_1 + b)
  block_scale_bounds : FiniteMeasureScaleBounds block_matrix_complexity_bound sc g
  modulus_le_two_mul_pow : (q₀ : ℝ) ≤ sc.T
  filtration_mono : g.K ≤ 2 * L
  exp_eta_le_discounted_base : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)
  twenty_le_exponent : (g.β * sc.T) ^ block_matrix_complexity_bound ≤ (q₀ : ℝ) ^ b
  scaled_size_le_pow : sc.Y * (g.β * sc.T) ^ block_matrix_complexity_bound ≤ (q₀ : ℝ) ^ level_1
  scale_pow_le_current_index_1 : 2 * m + level_1 + b ≤ k
  mul_log_prime_le_time : k * Real.log q₀ ≤ sc.T
  moment_le_pow : sc.Y ^ (2 * m) * (g.β * sc.T) ^ (block_matrix_complexity_bound * (2 * m + 1)) ≤ (q₀ : ℝ) ^ k
  le_three_mul_of_two_le_genus : (m : ℝ) ^ (c' * block_matrix_complexity_bound) ≤ g.β
  exceptional_generator_bound : 2 * (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * (k * Real.log q₀) +
      (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * ℓ ^ c +
      (m : ℝ) ^ c' * m * (m * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * ℓ ^ c ≤ sc.G
  depth_le : c * (m * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  scale_le_aux : sc.T ≤ T'
  inv_aux_le_error : T'⁻¹ ≤ sc.e
  admissible_aux_scale : AdmissibleScale cH sc g T'
  beta_mul_aux_pow_le : (g.β * T') ^ cH ≤ sc.G
  tau_le_inv_pow : sc.τ ≤ (T' ^ cH)⁻¹
  inv_beta_le_tau : g.β⁻¹ ≤ sc.τ
  modified_scale_product_le_pow : sc.Y ^ (2 * m) * (g.β * T') ^ cH ≤ (q₀ : ℝ) ^ k
  modified_scale_le_pow : sc.Y * (g.β * T') ^ cH ≤ (q₀ : ℝ) ^ level_1
  generated_space_le_of_mem : (Real.exp (L * g.η) * (m : ℝ) ^ 2) ^ 2 ≤ sc.T
  log_modulus_le_2 : Real.log q₀ ≤ L * g.η + 3 / m
  eta_le_inv : g.η ≤ (m : ℝ)⁻¹
  exponent_mul_log_le : ((level_1 + b : ℕ) : ℝ) * Real.log q₀ ≤ ℓ ^ (c + 2)
  log_scale_le_2 : Real.log sc.T ≤ ℓ
  two_le_exp_mul_eta : 2 ≤ Real.exp (L * g.η)
  mul_le_scale : 8 * c * m ≤ sc.T

end com_125
