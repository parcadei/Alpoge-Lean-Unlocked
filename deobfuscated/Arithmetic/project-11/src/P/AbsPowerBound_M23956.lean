import P.AbsEntryListProdLe_M06879
import P.ExistsRelationWithNonzeroConstant_M11504
import P.ExistsUniformAdjointResidualBound_M84161
import P.NormalizedMomentSumBound_M22662

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws

structure PrimeSumParameters_2 (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  derivation_bound_of_gauss_valuation : Real.log J ≤ t
  twenty_le_index : 20 ≤ J
  twenty_le_base : 20 ≤ b
  parameter_bounds_1 : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  pow_le_budget : t ^ C ≤ J
  scale_pow_le_3 : t ^ (10 * (b + 30)) ≤ J

structure SubspaceScaleData {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n : ℕ) where
  index_2 : ℕ
  prime_index : ℕ
  combined_degree_bound_4 : ℝ
  scale : ℝ
  uniform_box_bounds_1 : d.UniformBoxBounds combined_degree_bound_4
  fil_101 : PrimeSumParameters_2 n index_2 prime_index combined_degree_bound_4 scale (Real.log scale)
  exists_nonsingular_derivative_matrix : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n
  weight_eq : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n
  residue_weight_bounds_2 : PrimeSumParameters_1 d index_2 prime_index scale
    (finite_evaluation_bound (1 / 2) (weight_pairing_of_twisted_conjugacy scale) (Real.log scale ^ index_2)) exists_nonsingular_derivative_matrix
  extend_valuation_transfer : ∀ P : Nat.Primes, scale ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * scale ^ 10 →
    Pri_101.PrimeResidues_6.IndependentSumNormalForm (weight_pairing_of_twisted_conjugacy scale)
      (finite_evaluation_bound (1 / 2) (weight_pairing_of_twisted_conjugacy scale) (Real.log scale ^ index_2))
      (scale_index_1 index_2 scale) (weight_eq P) (exists_nonsingular_derivative_matrix P)

namespace SubspaceScaleData
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ}

def prime_family_weight_1 (W : SubspaceScaleData d n) : ℝ := Real.log W.scale

def prime_window_values (W : SubspaceScaleData d n) : Finset ℝ :=
  finite_evaluation_bound (1 / 2) (weight_pairing_of_twisted_conjugacy W.scale) (Real.log W.scale ^ W.index_2)

end SubspaceScaleData

def prime_sum_constant_4 : ℝ := 10 ^ 30

def subspace_scale_filter {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n : ℕ) : Filter (SubspaceScaleData d n) :=
  Filter.principal {W | prime_sum_constant_4 ≤ W.prime_family_weight_1}

class AbsPowerBound (Q x : ℝ) (w : outParam ℤ) : Prop where
  abs_le : |x| ≤ Q ^ w

def prime_window_1 (J : ℝ) : Finset Nat.Primes :=
  ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

namespace SubspaceScaleData
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : SubspaceScaleData d n)

def characteristic_vector : ℕ := ⌊W.prime_family_weight_1 ^ (W.index_2 + 5)⌋₊

def finite_prime_scale : ℝ := 3 / √W.prime_family_weight_1

def prime_sum_constant_1 : ℝ :=
  2 * W.prime_family_weight_1 ^ 2 * (W.prime_family_weight_1 ^ (W.index_2 + W.prime_index) +
    2 * W.combined_degree_bound_4 * W.prime_family_weight_1 ^ (2 * W.index_2 + 10))

def prime_quadratic_power_scale : ℝ := 2 * W.prime_family_weight_1 ^ 2 * (3 + 2 * W.prime_family_weight_1 ^ (W.index_2 - 5))

def prime_scale : ℝ := √(2 * n) * weight_pairing_of_twisted_conjugacy W.scale * (scale_index_1 W.index_2 W.scale : ℝ)

def prime_sum_term (k : ℕ) (s : ℝ) : ℝ := weight_pairing_of_twisted_conjugacy W.scale * (n * exists_integral_lift_of_integer W.scale W.prime_window_values) +
  2 * n * k * (2 + 2 * n + n * s) * (W.prime_window_values.card + 1) ^ 2 *
    (scale_index_1 W.index_2 W.scale : ℝ) ^ 2 / ⌈W.scale ^ 10⌉₊

end SubspaceScaleData

end ExplicitBounds_1
