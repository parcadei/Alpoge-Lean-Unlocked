import P.SiegelFamilyBounds_M63113
import P.AbsPowerBound_M23956
import P.ExistsUniformAdjointResidualBound_M84161
import P.ExistsTensorPowerBoundOfMonotone_M58324
import P.UniformSingleCoordinate_M91281
import P.NormalizedMomentSumBound_M22662
import P.WeightedIrreducibilityBounds_M30832

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

structure PrimeCutoffData {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n : ℕ) where
  combined_degree_bound_4 : ℝ
  uniform_box_bounds_1 : d.UniformBoxBounds combined_degree_bound_4
  finite_place_sum_bound : Finset Nat.Primes
  scale_power_ceiling : ℕ
  log_scale : ℝ
  member_conditions_eq : ∀ P ∈ finite_place_sum_bound, scale_power_ceiling ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ log_scale
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  parameter_nonneg_4 : 0 ≤ κ
  prime_scale : ℝ
  exists_nonsingular_derivative_matrix : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n
  weight_eq : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n
  local_bound : ∀ P ∈ finite_place_sum_bound, IndependentSumAdditivity (exists_nonsingular_derivative_matrix P) κ κ₁ lam
  local_estimate : ∀ P ∈ finite_place_sum_bound, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    siegel_uniformization_1 (fun ω α => E α ω) → exists_nonsingular_derivative_matrix P (fun α ω => β α * E α ω) a = exists_nonsingular_derivative_matrix P E a
  isExact : ∀ P ∈ finite_place_sum_bound, Pri_101.BlockNormalForm (weight_eq P) κ'
  local_bound_1 : ∀ P ∈ finite_place_sum_bound, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    siegel_uniformization_1 (fun ω α => E α ω) → dist (weight_eq P E a) (exists_nonsingular_derivative_matrix P E a) ≤ prime_scale * ∑ q, (a q : ℝ)
  prime_sum_term : ℕ → ℝ → ℝ
  stable_lift_of_fibre_and_high : ∀ P ∈ finite_place_sum_bound, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ scale_power_ceiling → independent_sum_pair_condition (exists_nonsingular_derivative_matrix P) κ α γ a k (prime_sum_term k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  nonneg_of_sq_le : ∀ z ∈ sizes, 0 ≤ z
  characteristic_vector : ℕ
  finite_prime_scale : ℝ
  prime_sum_constant_1 : ℝ
  prime_quadratic_power_scale : ℝ
  weight_eq_inv_scale_pow : ℝ
  lift : ℝ → Fin n → A.M.F
  lift_spec : ∀ z ∈ sizes, ∀ j : Fin n, A.type_a_weight_parity_condition (lift z j) ∧ weighted_atlas_transform.is_bounded_integral_filtration (lift z j) characteristic_vector ∧
    d.D (lift z j) ≤ (1 + finite_prime_scale) * ((j : ℕ) + 1) * κ * z + prime_sum_constant_1 ∧
    ∀ P ∈ finite_place_sum_bound, ∃ E, modular_event_bound ((P : ℕ) ^ n) (fun _ : Unit => PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0) E weight_eq_inv_scale_pow ∧
      dist (A.map_105 P (lift z j)) (exists_nonsingular_derivative_matrix P E (Pi.single ((), j) 1)) ≤ prime_quadratic_power_scale
  unimodular_lift_bound_2 : ℕ
  height_error_term : ℝ
  η : ℝ
  le_floor_1 : 1 ≤ unimodular_lift_bound_2
  inv_sq_pos : 0 < η

namespace PrimeCutoffData
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n)

def ArithmeticComplexityBounds (y : A.M.F) : Prop := A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y S.unimodular_lift_bound_2 ∧ d.D y ≤ S.height_error_term

def residue_scale : ℝ := 4 * (S.height_error_term + S.combined_degree_bound_4 * (S.unimodular_lift_bound_2 : ℝ) ^ 2) / S.η

def residue_constant_2 : ℝ := √(8 * S.unimodular_lift_bound_2 * S.η)

def scaled_sqrt_binary_entropy_with_log_term (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.log_scale))

def prime_interval_estimate (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.finite_place_sum_bound, P ∉ B → q P

end PrimeCutoffData

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ}

structure PrimeWindowBounds (S : PrimeCutoffData d n) (b : ℕ) (J t : ℝ) : Prop where
  prime_card_lower_bound : J ^ 9 / 2 ≤ S.finite_place_sum_bound.card
  membership_witness_eq : ∀ P ∈ S.finite_place_sum_bound, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  scale_power_ceiling : J ^ 10 ≤ S.scale_power_ceiling
  log_scale : S.log_scale = 11 * t
  combined_degree_bound_4 : S.combined_degree_bound_4 ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  int_to_lex_product : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧
    S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  prime_scale : 0 ≤ S.prime_scale ∧ S.prime_scale ≤ √(2 * n) * S.lam / t ^ 2
  prime_sum_term : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J →
    0 ≤ S.prime_sum_term k s ∧ S.prime_sum_term k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  characteristic_vector : (S.characteristic_vector : ℝ) ≤ t ^ (b + 5)
  finite_prime_scale : S.finite_prime_scale = 3 / √(t)
  prime_sum_constant_1 : 0 ≤ S.prime_sum_constant_1 ∧ S.prime_sum_constant_1 ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  prime_quadratic_power_scale : S.prime_quadratic_power_scale ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  weight_eq_inv_scale_pow : 0 ≤ S.weight_eq_inv_scale_pow ∧ S.weight_eq_inv_scale_pow ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  unimodular_lift_bound_2 : S.unimodular_lift_bound_2 = ⌊J ^ (1 / 4 : ℝ)⌋₊
  height_error_term : S.height_error_term = J ^ 3
  η : S.η = J⁻¹ ^ 2

end ExplicitBounds_1
