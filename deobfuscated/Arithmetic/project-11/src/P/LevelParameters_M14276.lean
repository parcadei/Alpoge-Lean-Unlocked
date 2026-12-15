import P.PolynomialAtlasHypotheses_M38138
import P.CompactChartDensityGluing_M24585
import P.LocalPairWeight_M99433
import P.SmoothHomogeneousFamily_M18426

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

structure LevelParameters {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n : ℕ) where
  level : PrimeCutoffData d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  measure_condition_3 : ℝ
  scale_parameter : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ

def induced_residue_map {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → residue_measure) : τ → residue_measure :=
  fun β ω => φ (fun α => Z α ω) β

def weighted_incidence_update {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ)
    (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0

def endpoint_condition {B σ : Type} (top bot : B → σ) : Prop :=
  Function.Injective top ∧ ∀ β β', top β ≠ bot β'

def residue_concentration_condition {A : DenseRationalPlaceSystem} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → residue_measure)
    (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : configuration_permutation_subgroup, residue_family_comparison_1 (permute_configuration_1 g Z) (induced_residue_map φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace LevelParameters
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (K : LevelParameters d n)

def prime_sum_constant : ℝ := K.level.lam

def number_field_rank_parameter (i : ℕ) : ℝ := K.level.lam / (K.Q : ℝ) ^ i

def prime_sum_constant_3 : ℝ := K.J / (K.Q : ℝ) ^ 13

def prime_sum_constant_2 : ℝ := √K.level.κ'

def bounded_field_element (c : ℕ) (y : A.M.F) : Prop :=
  A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y (c * K.ρ) ∧ d.D y ≤ c * K.D₀

def admissible_field_element (y : A.M.F) : Prop := weighted_atlas_transform.is_bounded_integral_filtration y K.ρ₀ ∧ d.D y ≤ K.D₁

def complex_differential_polynomial_condition (y : A.M.F) : Prop :=
  A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀

def weighted_residue_condition_1 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → residue_measure) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.bounded_field_element c y ∧ meromorphic_valuation_condition_2.prime_cutoff_bound K.level Z a y e (i * K.π) (c * K.μ)

def weighted_coordinate_sum {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, number_field_zeta_condition.paired_integrals_eq_diagonal n K.level.κ (fun j => a (α, j)) * z α

structure LargeParameterBounds : Prop where
  hundred_le_Q : 100 ≤ K.Q
  cast_index_pos : 0 < n
  scale_error_le_fourth_pow : n ≤ K.Q
  scale_power_mul_succ_le : (K.Q : ℝ) ^ 60 ≤ K.J
  q_pow_le : (K.Q : ℝ) ^ 60 ≤ K.prime_sum_constant
  int_to_lex_product : K.prime_sum_constant ^ 2 / 3 ≤ K.level.κ ∧ K.level.κ ≤ K.level.κ' ∧
    K.level.κ' ≤ 2 / 5 * K.prime_sum_constant ^ 2
  level_bounds_1 : 0 ≤ K.level.prime_scale ∧ K.level.prime_scale * (K.Q : ℝ) ^ 2 ≤ K.number_field_rank_parameter 60
  trace : K.level.residue_constant_2 ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.level.η ≤ 1 / (K.Q : ℝ) ^ 60
  height_margin_inequality : 2 * K.level.combined_degree_bound_4 * (K.level.unimodular_lift_bound_2 : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.level.unimodular_lift_bound_2 ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.level.height_error_term ∧
      K.J ≤ K.D₀ ∧
    K.prime_sum_constant ≤ K.ρ
  prime_density_constant : 0 ≤ K.level.residue_scale ∧ K.level.residue_scale ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.level.η * K.μ
  log_terms_le_fractional_powers : (K.Q : ℝ) ^ 60 * K.μ < K.level.finite_place_sum_bound.card
  analytic_component_size : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.measure_condition_3) ≤ K.π ∧
    (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.log_scale - K.measure_condition_3) ≤ K.π
  degree_cost_le_iterate : 0 ≤ K.measure_condition_3 ∧ 0 ≤ K.level.log_scale ∧ K.measure_condition_3 + K.level.log_scale ≤ K.J / (K.Q
      : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.measure_condition_3 ≤ K.scale_parameter ∧ K.scale_parameter ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  approximation_mem : K.measure_condition_3 ∈ K.level.sizes ∧
    ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.scale_parameter + i * K.prime_sum_constant_3 ∈ K.level.sizes
  weight_sequence_bounds : ∀ P ∈ K.level.finite_place_sum_bound, K.prime_sum_constant ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def prime_valuation_comparison_condition : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → residue_measure) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
    (∀ α, z α ∈ K.level.sizes ∧ SiegelFamilyBounds (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 →
    ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
    ∃ y, K.admissible_field_element y ∧ K.weighted_residue_condition_1 Z a y (K.number_field_rank_parameter 60) 100 1 ∧
      d.D y ≤ K.weighted_coordinate_sum z a + K.number_field_rank_parameter 60 * K.prime_sum_constant * K.J

structure ResidueCoordinateMinorBounds {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → residue_measure) (z : σ → ℝ)
    (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) : Prop where
  finite_index_condition_3 : modular_profile_condition Z z 0
  exi_138 : ∀ δ, K.measure_condition_3 ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  field_tower_derivation_property_of_uniformity : z γ + K.measure_condition_3 ≤ z α
  dist_segment_le_max : K.admissible_field_element y
  rep : K.weighted_residue_condition_1 Z a y (K.number_field_rank_parameter 60) 100 1
  successive_measure_bounds : weight_vector_condition (fun j => a (α, j)) fun j => a (γ, j)
  sum_le : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28

def finite_prime_refinement_condition : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → residue_measure) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.ResidueCoordinateMinorBounds Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J →
      K.weighted_residue_condition_1 (residue_pair_transform Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.number_field_rank_parameter 60)) 98 2)
          ∧
    K.level.prime_interval_estimate K.μ fun q => ∀ m : ℕ, dist ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.number_field_rank_parameter 60

def finite_prime_valuation_condition : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → residue_measure) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.ResidueCoordinateMinorBounds Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.weighted_residue_condition_1 (residue_pair_transform Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s)
        (K.k * (2 * K.number_field_rank_parameter 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * PrimeIndexedFamilies.local_pair_weight_1 A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤
        K.k * d.D y - d.D (h 0) + K.J

structure LargeParameterHypotheses : Prop where
  large_parameter_bounds : K.LargeParameterBounds
  finite_prime_family_spec : K.prime_valuation_comparison_condition
  prime_set_exp_bound : K.finite_prime_refinement_condition
  prime_family_exp_condition : K.finite_prime_valuation_condition

end LevelParameters

def prime_sum_error (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2

open Classical in
def rational_grid_1 (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image
    fun i : ℕ => prime_sum_error J t Q + i * (J / (Q : ℝ) ^ 13))

def level_parameters_of_cutoff {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) (b : ℕ) (J t : ℝ) (Q : ℕ)
    :
    LevelParameters d n where
  level := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  measure_condition_3 := t ^ 2
  scale_parameter := prime_sum_error J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122

structure PrimeCutoffBounds_1 {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) (b C : ℕ) (J t : ℝ)
    (Q : ℕ) : Prop where
  num : PrimeWindowBounds S b J t
  exi_138 : PrimeSumParameters_2 n b C S.combined_degree_bound_4 J t
  hundred_le_Q : 100 ≤ Q
  cast_index_pos : 0 < n
  scale_error_le_fourth_pow : n ≤ Q
  two_le_order : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = rational_grid_1 J t Q

end ExplicitBounds_1.RationalUltrascale
