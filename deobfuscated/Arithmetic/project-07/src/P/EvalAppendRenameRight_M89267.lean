import P.TrdegOfIndependentCoordinatePolynomial_M46731
import P.IndependentTriple_M91498
import P.ExistsBoundedMetricExtension_M54543
import P.PolynomialAtlasHypotheses_M38138

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm

structure BlockMatrixModel {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n : ℕ) where
  S : ThresholdIndexedPath d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  prime_parameter_2 : ℝ
  relation_scale : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ

def cont_diff_at_complex_linear_apply {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → augmented_index_sum) : τ → augmented_index_sum := fun β ω => φ (fun α => Z α ω) β
def incidence_update {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def FilteredValuationUnit {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'
def orbit_approximation {A : DenseRationalPlaceSystem} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → augmented_index_sum) (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : configuration_permutation_subgroup, uniform_polynomial_criterion (permute_configuration g Z) (cont_diff_at_complex_linear_apply φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace BlockMatrixModel
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (K : BlockMatrixModel d n)
def lam : ℝ := K.S.lam
def eval_append_rename_right (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ'
def sequence_level_condition (c : ℕ) (y : A.M.F) : Prop := A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y (c * K.ρ) ∧ d.D y ≤ c * K.D₀
def is_scale_bounded_sequence (y : A.M.F) : Prop := weighted_atlas_transform.is_bounded_integral_filtration y K.ρ₀ ∧ d.D y ≤ K.D₁
def AdjointInvariantProjector (y : A.M.F) : Prop := A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀
def LieRepresentationData {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → augmented_index_sum) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.sequence_level_condition c y ∧ PeriodicSubmodule K.S Z a y e (i * K.π) (c * K.μ)
def affineHeight_1 {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, number_field_zeta_condition.paired_integrals_eq_diagonal n K.S.κ (fun j => a (α, j)) * z α

structure ScaleSeparationBounds_1 : Prop where
  hundred_le_Q : 100 ≤ K.Q
  cast_index_pos : 0 < n
  scale_error_le_fourth_pow : n ≤ K.Q
  scale_power_mul_succ_le : (K.Q : ℝ) ^ 60 ≤ K.J
  scale_product_le_lambda : (K.Q : ℝ) ^ 60 ≤ K.lam
  exists_integral_lift_of_integer : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ K.S.κ' ∧ K.S.κ' ≤ 2 / 5 * K.lam ^ 2
  residue_coordinate_1 : 0 ≤ K.S.residue_coordinate_1 ∧ K.S.residue_coordinate_1 * (K.Q : ℝ) ^ 2 ≤ K.eval_append_rename_right 60
  tr : K.S.trdeg_of_independent_coordinate_polynomials ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  scaled_observable_preserves_invariant_tensors : 2 * K.S.c₀ * (K.S.ThetaAdditionLaw : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.S.ThetaAdditionLaw ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.S.auxiliary_matrix_minor ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  prime_density_constant : 0 ≤ K.S.prime_density_constant ∧ K.S.prime_density_constant ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ
  log_terms_le_fractional_powers : (K.Q : ℝ) ^ 60 * K.μ < K.S.W.card
  analytic_component_size : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.prime_parameter_2) ≤ K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) ≤ K.π
  bounded_complexity_polynomial_locus : 0 ≤ K.prime_parameter_2 ∧ 0 ≤ K.S.residue_polynomial_1 ∧ K.prime_parameter_2 + K.S.residue_polynomial_1 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.prime_parameter_2 ≤ K.relation_scale ∧ K.relation_scale ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  sizes : K.prime_parameter_2 ∈ K.S.sizes ∧ ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.relation_scale + i * K.L ∈ K.S.sizes
  exists_group_factorization : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def prime_distribution_condition_13 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → augmented_index_sum) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  (∀ α, z α ∈ K.S.sizes ∧ Sized_1 (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.is_scale_bounded_sequence y ∧ K.LieRepresentationData Z a y (K.eval_append_rename_right 60) 100 1 ∧ d.D y ≤ K.affineHeight_1 z a + K.eval_append_rename_right 60 * K.lam * K.J
structure WeightedCoordinateMinorBounds {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → augmented_index_sum) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) : Prop where
  finite_index_condition_3 : CharZeroCoordinateData Z z 0
  exi_138 : ∀ δ, K.prime_parameter_2 ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  field_tower_derivation_property_of_uniformity : z γ + K.prime_parameter_2 ≤ z α
  dist_segment_le_max : K.is_scale_bounded_sequence y
  exists_finite_level_representatives : K.LieRepresentationData Z a y (K.eval_append_rename_right 60) 100 1
  rel_index_eq_map_mul_ker : weight_vector_condition (fun j => a (α, j)) fun j => a (γ, j)
  sum : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28
def weighted_minor_prime_power_step : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → augmented_index_sum) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.WeightedCoordinateMinorBounds Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J → K.LieRepresentationData (update_index_pair Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.eval_append_rename_right 60)) 98 2) ∧
    K.S.hol_101 K.μ fun q => ∀ m : ℕ, dist ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.eval_append_rename_right 60
def nonnegative_weight_bound : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → augmented_index_sum) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.WeightedCoordinateMinorBounds Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.LieRepresentationData (update_index_pair Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s) (K.k * (2 * K.eval_append_rename_right 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * ArithmeticHypotheses.subobject_comparison_value A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (h 0) + K.J
structure Std : Prop where
  num : K.ScaleSeparationBounds_1
  exists_uniform_conjugation_bound : K.prime_distribution_condition_13
  step : K.weighted_minor_prime_power_step
  con : K.nonnegative_weight_bound
end BlockMatrixModel

def sample_bound (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2
open Classical in
def sample_points (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => sample_bound J t Q + i * (J / (Q : ℝ) ^ 13))
def block_model_of_quotient {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (b : ℕ) (J t : ℝ) (Q : ℕ) : BlockMatrixModel d n where
  S := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  prime_parameter_2 := t ^ 2
  relation_scale := sample_bound J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122
structure FermionicVacuumRelations {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (b C : ℕ) (J t : ℝ) (Q : ℕ) : Prop where
  num : FiniteScaleParameters S b J t
  exi_138 : ContainsSpecialLinear_1 n b C S.c₀ J t
  hundred_le_Q : 100 ≤ Q
  cast_index_pos : 0 < n
  scale_error_le_fourth_pow : n ≤ Q
  two_le_order : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = sample_points J t Q

end w_arith.E.RationalUltrascale
