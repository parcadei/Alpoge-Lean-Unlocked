import P.WeightedWittMatrixCondition_M49337
import P.NumberFieldBound_M28987

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply incidence_update FilteredValuationUnit)
open w_arith.E.RationalUltrascale (weighted_monomial_index is_profile_comparison)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

structure BlockMatrixModel (A : MaskedCoefficientBounds) (n : ℕ) where
  S : SubobjectIntervalQuotient A n
  r : ℕ
  mon : Finset (Fin r) → A.Pol_101
  mon_empty : mon ∅ = 1
  x : ℝ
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
  ρ₁ : ℕ
  k : ℕ
  j₀ : ℕ

class exponent_vector_bound (σ : Type) where
  int : σ → Bool
def orbit_approximation {X : Type} [MetricSpace X] [MulAction configuration_permutation_subgroup X] {σ : Type} [Fintype σ] (Z : σ → augmented_index_sum) (pt : X) (φ : (σ → ℤ) → σ → ℤ)
    (p δ : ℝ) : Prop := ∃ g : configuration_permutation_subgroup, uniform_polynomial_criterion (permute_configuration g Z) (cont_diff_at_complex_linear_apply φ Z) p ∧ dist (g • pt) pt ≤ δ
def lift_exponent_transform {σ : Type} {r : ℕ} (φ : (σ → ℤ) → σ → ℤ) (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => if l.2 = ∅ then φ (fun α => v (α, ∅)) l.1 else v l
def transfer_exponent {σ : Type} [DecidableEq σ] (α γ : σ) (u : ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + u * v γ)
def weighted_incidence_operator_1 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → Finset (Fin r) → ℤ)
    (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => v l + ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0

namespace BlockMatrixModel
variable {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n)
abbrev C : Type := Finset (Fin K.r)
def lam : ℝ := K.S.lam
def eval_append_rename_right (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ
def row (b : Bool) (I : K.C) : A.Pol_101 := if b then (if I = ∅ then 1 else 0) else K.mon I
def val (c : K.C → ℤ) : A.Pol_101 := ∑ I, (c I : A.Pol_101) * K.mon I
def exists_complementary_rank_minor (σ : Type) [DecidableEq σ] [exponent_vector_bound σ] (α : σ) (l : σ × K.C) : A.Pol_101 := if l.1 = α then K.row (exponent_vector_bound.int α) l.2 else 0
def exists_common_exceptional_integer (I : K.C) : ℝ := if I = ∅ then 0 else K.x
def r₀ : ℕ := ⌈2 * K.x / K.L⌉₊
def image_kernel_factorizations {σ : Type} (z : σ → ℝ) (l : σ × K.C) : ℝ := max K.prime_parameter_2 (z l.1 - K.exists_common_exceptional_integer l.2)
def Pol_100 (b : Bool) (z : ℝ) : Prop :=
  (b = true ∧ z = K.prime_parameter_2) ∨ ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ (b = false → K.r₀ ≤ i) ∧ z = K.relation_scale + i * K.L
def log_terms_le_fractional_powers (t : ℝ) (I : K.C) : ℝ := if 3 * K.x ≤ t then K.J / (K.Q : ℝ) ^ 12 - K.exists_common_exceptional_integer I else -3 * K.J
def sequence_level_condition (c : ℕ) (y : A.M.F) : Prop := A.ProbabilityAction (c * K.ρ) (c * K.D₀) y
def is_scale_bounded_sequence (y : A.M.F) : Prop := A.ProbabilityAction K.ρ₀ K.D₁ y
def AdjointInvariantProjector (y : A.M.F) : Prop := A.ProbabilityAction (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) y
def LieRepresentationData {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] (Z : 𝒜 → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop := K.sequence_level_condition c y ∧ K.S.PeriodicSubmodule Z w a y e (i * K.π) (c * K.μ)
def affineHeight_1 {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, number_field_zeta_condition.paired_integrals_eq_diagonal n K.S.κ (fun j => a (α, j)) * z α

structure ScaleSeparationBounds_1 : Prop where
  hundred_le_Q : 100 ≤ K.Q
  cast_index_pos : 0 < n
  scale_error_le_fourth_pow : n ≤ K.Q
  scale_power_mul_succ_le : (K.Q : ℝ) ^ 60 ≤ K.J
  scale_product_le_lambda : (K.Q : ℝ) ^ 60 ≤ K.lam
  exists_integral_lift_of_integer : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ 2 / 5 * K.lam ^ 2
  tr : K.S.trdeg_of_independent_coordinate_polynomials ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  scaled_observable_preserves_invariant_tensors : K.S.scaled_observable_preserves_invariant_tensors ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 200 * K.ρ ≤ K.S.ThetaAdditionLaw ∧ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ ≤ K.S.auxiliary_matrix_minor ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  prime_density_constant : 0 ≤ K.S.prime_density_constant ∧ (K.Q : ℝ) ^ 20 * K.S.prime_density_constant ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * (K.ρ * K.D₀) ≤ K.S.η * K.μ
  log_terms_le_fractional_powers : (K.Q : ℝ) ^ 60 * K.μ < K.S.card
  analytic_component_size : 0 < K.π ∧ (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) ≤ K.π
  bounded_complexity_polynomial_locus : 1 ≤ K.prime_parameter_2 ∧ 0 ≤ K.S.residue_polynomial_1 ∧ K.prime_parameter_2 + K.S.residue_polynomial_1 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 3 * K.prime_parameter_2 ≤ K.relation_scale ∧ K.relation_scale ≤ 2 * (K.J / (K.Q : ℝ) ^ 12) ∧ 0 ≤ K.x
  exists_group_factorization : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P.1 : ℕ) ∧ ((P.1 : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : K.Q ^ 122 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀ ∧ 2 * K.k < K.S.pmin ∧ (K.k : ℝ) ≤ Real.exp K.prime_parameter_2 ∧
    prime_counting_scale K.S.c₀ K.k K.ρ₀ K.k ≤ K.J ∧ 20 * (K.ρ : ℝ) ^ 2 * K.J ≤ K.D₀ ∧ (K.ρ : ℝ) ≤ K.J
  dist_segment_le_max : K.Q ^ 45 * K.ρ₁ ≤ K.ρ₀ ∧ 1 ≤ K.ρ₁ ∧ (K.Q : ℝ) ^ 30 * K.lam ^ 2 * K.J ≤ K.D₁ ∧ 6 * √(K.ρ₀ : ℝ) ≤ K.eval_append_rename_right 60
  field : number_field_prime_constant A.F ≤ K.J ∧ (K.r : ℝ) ≤ K.J / K.Q ∧ ∀ I, lie_hom_of_commutator (K.mon I) ≤ K.exists_common_exceptional_integer I
  flat : 3 * K.x ≤ number_field_bound_1 n A.F ∧ 3 * K.x ≤ K.J
  depth : K.Q ^ 42 ≤ 2 ^ K.j₀ ∧ 2 ^ K.j₀ ≤ 2 * K.Q ^ 42 ∧ K.j₀ ≤ K.Q ^ 2
def prime_local_condition_2 : Prop := ∀ (b : Bool) (z : ℝ) (j : Fin n) (V : K.C → augmented_index_sum), K.Pol_100 b z →
  CharZeroCoordinateData V (fun I => max K.prime_parameter_2 (z - K.exists_common_exceptional_integer I)) 0 →
  ∃ y, A.ProbabilityAction K.ρ₁ (((j : ℕ) + 1) * K.S.κ * z + K.eval_append_rename_right 90 * K.lam * K.J) y ∧
    K.S.PeriodicSubmodule V (fun _ : Unit => K.row b) (Pi.single ((), j) 1) y (K.eval_append_rename_right 90) (100 * K.π) (K.μ / (K.Q : ℝ) ^ 20)
def prime_global_condition : Prop := ∀ (y : A.Pol_101) (z : ℝ), ring_element_condition_1 n y → lie_hom_of_commutator y ≤ z → 2 * K.x ≤ z → ∃ c : K.C → ℤ, y = K.val c ∧
  (y = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ Real.exp (z + K.J / (K.Q : ℝ) ^ 13 - K.x)
structure Std : Prop where
  num : K.ScaleSeparationBounds_1
  one : K.prime_local_condition_2
  finite_exponent_condition_1 : K.prime_global_condition
end BlockMatrixModel

variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : exponent_vector_bound (NormalizedWeightCoordinates dep) := ⟨Prod.snd⟩
structure ValuativeRankOneBounds (K : BlockMatrixModel A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  depth_bounds_1 : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (FilteredNilpotentGenerators dep) ≤ K.Q

section h_arg_1593
variable (K : BlockMatrixModel A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev prime_place_data : Type := FilteredNilpotentGenerators dep × Fin (K.Q ^ 13 + 1)
abbrev FiniteRelationWitnesses : Type := prime_place_data K dep ⊕ NormalizedWeightCoordinates dep
def commute_or_bounded_common_multiple (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def top (l : ι) : ℕ := max (commute_or_bounded_common_multiple K τ l) K.r₀
def scaled_filtration_equivariant_le (β : FilteredNilpotentGenerators dep) : ℕ → FiniteRelationWitnesses K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ (top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) - (i + 1)))
def hom_100 : FiniteRelationWitnesses K dep → ℝ
  | .inl x => K.relation_scale + ((top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1) - x.2 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.relation_scale
  | .inr (_, true) => K.prime_parameter_2
def coordinate_local_weight (x : prime_place_data K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) < top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1.1) then weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension x.1.1) (top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1.1) - x.1.2) x.2 else 0
def exists_polynomial_circuit_coefficients : FiniteRelationWitnesses K dep × Fin n → ℝ≥0
  | (.inl x, j) => coordinate_local_weight K dep τ (x, j)
  | (.inr _, _) => 0
def relation_witness_weight : FiniteRelationWitnesses K dep × Fin n → ℝ≥0
  | (.inl x, j) => coordinate_local_weight K dep τ (x, j)
  | (.inr (β, false), j) => weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) 0 j
  | (.inr (_, true), _) => 0
def exists_valuation_adapted_coordinates : NormalizedWeightCoordinates dep → FiniteRelationWitnesses K dep
  | (β, false) => scaled_filtration_equivariant_le K dep τ β (top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))
  | (β, true) => .inr (β, true)
def exists_rational_intertwiner_of_weight_vanishing (ω : ι → ℝ≥0) : NormalizedWeightCoordinates dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) then weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) j else 0
  | ((_, false), _) => 0
def relation_weight_zero_on_left (ω : ι → ℝ≥0) : FiniteRelationWitnesses K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => exists_rational_intertwiner_of_weight_vanishing K dep τ ω (x, j)
def transform_relation_coeffs (u : ℤ) (v : FiniteRelationWitnesses K dep → ℤ) : FiniteRelationWitnesses K dep → ℤ
  | .inl x => if (x.2 : ℕ) < top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1) then ∑ k ∈ Finset.range (top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1) - x.2 + 1),
      u ^ (top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1) - x.2 - k) * v (scaled_filtration_equivariant_le K dep τ x.1 k) else v (.inl x)
  | .inr x => v (.inr x)

instance : exponent_vector_bound (prime_place_data K dep) := ⟨fun x => decide ((x.2 : ℕ) ≠ 0)⟩
instance : exponent_vector_bound (FiniteRelationWitnesses K dep) := ⟨Sum.elim exponent_vector_bound.int fun _ => true⟩
def relation_shift_1 (z : ι → K.C → ℤ) : (FiniteRelationWitnesses K dep × K.C → ℤ) → FiniteRelationWitnesses K dep × K.C → ℤ :=
  weighted_incidence_operator_1 (fun β : FilteredNilpotentGenerators dep => exists_valuation_adapted_coordinates K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
def relation_weight_transform (y : ι → K.C → ℤ) : (FiniteRelationWitnesses K dep × K.C → ℤ) → FiniteRelationWitnesses K dep × K.C → ℤ :=
  weighted_incidence_operator_1 (fun β : FilteredNilpotentGenerators dep => (Sum.inr (β, false) : FiniteRelationWitnesses K dep)) (fun β => .inr (β, true)) fun β => y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
def weight_coordinate_operator (z : ι → K.C → ℤ) : (NormalizedWeightCoordinates dep × K.C → ℤ) → NormalizedWeightCoordinates dep × K.C → ℤ :=
  weighted_incidence_operator_1 (fun β : FilteredNilpotentGenerators dep => ((β, false) : NormalizedWeightCoordinates dep)) (fun β => (β, true)) fun β => z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
def normalized_weight_polynomial (z : ι → K.C → ℤ) : NormalizedWeightCoordinates dep → NormalizedWeightCoordinates dep × K.C → A.Pol_101 := G.exists_fraction_of_adjoin_eq dep (fun l => K.val (z l)) (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep))

structure finite_matrix_family_condition where
  I₀ : Finset prime_measure_index
  I : Finset prime_measure_index
  I' : Finset prime_measure_index
  Z : FiniteRelationWitnesses K dep × K.C → augmented_index_sum
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  U : ℕ → A.M.F
  h : ℕ → configuration_permutation_subgroup
  disjoint_span_image_1 : Disjoint I I'
  left_depends_on_primes : ∀ x c, DependsOn (Z (.inl x, c)) (I : Set prime_measure_index)
  depends_on_right : ∀ x, DependsOn (Z (.inr x, ∅)) (I' : Set prime_measure_index)
  side : I₀ ⊆ I ∧ (∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set prime_measure_index)) ∧ ∀ l, weighted_witt_matrix_condition I₀ (h l)
  finite_index_condition_3 : CharZeroCoordinateData Z (K.image_kernel_factorizations (hom_100 K dep τ)) 0
  adapted_coordinate_data : CharZeroCoordinateData (Z ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id) (K.image_kernel_factorizations (hom_100 K dep τ ∘ exists_valuation_adapted_coordinates K dep τ)) 0
  left_representation : K.LieRepresentationData (Z ∘ Prod.map Sum.inl id) (K.exists_complementary_rank_minor (prime_place_data K dep)) (coordinate_local_weight K dep τ) y₀ (K.eval_append_rename_right 60) 100 1
  representation_data : K.LieRepresentationData Z (K.exists_complementary_rank_minor _) (exists_polynomial_circuit_coefficients K dep τ) y₀ (K.eval_append_rename_right 60) 100 1
  local_section_value_2 : K.is_scale_bounded_sequence yp ∧ K.LieRepresentationData Z (K.exists_complementary_rank_minor _) (relation_witness_weight K dep τ) yp (K.eval_append_rename_right 60) 100 1
  lie_representation_data : ∀ ω, K.LieRepresentationData (Z ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id) (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (exists_rational_intertwiner_of_weight_vanishing K dep τ ω) (Θ ω) (K.eval_append_rename_right 60) 100 1
  lie_representation : ∀ ω, K.LieRepresentationData Z (K.exists_complementary_rank_minor _) (relation_weight_zero_on_left K dep τ ω) (Θ ω) (K.eval_append_rename_right 60) 100 1
  weighted_product_bound_2 : U 0 = y₀ ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧ ∀ l ≤ K.j₀, K.sequence_level_condition (K.Q ^ 43) (U l) ∧
    isi_100 (U l).exists_maximal_ideal_of_valuation ≤ √2 ^ l * g_of_lefschetz_and_symmetric_operators K.S (exists_polynomial_circuit_coefficients K dep τ) 0 + 2 ^ l * (2 * K.eval_append_rename_right 60)
variable {K dep τ}
def finite_matrix_family_condition.F (R : finite_matrix_family_condition K dep τ) : NormalizedWeightCoordinates dep × K.C → augmented_index_sum := R.Z ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id
def finite_matrix_family_condition.field_range_le_of_ratios_generate (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.y₀)
def finite_matrix_family_condition.theta_subobject (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure Num_100 (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.prime_parameter_2
  step : ∀ (β : FilteredNilpotentGenerators dep) (i : ℕ), i + 1 ≤ top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) → orbit_approximation (X := A.X q) R.Z ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.yp))
    (lift_exponent_transform (transfer_exponent (scaled_filtration_equivariant_le K dep τ β (i + 1)) (scaled_filtration_equivariant_le K dep τ β i) (((q : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20) (m * K.eval_append_rename_right 59)
  merge : ∀ l < K.j₀, A.B.homogeneous_gradient_estimate q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
    A.B.homogeneous_gradient_estimate q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η
def finite_matrix_family_condition.matrix_family_prime_weight_condition (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.B.homogeneous_gradient_estimate q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def finite_matrix_family_condition.admissible_sequence_family (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  orbit_approximation R.Z (R.field_range_le_of_ratios_generate q m) (lift_exponent_transform (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m))) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end h_arg_1593

section Laws
variable (K : BlockMatrixModel A n) {dep : ι → ℕ} (q : Nat.Primes) (InvolutionPreservingRepresentation : ι → ℕ) (Λ : A.X q) (F : NormalizedWeightCoordinates dep × K.C → augmented_index_sum)
def embedding_exponent_bound (c : ℕ) (z : ι → K.C → ℤ) : Prop :=
  ∀ l I, |(z l I : ℝ)| ≤ c * (((q : ℕ) : ℝ) ^ InvolutionPreservingRepresentation l * Real.exp (K.log_terms_le_fractional_powers (InvolutionPreservingRepresentation l * Real.log (q : ℕ)) I))
def norm_condition_at (z : ι → K.C → ℤ) : Prop := ∃ y : ι → K.C → ℤ,
  (∀ l I, |(y l I : ℝ)| ≤ if I = ∅ then Real.exp (K.log_terms_le_fractional_powers (InvolutionPreservingRepresentation l * Real.log (q : ℕ)) ∅) else 0) ∧
  z = fun l I => y l I * ((q : ℕ) : ℤ) ^ InvolutionPreservingRepresentation l
def prime_place_condition_1 : Prop := Real.log (q : ℕ) * dist Λ ProjectiveKobayashiChain.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def prime_distribution_condition_3 : Prop := ∀ (y : A.M.F) (e : ℝ), K.AdjointInvariantProjector y → 0 ≤ e → K.S.algebraic_coordinate_polynomial_condition F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -A.prime_local_weight_1 q Λ y ≤ K.eval_append_rename_right 10 * K.J * isi_100 y.exists_maximal_ideal_of_valuation + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.eval_append_rename_right 40 * K.J
def normalized_weight_condition (irreducibility_scalar : NormalizedWeightCoordinates dep → ℝ) : Prop := ∀ (N : ℕ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.LieRepresentationData F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.eval_append_rename_right 50) 10 (K.Q ^ 10) →
  N * (K.affineHeight_1 irreducibility_scalar (G.wt dep s t) - K.eval_append_rename_right 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.exi_101 q).b y Λ
def number_field_prime_condition_9 : Prop := ∀ z, norm_condition_at K q InvolutionPreservingRepresentation z →
  ∃ h : configuration_permutation_subgroup, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.eval_append_rename_right 10 * K.J ∧ uniform_polynomial_criterion (permute_configuration h F) (cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep z) F) K.π
def weighted_point_condition (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.LieRepresentationData F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (G.wt dep 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) x (K.eval_append_rename_right 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (isi_100 x.exists_maximal_ideal_of_valuation + K.eval_append_rename_right 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.exi_101 q).b v Λ + K.J * matrix_family_bilinear_form v.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation - K.eval_append_rename_right 10 * K.J * isi_100 v.exists_maximal_ideal_of_valuation ≤ Real.log (q : ℕ) * (A.exi_101 q).b v p
end Laws

structure PrimeTestData (K : BlockMatrixModel A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : NormalizedWeightCoordinates dep × K.C → augmented_index_sum
  irreducibility_scalar : NormalizedWeightCoordinates dep → ℝ
  InvolutionPreservingRepresentation : ι → ℕ
  mv : (ι → K.C → ℤ) → configuration_permutation_subgroup
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  compact_chart_density_gluing : (A.exi_101 q).compact_chart_density_gluing Λ = 0
  finite_index_condition_3 : CharZeroCoordinateData F (K.image_kernel_factorizations irreducibility_scalar) 0
  size : ∀ α, K.Pol_100 α.2 (irreducibility_scalar α) ∧ K.prime_parameter_2 ≤ irreducibility_scalar α
  homogeneous_relation_matrix : ∀ l, τ l * K.J ≤ InvolutionPreservingRepresentation l * Real.log (q : ℕ) ∧ InvolutionPreservingRepresentation l * Real.log (q : ℕ) ≤ 2 * K.J
  eventually_bounded_scaled_displacement : mv 0 = 1
  polynomial_comparison_5 : ∀ z, embedding_exponent_bound K q InvolutionPreservingRepresentation 2 z → uniform_polynomial_criterion (permute_configuration (mv z) F) (cont_diff_at_complex_linear_apply (weight_coordinate_operator K dep z) F) K.π
  exists_eval_growth_lipschitz : prime_place_condition_1 K q Λ
  top : prime_distribution_condition_3 K q Λ F
  local_exponent_sum_sub_correction : normalized_weight_condition K q Λ F irreducibility_scalar
  small : number_field_prime_condition_9 K q InvolutionPreservingRepresentation Λ F

abbrev place_system_index (K : BlockMatrixModel A n) (dep : ι → ℕ) := ∀ P : A.IntegralFieldRealization, prime_power_residue_family_condition A n P (NormalizedWeightCoordinates dep × K.C) → (A.exists_residue_specialization P).M.Sub Unit
def specializes_of_normalized_monomials (K : BlockMatrixModel A n) {dep : ι → ℕ} (z : ι → K.C → ℤ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (b : ℝ) : place_system_index K dep :=
  fun P E => (K.S.field_range_le_of_ratios_generate (normalized_weight_polynomial K dep z) (G.wt dep s t) P E).step b
def place_system_condition {K : BlockMatrixModel A n} {dep : ι → ℕ} (U : place_system_index K dep) : Prop := ∀ P ∈ K.S.W, ∀ E, siegel_uniformization_1 (fun ω α => E α ω) →
  ∀ h : configuration_permutation_subgroup, (∀ α, prime_power_lift_condition_reindex h (E α) = E α) → ((A.exists_residue_specialization P).act.hom h).app Unit (U P E) = U P E

namespace PrimeTestData
variable {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimeTestData K dep τ)
abbrev SmallRangeSequence (z : ι → K.C → ℤ) : Prop := embedding_exponent_bound K a.q a.InvolutionPreservingRepresentation 1 z
def admissible_prime_weights (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.exi_101 a.q).compact_chart_density_gluing p = 0 ∧ weighted_point_condition K a.q a.Λ a.F ω p ∧
  ∀ z, a.SmallRangeSequence z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.eval_append_rename_right 10 * K.J
def AffineRelationSystem (x : G.WeightedResidueData dep (ι → K.C → ℤ)) : Prop := a.SmallRangeSequence x.y ∧ is_profile_comparison x.s x.t
def relation_witness_row (z : ι → K.C → ℤ) (T : A.M.Sub Unit) : ℝ := A.projective_residue_value a.q (a.mv z • a.Λ) T
def weighted_residue_bound (T : A.M.Sub Unit) (U : place_system_index K dep) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.GeneratedSublattice T ∧ -A.finrank_adjoin_le_card_of_galois_labels T + 4 ≤ c * K.D₀ ∧ K.S.hol_101 (c * K.μ) fun P =>
    ∀ E, modular_observable_condition ((P.1 : ℕ) ^ n) a.F E (90 * K.π) → Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error P T) (U P E) ≤ ϱ
structure WeightedRepresentativeFamily where
  x : (FilteredNilpotentGenerators dep → ℝ≥0) → (FilteredNilpotentGenerators dep → ℝ≥0) → A.M.F
  norm_kronecker_eq_mul : (FilteredNilpotentGenerators dep → ℝ≥0) → (FilteredNilpotentGenerators dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.type_a_weight_parity_condition (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.is_scale_bounded_sequence (x s t) ∧ K.LieRepresentationData a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (G.wt dep s t) (x s t) (K.eval_append_rename_right 60) 100 1 ∧
    A.D (x s t) ≤ K.affineHeight_1 a.irreducibility_scalar (G.wt dep s t) + K.eval_append_rename_right 60 * K.lam * K.J ∧ isi_100 (x s t).exists_maximal_ideal_of_valuation ≤ K.Q * K.lam ∧
    A.prime_local_weight_1 a.q a.Λ (x s t) ≤ 2 * K.eval_append_rename_right 9 * K.lam * K.J
  exists_group_factorization : ∀ s t b, b * K.sig ≤ norm_kronecker_eq_mul s t b ∧ norm_kronecker_eq_mul s t b ≤ b * K.sig + 2 * K.eval_append_rename_right 4
  eq_zero_of_mem_kernel : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.eval_append_rename_right 4 * K.J) ≤ A.projective_residue_value a.q a.Λ ((x s t).step (norm_kronecker_eq_mul s t b))
variable {a}
def WeightedRepresentativeFamily.val (V : a.WeightedRepresentativeFamily) (x : G.WeightedResidueData dep (ι → K.C → ℤ)) : A.M.Sub Unit :=
  A.exists_bounded_metric_extension (a.mv x.y) ((V.x x.s x.t).step (V.norm_kronecker_eq_mul x.s x.t x.β))
def WeightedRepresentativeFamily.exists_integral_tuple_of_valuation_bound (V : a.WeightedRepresentativeFamily) (x : G.WeightedResidueData dep (ι → K.C → ℤ)) : place_system_index K dep := specializes_of_normalized_monomials K x.y x.s x.t (V.norm_kronecker_eq_mul x.s x.t x.β)
end PrimeTestData

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
