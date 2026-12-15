import P.EvalAppendRenameRight_M89267
import P.ResiduePointMul_M01207

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure ValuativeRankOneBounds (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  depth_bounds_1 : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (FilteredNilpotentGenerators dep) ≤ K.Q

def weighted_monomial_index {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section h_arg_1593
variable (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev prime_place_data : Type := FilteredNilpotentGenerators dep × Fin (K.Q ^ 13 + 1)
abbrev FiniteRelationWitnesses : Type := prime_place_data K dep ⊕ NormalizedWeightCoordinates dep
def commute_or_bounded_common_multiple (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def scaled_filtration_equivariant_le (β : FilteredNilpotentGenerators dep) : ℕ → FiniteRelationWitnesses K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)
def hom_100 : FiniteRelationWitnesses K dep → ℝ
  | .inl x => K.relation_scale + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.relation_scale
  | .inr (_, true) => K.prime_parameter_2
def coordinate_local_weight (x : prime_place_data K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1.1) then weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension x.1.1) ((x.1.2 : ℕ) + 1) x.2 else 0
def exists_polynomial_circuit_coefficients : FiniteRelationWitnesses K dep × Fin n → ℝ≥0
  | (.inl x, j) => coordinate_local_weight K dep τ (x, j)
  | (.inr _, _) => 0
def relation_witness_weight : FiniteRelationWitnesses K dep × Fin n → ℝ≥0
  | (.inl x, j) => coordinate_local_weight K dep τ (x, j)
  | (.inr (β, false), j) => weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) 0 j
  | (.inr (_, true), _) => 0
def exists_valuation_adapted_coordinates : NormalizedWeightCoordinates dep → FiniteRelationWitnesses K dep
  | (β, false) => scaled_filtration_equivariant_le K dep β (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))
  | (β, true) => .inr (β, true)
def exists_rational_intertwiner_of_weight_vanishing (ω : ι → ℝ≥0) : NormalizedWeightCoordinates dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) then weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) j else 0
  | ((_, false), _) => 0
def relation_weight_zero_on_left (ω : ι → ℝ≥0) : FiniteRelationWitnesses K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => exists_rational_intertwiner_of_weight_vanishing K dep τ ω (x, j)
def transform_relation_coeffs (u : ℤ) (v : FiniteRelationWitnesses K dep → ℤ) : FiniteRelationWitnesses K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (scaled_filtration_equivariant_le K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)
def relation_shift_1 (z : ι → ℤ) : (FiniteRelationWitnesses K dep → ℤ) → FiniteRelationWitnesses K dep → ℤ :=
  incidence_update (fun β : FilteredNilpotentGenerators dep => exists_valuation_adapted_coordinates K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
def relation_weight_transform (y : ι → ℤ) : (FiniteRelationWitnesses K dep → ℤ) → FiniteRelationWitnesses K dep → ℤ :=
  incidence_update (fun β : FilteredNilpotentGenerators dep => (Sum.inr (β, false) : FiniteRelationWitnesses K dep)) (fun β => .inr (β, true)) fun β => y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)

structure finite_matrix_family_condition where
  I : Finset prime_measure_index
  I' : Finset prime_measure_index
  Z : FiniteRelationWitnesses K dep → augmented_index_sum
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  disjoint_span_image_1 : Disjoint I I'
  left_depends_on_primes : ∀ x, DependsOn (Z (.inl x)) (I : Set prime_measure_index)
  depends_on_right : ∀ x, DependsOn (Z (.inr x)) (I' : Set prime_measure_index)
  finite_index_condition_3 : CharZeroCoordinateData Z (hom_100 K dep) 0
  adapted_coordinate_data : CharZeroCoordinateData (Z ∘ exists_valuation_adapted_coordinates K dep τ) (hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ) 0
  left_representation : K.LieRepresentationData (Z ∘ Sum.inl) (coordinate_local_weight K dep τ) y₀ (K.eval_append_rename_right 60) 100 1
  representation_data : K.LieRepresentationData Z (exists_polynomial_circuit_coefficients K dep τ) y₀ (K.eval_append_rename_right 60) 100 1
  local_section_value_2 : K.is_scale_bounded_sequence yp ∧ K.LieRepresentationData Z (relation_witness_weight K dep τ) yp (K.eval_append_rename_right 60) 100 1
  lie_representation_data : ∀ ω, K.LieRepresentationData (Z ∘ exists_valuation_adapted_coordinates K dep τ) (exists_rational_intertwiner_of_weight_vanishing K dep τ ω) (Θ ω) (K.eval_append_rename_right 60) 100 1
  lie_representation : ∀ ω, K.LieRepresentationData Z (relation_weight_zero_on_left K dep τ ω) (Θ ω) (K.eval_append_rename_right 60) 100 1
variable {K dep τ}
def finite_matrix_family_condition.F (R : finite_matrix_family_condition K dep τ) : NormalizedWeightCoordinates dep → augmented_index_sum := R.Z ∘ exists_valuation_adapted_coordinates K dep τ
def finite_matrix_family_condition.field_range_le_of_ratios_generate (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.y₀)
def finite_matrix_family_condition.theta_subobject (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure Num_100 (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.S.W
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.prime_parameter_2
  step : ∀ (β : FilteredNilpotentGenerators dep) (i : ℕ), i + 1 ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) → orbit_approximation (A := A) (q := q) R.Z ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.yp))
    (fun v => Function.update v (scaled_filtration_equivariant_le K dep β (i + 1)) (v (scaled_filtration_equivariant_le K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (scaled_filtration_equivariant_le K dep β i)))
    (K.π / (K.Q : ℝ) ^ 20) (m * K.eval_append_rename_right 59)
def finite_matrix_family_condition.matrix_family_prime_weight_condition (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.homogeneous_gradient_estimate q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def finite_matrix_family_condition.admissible_sequence_family (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  orbit_approximation R.Z (R.field_range_le_of_ratios_generate q m) (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end h_arg_1593

section Laws
variable (K : BlockMatrixModel d n) {dep : ι → ℕ} (q : Nat.Primes) (InvolutionPreservingRepresentation : ι → ℕ) (Λ : A.X q) (F : NormalizedWeightCoordinates dep → augmented_index_sum)
def embedding_exponent_bound (z : ι → ℤ) : Prop := ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ InvolutionPreservingRepresentation l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
def norm_condition_at (z : ι → ℤ) : Prop := ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l => y l * ((q : ℕ) : ℤ) ^ InvolutionPreservingRepresentation l
def prime_place_condition_1 : Prop := Real.log (q : ℕ) * dist Λ ProjectiveKobayashiChain.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def prime_distribution_condition_3 : Prop := ∀ (y : A.M.F) (e : ℝ), K.AdjointInvariantProjector y → 0 ≤ e → IntegralZeroSetBounds.algebraic_coordinate_polynomial_condition K.S F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -prime_local_weight_1 d q Λ y ≤ K.eval_append_rename_right 10 * K.J * isi_100 y.exists_maximal_ideal_of_valuation + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.eval_append_rename_right 40 * K.J
def normalized_weight_condition (irreducibility_scalar : NormalizedWeightCoordinates dep → ℝ) : Prop := ∀ (N : ℕ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.LieRepresentationData F ((N : ℝ≥0) • G.wt dep s t) y (N * K.eval_append_rename_right 50) 10 (K.Q ^ 10) →
  N * (K.affineHeight_1 irreducibility_scalar (G.wt dep s t) - K.eval_append_rename_right 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.pl q).b y Λ
def number_field_prime_condition_9 : Prop := ∀ z, norm_condition_at K q InvolutionPreservingRepresentation z →
  ∃ h : configuration_permutation_subgroup, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.eval_append_rename_right 10 * K.J ∧ uniform_polynomial_criterion (permute_configuration h F) (G.exists_fraction_of_adjoin_eq dep z F) K.π
def weighted_point_condition (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.LieRepresentationData F (G.wt dep 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) x (K.eval_append_rename_right 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (isi_100 x.exists_maximal_ideal_of_valuation + K.eval_append_rename_right 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * matrix_family_bilinear_form v.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation - K.eval_append_rename_right 10 * K.J * isi_100 v.exists_maximal_ideal_of_valuation ≤ Real.log (q : ℕ) * (A.pl q).b v p
end Laws

structure PrimeTestData (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : NormalizedWeightCoordinates dep → augmented_index_sum
  irreducibility_scalar : NormalizedWeightCoordinates dep → ℝ
  InvolutionPreservingRepresentation : ι → ℕ
  mv : (ι → ℤ) → configuration_permutation_subgroup
  mem : q ∈ K.S.W
  compact_chart_density_gluing : (A.pl q).compact_chart_density_gluing Λ = 0
  finite_index_condition_3 : CharZeroCoordinateData F irreducibility_scalar 0
  size : ∀ α, irreducibility_scalar α ∈ K.S.sizes ∧ K.prime_parameter_2 ≤ irreducibility_scalar α
  field_tower_derivation_property_of_uniformity : ∀ β, irreducibility_scalar (β, true) + K.prime_parameter_2 ≤ irreducibility_scalar (β, false)
  homogeneous_relation_matrix : ∀ l, τ l * K.J ≤ InvolutionPreservingRepresentation l * Real.log (q : ℕ) ∧ InvolutionPreservingRepresentation l * Real.log (q : ℕ) ≤ 2 * K.J
  eventually_bounded_scaled_displacement : mv 0 = 1
  polynomial_comparison_5 : ∀ z, embedding_exponent_bound K q InvolutionPreservingRepresentation z → uniform_polynomial_criterion (permute_configuration (mv z) F) (G.exists_fraction_of_adjoin_eq dep z F) K.π
  exists_eval_growth_lipschitz : prime_place_condition_1 K q Λ
  top : prime_distribution_condition_3 K q Λ F
  local_exponent_sum_sub_correction : normalized_weight_condition K q Λ F irreducibility_scalar
  small : number_field_prime_condition_9 K q InvolutionPreservingRepresentation Λ F

def shear_residue_pair {dep : ι → ℕ} {N : ℕ} (q : ℕ) (InvolutionPreservingRepresentation : ι → ℕ) (z : ι → ℤ) (E : NormalizedWeightCoordinates dep → characteristic_locus → ZMod N) : NormalizedWeightCoordinates dep → characteristic_locus → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ InvolutionPreservingRepresentation (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * E (β, true) ω
abbrev place_system_index (A : DenseRationalPlaceSystem) (n : ℕ) (σ : Type) := ∀ P : Nat.Primes, (σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit
def is_profile_comparison {dep : ι → ℕ} (s t : FilteredNilpotentGenerators dep → ℝ≥0) : Prop := (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace PrimeTestData
variable {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimeTestData K dep τ)
abbrev SmallRangeSequence (z : ι → ℤ) : Prop := embedding_exponent_bound K a.q a.InvolutionPreservingRepresentation z
def admissible_prime_weights (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.pl a.q).compact_chart_density_gluing p = 0 ∧ weighted_point_condition K a.q a.Λ a.F ω p ∧
  ∀ z, a.SmallRangeSequence z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.eval_append_rename_right 10 * K.J
def AffineRelationSystem (x : G.WeightedResidueData dep (ι → ℤ)) : Prop := a.SmallRangeSequence x.y ∧ is_profile_comparison x.s x.t
def relation_witness_row (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := projective_residue_value d a.q (a.mv z • a.Λ) T
def specializes_of_normalized_monomials (z : ι → ℤ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (b : ℝ) : place_system_index A n (NormalizedWeightCoordinates dep) :=
  fun P E => (K.S.ζ' P (shear_residue_pair a.q a.InvolutionPreservingRepresentation z E) (G.wt dep s t)).step b
def weighted_residue_bound (T : A.M.Sub Unit) (U : place_system_index A n (NormalizedWeightCoordinates dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.GeneratedSublattice T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.S.hol_101 (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, modular_observable_condition ((P : ℕ) ^ n) a.F E (90 * K.π) → Con_101.is_term_conditional_prod (A.red P T) (U P E) ≤ ϱ
def place_system_condition (U : place_system_index A n (NormalizedWeightCoordinates dep)) : Prop := ∀ P ∈ K.S.W, P ≠ a.q → ∀ E, siegel_uniformization_1 (fun ω α => E α ω) →
  ∀ h : configuration_permutation_subgroup, (∀ α, prime_power_lift_condition_reindex h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E
structure WeightedRepresentativeFamily where
  x : (FilteredNilpotentGenerators dep → ℝ≥0) → (FilteredNilpotentGenerators dep → ℝ≥0) → A.M.F
  norm_kronecker_eq_mul : (FilteredNilpotentGenerators dep → ℝ≥0) → (FilteredNilpotentGenerators dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.type_a_weight_parity_condition (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.is_scale_bounded_sequence (x s t) ∧ K.LieRepresentationData a.F (G.wt dep s t) (x s t) (K.eval_append_rename_right 60) 100 1 ∧
    d.D (x s t) ≤ K.affineHeight_1 a.irreducibility_scalar (G.wt dep s t) + K.eval_append_rename_right 60 * K.lam * K.J ∧ isi_100 (x s t).exists_maximal_ideal_of_valuation ≤ K.Q * K.lam ∧
    prime_local_weight_1 d a.q a.Λ (x s t) ≤ 2 * K.eval_append_rename_right 9 * K.lam * K.J
  exists_group_factorization : ∀ s t b, b * K.sig ≤ norm_kronecker_eq_mul s t b ∧ norm_kronecker_eq_mul s t b ≤ b * K.sig + 2 * K.eval_append_rename_right 4
  eq_zero_of_mem_kernel : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.eval_append_rename_right 4 * K.J) ≤ projective_residue_value d a.q a.Λ ((x s t).step (norm_kronecker_eq_mul s t b))
variable {a}
def WeightedRepresentativeFamily.val (V : a.WeightedRepresentativeFamily) (x : G.WeightedResidueData dep (ι → ℤ)) : A.M.Sub Unit :=
  exists_bounded_metric_extension A (a.mv x.y) ((V.x x.s x.t).step (V.norm_kronecker_eq_mul x.s x.t x.β))
def WeightedRepresentativeFamily.exists_integral_tuple_of_valuation_bound (V : a.WeightedRepresentativeFamily) (x : G.WeightedResidueData dep (ι → ℤ)) : place_system_index A n (NormalizedWeightCoordinates dep) := a.specializes_of_normalized_monomials x.y x.s x.t (V.norm_kronecker_eq_mul x.s x.t x.β)
end PrimeTestData

end w_arith.E.RationalUltrascale
