import P.LevelParameters_M14276
import P.ResiduePointMul_M01207
import P.PrimeLipschitzCriteria_M12104
import P.AlmostSuperadditiveObservable_M38825

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure BoundedGeneratorDepths (K : LevelParameters d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  depth_bounds : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau_le_one : ∀ l, τ l ≤ 1
  card_filtered_generators_le : Fintype.card (FilteredNilpotentGenerators dep) ≤ K.Q

def coordinate_pair_weight {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 :=
  if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section h_arg_1593
variable (K : LevelParameters d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

abbrev prime_residue_space_1 : Type := FilteredNilpotentGenerators dep × Fin (K.Q ^ 13 + 1)

abbrev residue_data : Type := prime_residue_space_1 K dep ⊕ NormalizedWeightCoordinates dep

def residue_index_1 (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1

def scaled_filtration_equivariant_le (β : FilteredNilpotentGenerators dep) : ℕ → residue_data K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)

def tagged_coordinate_weight : residue_data K dep → ℝ
  | .inl x => K.scale_parameter + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.prime_sum_constant_3
  | .inr (_, false) => K.scale_parameter
  | .inr (_, true) => K.measure_condition_3

def coordinate_radius (x : prime_residue_space_1 K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1.1) then
    coordinate_pair_weight (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension x.1.1) ((x.1.2 : ℕ) + 1) x.2
  else 0

def extend_weight_by_zero : residue_data K dep × Fin n → ℝ≥0
  | (.inl x, j) => coordinate_radius K dep τ (x, j)
  | (.inr _, _) => 0

def generator_weight_entry : residue_data K dep × Fin n → ℝ≥0
  | (.inl x, j) => coordinate_radius K dep τ (x, j)
  | (.inr (β, false), j) => coordinate_pair_weight (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) 0 j
  | (.inr (_, true), _) => 0

def lift_weight_coordinate : NormalizedWeightCoordinates dep → residue_data K dep
  | (β, false) => scaled_filtration_equivariant_le K dep β (residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))
  | (β, true) => .inr (β, true)

def normalized_weight_family (ω : ι → ℝ≥0) : NormalizedWeightCoordinates dep × Fin n → ℝ≥0
  | ((β, true), j) =>
    if ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) then coordinate_pair_weight (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) (residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) j
    else 0
  | ((_, false), _) => 0

def extended_filtration_weight (ω : ι → ℝ≥0) : residue_data K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => normalized_weight_family K dep τ ω (x, j)

def truncated_geometric_transform (u : ℤ) (v : residue_data K dep → ℤ) : residue_data K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (scaled_filtration_equivariant_le K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

def residue_parameter_index_perm (z : ι → ℤ) : (residue_data K dep → ℤ) → residue_data K dep → ℤ :=
  weighted_incidence_update (fun β : FilteredNilpotentGenerators dep => lift_weight_coordinate K dep τ (β, false)) (fun β => .inr (β, true))
    fun β => z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)

def translate_residue_function (y : ι → ℤ) : (residue_data K dep → ℤ) → residue_data K dep → ℤ :=
  weighted_incidence_update (fun β : FilteredNilpotentGenerators dep => (Sum.inr (β, false) : residue_data K dep)) (fun β => .inr (β, true))
    fun β => y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)

structure PrimeMeasureConfiguration where
  I : Finset prime_measure_index
  I' : Finset prime_measure_index
  Z : residue_data K dep → residue_measure
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  disjoint_span_image_1 : Disjoint I I'
  left_depends_on_primes : ∀ x, DependsOn (Z (.inl x)) (I : Set prime_measure_index)
  depends_on_right : ∀ x, DependsOn (Z (.inr x)) (I' : Set prime_measure_index)
  finite_index_condition_3 : modular_profile_condition Z (tagged_coordinate_weight K dep) 0
  adapted_coordinate_data : modular_profile_condition (Z ∘ lift_weight_coordinate K dep τ) (tagged_coordinate_weight K dep ∘ lift_weight_coordinate K dep τ) 0
  left_representation : K.weighted_residue_condition_1 (Z ∘ Sum.inl) (coordinate_radius K dep τ) y₀ (K.number_field_rank_parameter 60) 100 1
  representation_data : K.weighted_residue_condition_1 Z (extend_weight_by_zero K dep τ) y₀ (K.number_field_rank_parameter 60) 100 1
  local_section_value_2 : K.admissible_field_element yp ∧ K.weighted_residue_condition_1 Z (generator_weight_entry K dep τ) yp (K.number_field_rank_parameter 60) 100 1
  lie_representation_data : ∀ ω, K.weighted_residue_condition_1 (Z ∘ lift_weight_coordinate K dep τ) (normalized_weight_family K dep τ ω) (Θ ω) (K.number_field_rank_parameter 60) 100 1
  lie_representation : ∀ ω, K.weighted_residue_condition_1 Z (extended_filtration_weight K dep τ ω) (Θ ω) (K.number_field_rank_parameter 60) 100 1

variable {K dep τ}

def PrimeMeasureConfiguration.valuation_comparison_of_linear_forms (R : PrimeMeasureConfiguration K dep τ) : NormalizedWeightCoordinates dep → residue_measure := R.Z ∘ lift_weight_coordinate K dep τ

def PrimeMeasureConfiguration.dis_101 (R : PrimeMeasureConfiguration K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q :=
  (A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.y₀)

def PrimeMeasureConfiguration.prime_weight_point (R : PrimeMeasureConfiguration K dep τ) (q : Nat.Primes) (m : ℕ)
    (ω : ι → ℝ≥0) : A.X q :=
  (A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))

structure PrimePowerLogWindow (R : PrimeMeasureConfiguration K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.level.finite_place_sum_bound
  pos : 0 < m
  lo : K.prime_sum_constant_3 - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.prime_sum_constant_3 - K.measure_condition_3
  step : ∀ (β : FilteredNilpotentGenerators dep) (i : ℕ), i + 1 ≤ residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) →
    residue_concentration_condition (A := A) (q := q) R.Z ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • R.yp))
      (fun v => Function.update v (scaled_filtration_equivariant_le K dep β (i + 1))
        (v (scaled_filtration_equivariant_le K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (scaled_filtration_equivariant_le K dep β i)))
      (K.π / (K.Q : ℝ) ^ 20) (m * K.number_field_rank_parameter 59)

def PrimeMeasureConfiguration.prime_measure_weight_condition (R : PrimeMeasureConfiguration K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.homogeneous_gradient_estimate q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η

def PrimeMeasureConfiguration.prime_level_condition_3 (R : PrimeMeasureConfiguration K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  residue_concentration_condition R.Z (R.dis_101 q m) (truncated_geometric_transform K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4)
    (m * (2 * (K.Q : ℝ) ^ 2 * K.prime_sum_constant))

end h_arg_1593

section Laws
variable (K : LevelParameters d n) {dep : ι → ℕ} (q : Nat.Primes) (InvolutionPreservingRepresentation : ι → ℕ) (Λ : A.X q)
  (F : NormalizedWeightCoordinates dep → residue_measure)

def integer_vector_congruence (z : ι → ℤ) : Prop :=
  ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ InvolutionPreservingRepresentation l * Real.exp (K.J / (K.Q : ℝ) ^ 12)

def integer_vector_condition (z : ι → ℤ) : Prop :=
  ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
    z = fun l => y l * ((q : ℕ) : ℤ) ^ InvolutionPreservingRepresentation l

def residue_weight_condition : Prop := Real.log (q : ℕ) * dist Λ ProjectiveKobayashiChain.o ≤ (K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J

def prime_residue_condition_49 : Prop :=
  ∀ (y : A.M.F) (e : ℝ), K.complex_differential_polynomial_condition y → 0 ≤ e →
    PrimeConfigurations.algebraic_coordinate_polynomial_condition K.level F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
    -PrimeCounting_1.prime_fiber_weight d q Λ y ≤ K.number_field_rank_parameter 10 * K.J * isi_100 y.exists_maximal_ideal_of_valuation + (K.Q : ℝ) ^ 11 *
        K.prime_sum_constant * K.J * e +
      K.number_field_rank_parameter 40 * K.J

def normalized_weight_condition (irreducibility_scalar : NormalizedWeightCoordinates dep → ℝ) : Prop :=
  ∀ (N : ℕ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    K.weighted_residue_condition_1 F ((N : ℝ≥0) • G.wt dep s t) y (N * K.number_field_rank_parameter 50) 10 (K.Q ^ 10) →
    N * (K.weighted_coordinate_sum irreducibility_scalar (G.wt dep s t) - K.number_field_rank_parameter 9 * K.prime_sum_constant * K.J) ≤
      Real.log (q : ℕ) * (A.pl q).b y Λ

def modular_profile_hypothesis : Prop :=
  ∀ z, integer_vector_condition K q InvolutionPreservingRepresentation z → ∃ h : configuration_permutation_subgroup,
    Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.number_field_rank_parameter 10 * K.J ∧ residue_family_comparison_1 (permute_configuration_1 h F) (G.exists_fraction_of_adjoin_eq dep z
        F) K.π

def point_weight_condition (ω : ι → ℝ≥0) (p : A.X q) : Prop :=
  ∀ x : A.M.F, K.weighted_residue_condition_1 F (G.wt dep 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) x (K.number_field_rank_parameter 50) 10 (K.Q ^ 10) →
    Real.log (q : ℕ) * dist p Λ ≤ K.J * (isi_100 x.exists_maximal_ideal_of_valuation + K.number_field_rank_parameter 10) ∧ ∀ v : A.M.F,
      Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * matrix_family_bilinear_form v.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation - K.number_field_rank_parameter 10 * K.J * isi_100 v.exists_maximal_ideal_of_valuation ≤
        Real.log (q : ℕ) * (A.pl q).b v p

end Laws

structure PrimeTestData (K : LevelParameters d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  frame : NormalizedWeightCoordinates dep → residue_measure
  archimedean_matrix_height : NormalizedWeightCoordinates dep → ℝ
  exponents_1 : ι → ℕ
  move : (ι → ℤ) → configuration_permutation_subgroup
  mem : q ∈ K.level.finite_place_sum_bound
  compact_chart_density_gluing : (A.pl q).compact_chart_density_gluing Λ = 0
  finite_index_condition_3 : modular_profile_condition frame archimedean_matrix_height 0
  size : ∀ α, archimedean_matrix_height α ∈ K.level.sizes ∧ K.measure_condition_3 ≤ archimedean_matrix_height α
  field_tower_derivation_property_of_uniformity : ∀ β, archimedean_matrix_height (β, true) + K.measure_condition_3 ≤ archimedean_matrix_height (β, false)
  tau_mul_le_log_bound : ∀ l, τ l * K.J ≤ exponents_1 l * Real.log (q : ℕ) ∧
    exponents_1 l * Real.log (q : ℕ) ≤ 2 * K.J
  move_base_configuration : move 0 = 1
  unimodular_lift_house_bound : ∀ z, integer_vector_congruence K q exponents_1 z →
    residue_family_comparison_1 (permute_configuration_1 (move z) frame) (G.exists_fraction_of_adjoin_eq dep z frame) K.π
  exists_eval_growth_lipschitz : residue_weight_condition K q Λ
  top : prime_residue_condition_49 K q Λ frame
  local_exponent_sum_sub_correction : normalized_weight_condition K q Λ frame archimedean_matrix_height
  small : modular_profile_hypothesis K q exponents_1 Λ frame

def residue_linear_combination_2 {dep : ι → ℕ} {N : ℕ} (q : ℕ) (InvolutionPreservingRepresentation : ι → ℕ) (z : ι → ℤ)
    (E : NormalizedWeightCoordinates dep → characteristic_locus → ZMod N) : NormalizedWeightCoordinates dep → characteristic_locus → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ InvolutionPreservingRepresentation (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * E (β, true) ω

abbrev place_family (A : DenseRationalPlaceSystem) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit

def filtration_weight_comparison {dep : ι → ℕ} (s t : FilteredNilpotentGenerators dep → ℝ≥0) : Prop :=
  (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace PrimeTestData
variable {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimeTestData K dep τ)

abbrev BoundedAdjointLattice (z : ι → ℤ) : Prop := integer_vector_congruence K a.q a.exponents_1 z

def admissible_residue_weights (ω : ι → ℝ≥0) : Prop :=
  ∃ p : A.X a.q, (A.pl a.q).compact_chart_density_gluing p = 0 ∧ point_weight_condition K a.q a.Λ a.frame ω p ∧
    ∀ z, a.BoundedAdjointLattice z → (∀ l, ω l ≠ τ l → z l = 0) →
      Real.log (a.q : ℕ) * dist (a.move z • p) p ≤ K.number_field_rank_parameter 10 * K.J

def weighted_residue_condition (x : G.WeightedResidueData dep (ι → ℤ)) : Prop := a.BoundedAdjointLattice x.y ∧ filtration_weight_comparison x.s x.t

def masked_submodule_weight (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := PrimeCounting_1.masked_submodule_weight d a.q (a.move z •
    a.Λ) T

def normalized_weight_vector (z : ι → ℤ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (b : ℝ) : place_family A n (NormalizedWeightCoordinates dep) :=
  fun P E => (K.level.weight_eq P (residue_linear_combination_2 a.q a.exponents_1 z E) (G.wt dep s t)).step b

def period_derivation_condition (T : A.M.Sub Unit) (U : place_family A n (NormalizedWeightCoordinates dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.GeneratedSublattice T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.level.prime_interval_estimate (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, modular_event_bound ((P : ℕ) ^ n) a.frame E (90 * K.π) → Con_101.is_term_conditional_prod (A.red P T) (U P E) ≤ ϱ

def normalized_subspace_condition (U : place_family A n (NormalizedWeightCoordinates dep)) : Prop :=
  ∀ P ∈ K.level.finite_place_sum_bound, P ≠ a.q → ∀ E, siegel_uniformization_1 (fun ω α => E α ω) →
    ∀ h : configuration_permutation_subgroup, (∀ α, prime_power_lift_condition_reindex h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E

structure WeightedLevelRepresentation where
  rep : (FilteredNilpotentGenerators dep → ℝ≥0) → (FilteredNilpotentGenerators dep → ℝ≥0) → A.M.F
  level : (FilteredNilpotentGenerators dep → ℝ≥0) → (FilteredNilpotentGenerators dep → ℝ≥0) → ℝ → ℤ
  rep_weight_parity : ∀ s t, A.type_a_weight_parity_condition (rep s t)
  rep_spec : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.admissible_field_element (rep s t) ∧
    K.weighted_residue_condition_1 a.frame (G.wt dep s t) (rep s t) (K.number_field_rank_parameter 60) 100 1 ∧
    d.D (rep s t) ≤
      K.weighted_coordinate_sum a.archimedean_matrix_height (G.wt dep s t) + K.number_field_rank_parameter 60 * K.prime_sum_constant * K.J ∧
    isi_100 (rep s t).exists_maximal_ideal_of_valuation ≤ K.Q * K.prime_sum_constant ∧
    PrimeCounting_1.prime_fiber_weight d a.q a.Λ (rep s t) ≤ 2 * K.number_field_rank_parameter 9 * K.prime_sum_constant * K.J
  level_bounds : ∀ s t b, b * K.prime_sum_constant_2 ≤ level s t b ∧
    level s t b ≤ b * K.prime_sum_constant_2 + 2 * K.number_field_rank_parameter 4
  step_lower_bound : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    -(K.number_field_rank_parameter 4 * K.J) ≤ PrimeCounting_1.masked_submodule_weight d a.q a.Λ ((rep s t).step (level s t b))

variable {a}

def WeightedLevelRepresentation.weighted_residue_subobject (V : a.WeightedLevelRepresentation) (x : G.WeightedResidueData dep (ι → ℤ)) : A.M.Sub Unit :=
  PrimeCounting_1.permute_subspace A (a.move x.y) ((V.rep x.s x.t).step (V.level x.s x.t x.β))

def WeightedLevelRepresentation.normalized_residue_coordinates (V : a.WeightedLevelRepresentation) (x : G.WeightedResidueData dep (ι → ℤ)) :
    place_family A n (NormalizedWeightCoordinates dep) :=
  a.normalized_weight_vector x.y x.s x.t (V.level x.s x.t x.β)

end PrimeTestData

end ExplicitBounds_1.RationalUltrascale
