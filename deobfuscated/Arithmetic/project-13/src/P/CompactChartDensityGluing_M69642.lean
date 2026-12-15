module

public import P.SubspaceDegree_M33392

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

def scaled_observable_preserves_invariant_tensors (m : ℕ) : ℝ := m * Real.log (2 * m)
def rational_matrix_denominator {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : ℕ := ∏ p : κ × ι, (t p.1 p.2).den
def clear_matrix_denominators {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : Matrix κ ι ℤ :=
  fun k i => ((rational_matrix_denominator t : ℚ) * t k i).num
def rational_matrix_height_bound {ι κ : Type} (t : Matrix κ ι ℚ) (N : ℝ) : Prop := ∀ k i, |(t k i : ℝ)| ≤ N
def scale_radius_condition_1 {L : Type} [CompleteValuedLattice L] (y : Mri_100 L) (δ R : ℝ) : Prop :=
  (∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) ∧ y.step (-R) = ⊤ ∧ ∀ a > R, y.step a = ⊥
def ht (p : ℤ × ℤ) : ℝ := Real.log (max p.1.natAbs p.2.natAbs : ℕ)
def eventually_bounded_family_relation_of_mem_adjoin (p : ℤ × ℤ) : ℚ × ℚ := (p.1, p.2)

namespace DenseRationalPlaceSystem
variable (A : DenseRationalPlaceSystem)
def homogeneous_gradient_estimate (ℓ : Nat.Primes) (y z : A.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => A.disjoint_average_norm_dist_bounds ℓ (y.step a ⊓ z.step (c - a)))).toReal
def local_subspace_mass (ℓ : Nat.Primes) {ι : Type} [Fintype ι] (S : A.M.Sub ι) (n : A.X ℓ) : ℝ :=
  (A.pl ℓ).T.relative_subobject_weight (A.disjoint_average_norm_dist_bounds ℓ S) n.pt.1
def prime_matrix_weight (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (n : A.X ℓ) : ℝ :=
  A.prime_subspace_weight ℓ t S - A.local_subspace_mass ℓ S n + A.local_subspace_mass ℓ (local_bound_matrix_image t S) n + A.local_subspace_mass ℓ (prime_degree_bounds_map_cast_int_matrix t S) n
structure LocalDivisorSpaces (A : DenseRationalPlaceSystem) where
  supp : Finset Nat.Primes
  n : ∀ ℓ, A.X ℓ
  compact_chart_density_gluing : ∀ ℓ, (A.pl ℓ).compact_chart_density_gluing (n ℓ) = 0
def prime_shift_pairing (ℓ : Nat.Primes) (u : ℤ) (y z : A.M.F) : ℝ :=
  Real.log ℓ * (A.pl ℓ).b y ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • z))
def local_exponent_sum_sub_correction (u : ℤ) (y z : A.M.F) : ℝ := ∑ᶠ ℓ : Nat.Primes, A.prime_shift_pairing ℓ u y z
structure IntegralUnimodularTuple (A : DenseRationalPlaceSystem) (k : ℕ) extends weighted_atlas_transform.Data_1 A.M k where
  exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std v)
  one : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1
  fin : ∀ v, A.type_a_weight_parity_condition (z v)
  H : ℕ
  bound : ∀ v, valued_linear_size (exists_factorial_unit_threshold_of_std v) ≤ H
variable {A}
def IntegralUnimodularTuple.u {k} (E : IntegralUnimodularTuple A k) (v : Fin k) (p : ℤ × ℤ) : ℤ := E.exists_factorial_unit_threshold_of_std v 0 0 * p.1 + E.exists_factorial_unit_threshold_of_std v 0 1 * p.2
def IntegralUnimodularTuple.IsValuationRingSpecialization {k} (E : IntegralUnimodularTuple A k) (P : Nat.Primes) (E' : weighted_atlas_transform.Data_1 (A.res P).M k) : Prop :=
  (∀ v, E'.g v = cast_int_matrix _ (E.exists_factorial_unit_threshold_of_std v)) ∧ (∀ v, E'.z v = A.map_105 P (E.z v)) ∧ E'.R = E.R
def LocalDivisorSpaces.triv (A : DenseRationalPlaceSystem) : LocalDivisorSpaces A := ⟨∅, fun ℓ => (A.pl ℓ).exists_fixed_tripotent_of_idempotent 0, fun ℓ => ((A.pl ℓ).filtration_projection_properties 0 0).2.1⟩
end DenseRationalPlaceSystem

namespace SubspaceDegree
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι κ : Type} [Fintype ι] [Fintype κ]
def D (y : A.M.F) : ℝ := -∫ a, d.deg (y.step a)
def compact_chart_density_gluing (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  d.deg S - d.deg (local_bound_matrix_image t S) - d.deg (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S) + A.local_component_lifting t S
def rational_matrix_weight_1 (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.compact_chart_density_gluing S (clear_matrix_denominators t) - Fin_101.eta_100 (M := A.M) (S.map t) * Real.log (rational_matrix_denominator t)
def finite_support_mul_log_norm (S₀ : A.M.Sub ι) (t : Matrix Unit ι ℚ) (S : A.M.Sub Unit) : ℝ := d.rational_matrix_weight_1 (S₀ ⊓ S.exi_108 t) t
def _root_.Ari_102.DenseRationalPlaceSystem.odd_block_subobject (z : A.M.F) (R : ℕ) : A.M.Sub (Fin (2 * R + 1)) :=
  weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun i => z.step (((i : ℕ) : ℝ) - R)
def _root_.Ari_102.rational_row_matrix (x : ℚ) (R : ℕ) : Matrix Unit (Fin (2 * R + 1)) ℚ := fun _ i => x ^ (((i : ℕ) : ℤ) - R)
def leading_derivative_estimate (y z : A.M.F) (R' R : ℕ) (x : ℚ) : ℝ :=
  ∑ i ∈ Finset.Ioc (-(R' : ℤ)) R', (d.finite_support_mul_log_norm (odd_block_subobject z R) (rational_row_matrix x R) (y.step i) -
    Fin_101.eta_100 (y.step i) * (z.mul_volume_ball_le_lintegral_of_circle_average * Real.log |(x : ℝ)|))
def local_divisor_weight_1 (ν : LocalDivisorSpaces A) (S : A.M.Sub ι) : ℝ := d.deg S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.local_subspace_mass ℓ S (ν.n ℓ)
def local_divisor_weight (ν : LocalDivisorSpaces A) (y : A.M.F) : ℝ := d.D y - ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
def profile_distance (y z : A.M.F) : ℝ :=
  d.D y + d.D z - d.D (y ⊞₂ z) - ∑' ℓ : Nat.Primes, Real.log ℓ * A.homogeneous_gradient_estimate ℓ y z

variable (C : ℝ)

def prime_measure_entropy_condition : Prop := ∀ (x : configuration_space prime_measure_index) δ θ (h : 0 < δ) (a : ℝ≥0), x.EventualResidueModel →
  A.type_a_weight_parity_condition (((A.F x).modular_transition δ θ h).prime_weight_bound_of_uniform_estimate a) ∧ d.D (((A.F x).modular_transition δ θ h).prime_weight_bound_of_uniform_estimate a) ≤ C * (isi_100 (A.F x) + δ)

def measure_bound_condition : Prop := ∀ y z δ R, 0 < δ → δ ≤ R → A.type_a_weight_parity_condition y → A.type_a_weight_parity_condition z → scale_radius_condition_1 y δ R → scale_radius_condition_1 z δ R →
  -(C * R * Real.log (2 * R / δ)) ≤ d.profile_distance y z

def local_divisor_weight_lower_bound_1 : Prop :=
  ∀ (B : ℕ) (I : Fin B → Finset prime_measure_index) (g : configuration_permutation_subgroup prime_measure_index) (ν : LocalDivisorSpaces A) (c : Nat.Primes → Fin B) (a : ℝ),
    Pairwise (fun i j => Disjoint (I i) (I j)) →
    (∀ ℓ ∈ ν.supp, ∀ h ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I (c ℓ))), (g * h * g⁻¹) • ν.n ℓ = ν.n ℓ) →
    (∀ i, ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) ProjectiveKobayashiChain.o * Real.log ℓ ≤ a) →
    ∀ y (R : ℕ), A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y R → -d.local_divisor_weight ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * isi_100 y.exists_maximal_ideal_of_valuation + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)

def unimodular_tuple_bound_of_coprime_pair : Prop := ∀ {k} (E : IntegralUnimodularTuple A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 → E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p) →
  d.D (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ≤ ∑ v, d.D (E.z v) + E.arithmetic_compatibility_of_three_comparisons ^ 2 * ht p + C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)

def _root_.Ari_102.prime_measure_bound (C : ℝ) (k R H : ℕ) : ℝ :=
  C * k ^ 3 * R ^ 2 * Real.log (2 * H) + C * (k * R) ^ 2 * Real.log (2 * k * R)

def prime_measure_condition_4 : Prop :=
  ∀ {k} (E : IntegralUnimodularTuple A k) (R : ℕ) (p : ℤ × ℤ) (ν : LocalDivisorSpaces A), (∀ v, E.R v = R) → IsCoprime p.1 p.2 →
    E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p) → (∀ ℓ ∈ ν.supp, ∀ v, ¬ ((ℓ : ℕ) : ℤ) ∣ E.u v p) →
    (ht p * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation ^ 2 - ∑ v, d.local_divisor_weight ν (E.z v) - prime_measure_bound C k R E.H -
        4 * k * R ^ 2 * ∑ v, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.local_exponent_sum_sub_correction (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) - d.local_divisor_weight ν (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) ∧
    (∀ v, A.local_exponent_sum_sub_correction (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) ≤
      ht p * isi_100 (E.z v).exists_maximal_ideal_of_valuation * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation + prime_measure_bound C k R E.H) ∧
    ∀ v₀, E.exists_factorial_unit_threshold_of_std v₀ = 1 → p.1.natAbs < p.2.natAbs →
      ht p * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation ^ 2 - ∑ v, d.local_divisor_weight ν (E.z v) - prime_measure_bound C k R E.H -
        4 * k * R ^ 2 * ∑ v with v ≠ v₀, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.local_exponent_sum_sub_correction (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) +
        d.leading_derivative_estimate (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v₀) (k * R) R (p.2 / p.1) - d.local_divisor_weight ν (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))

def prime_measure_integral_condition : Prop := ∀ {k} (E : IntegralUnimodularTuple A k), ∃ eventually_common_zero_condition : Nat.Primes → ℝ, (∀ P, 0 ≤ eventually_common_zero_condition P) ∧
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, eventually_common_zero_condition P * Real.log P ≤
    2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, d.D (E.z v) + C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons))) ∧
  ∀ P (E' : weighted_atlas_transform.Data_1 (A.res P).M k), E.IsValuationRingSpecialization P E' →
    (∀ (p : ℚ × ℚ) (p' : prime_field_alg_closure P × prime_field_alg_closure P), p ≠ 0 → p' ≠ 0 →
      isi_100 ((E'.h (A.res P).mass).exi_113 p') ^ 2 = isi_100 ((E.h A.mass).exi_113 p) ^ 2 + 2 * eventually_common_zero_condition P) ∧
    ∀ p : ℤ × ℤ, E'.uniform_polynomial_criterion (p.1, p.2) →
      dist (A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) (E'.exi_113 (p.1, p.2)) ^ 2 ≤ 4 * E.arithmetic_compatibility_of_three_comparisons * eventually_common_zero_condition P

def unimodular_tuple_pair_height_weight {k} (E : IntegralUnimodularTuple A k) (p : ℤ × ℤ) : ℝ :=
  C * (E.arithmetic_compatibility_of_three_comparisons + 1) ^ 2 * (∑ v, d.D (E.z v) + (E.arithmetic_compatibility_of_three_comparisons + 1) ^ 2 * (Real.log (2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1)) + ht p))

def pair_weight_bound_with_prime_errors : Prop := ∀ {k} (E : IntegralUnimodularTuple A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 →
  A.type_a_weight_parity_condition ((E.h A.mass).exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ∧ d.D ((E.h A.mass).exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ≤ d.unimodular_tuple_pair_height_weight C E p ∧
  ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.unimodular_tuple_pair_height_weight C E p) ∧
    ∀ P (E' : weighted_atlas_transform.Data_1 (A.res P).M k), E.IsValuationRingSpecialization P E' →
      dist (A.map_105 P ((E.h A.mass).exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) ((E'.h (A.res P).mass).exi_113 (p.1, p.2)) ^ 2 ≤ 4 * E.arithmetic_compatibility_of_three_comparisons * err P

def prime_measure_condition : Prop := ∀ {k} (E : IntegralUnimodularTuple A k), E.uniform_polynomial_criterion (0, 1) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
  (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
    ∑ v, d.D (E.z v) + C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) ∧
  ∀ (u : ℤ) (ℓ : Nat.Primes) (z' : A.M.F) (R' : ℕ), u ≠ 0 → E.uniform_polynomial_criterion (u, 1) → A.type_a_weight_parity_condition z' → weighted_atlas_transform.is_bounded_integral_filtration z' R' →
    padicValInt ℓ u * ((E.h A.mass).matrix_action_weight 1 z' R' - z'.mul_volume_ball_le_lintegral_of_circle_average * ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average) - 2 * R' * τ₀ ℓ ≤
      (A.pl ℓ).b (E.exi_113 (u, 1)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • z'))

def prime_measure_condition_10 : Prop :=
  ∀ (a b c : ℕ) (E : weighted_atlas_transform.Data_1 A.M 4) (R₀ R₁ : ℕ) (ν : LocalDivisorSpaces A), 1 ≤ a → a ≤ b → a + b = c →
    Nat.Coprime a b → 1 ≤ R₀ → 1 ≤ R₁ → (∀ v, A.type_a_weight_parity_condition (E.z v)) → E.R = ![R₀, R₀, R₀, R₁] →
    (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] →
    (∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
    -d.local_divisor_weight ν (E.z 3) + A.local_exponent_sum_sub_correction a (E.z 3) (E.z 0) + A.local_exponent_sum_sub_correction b (E.z 3) (E.z 1) + A.local_exponent_sum_sub_correction c (E.z 3) (E.z 2) +
        d.leading_derivative_estimate (E.z 3) (E.z 0) R₁ R₀ (c / a) ≤
      Real.log c * isi_100 (E.z 3).exists_maximal_ideal_of_valuation * isi_100 (E.exi_113 (1, -1)).exists_maximal_ideal_of_valuation + 9 * R₁ ^ 2 * Real.log c +
        (d.local_divisor_weight ν (E.z 0) + d.local_divisor_weight ν (E.z 1) + d.local_divisor_weight ν (E.z 2)) - d.local_divisor_weight ν (E.exi_113 (1, -1)) +
        C * E.arithmetic_compatibility_of_three_comparisons ^ 3 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons)

structure UniformBoxBounds : Prop where
  nonneg : 0 ≤ C
  differential_height_data_of_coordinates_2 : d.prime_measure_entropy_condition C
  box : d.measure_bound_condition C
  prime_set_condition_8 : d.local_divisor_weight_lower_bound_1 C
  log_bound_5 : d.unimodular_tuple_bound_of_coprime_pair C
  log_measure_condition : d.prime_measure_condition_4 C
  goodReduction : d.prime_measure_integral_condition C
  node : d.pair_weight_bound_with_prime_errors C
  submodule_le_of_prime_scale : d.prime_measure_condition C
  natural_parameter_condition : d.prime_measure_condition_10 C

def _root_.Ari_102.DenseRationalPlaceSystem.is_scale_bounded_sequence (A : DenseRationalPlaceSystem) (lam : ℕ → ℕ) (c : ℕ) (y : ℕ → A.M.F) : Prop :=
  ∀ J, A.type_a_weight_parity_condition (y J) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y J) (c * lam J)

structure UltrafilterValuationData (𝒰 : Ultrafilter ℕ) (u lam : ℕ → ℕ) where
  𝔏 : Type
  [rk : CompleteValuedLattice 𝔏]
  v : Place_1 𝔏
  cls : (ℕ → A.M.F) → Mri_100 𝔏
  mv : (ℕ → configuration_permutation_subgroup prime_measure_index) →* (v.T.toCommensurableSublatticeFamily.X ≃ᵢ v.T.toCommensurableSublatticeFamily.X)
  mul_vec_apply_mem_subring : ∀ g, ∀ n ∈ v.B, mv g n ∈ v.B
  chart_density_transport : ∀ g n, v.compact_chart_density_gluing (mv g n) = v.compact_chart_density_gluing n
  reindex_subspace_sequence_eq : ∀ g, mv g ProjectiveKobayashiChain.o = ProjectiveKobayashiChain.o
  tendsto_normalized_bilinear_form : ∀ c y z, A.is_scale_bounded_sequence lam c y → A.is_scale_bounded_sequence lam c z →
    Tendsto (fun J => matrix_family_bilinear_form (y J) (z J) / (lam J : ℝ) ^ 2) 𝒰 (𝓝 (matrix_family_bilinear_form (cls y) (cls z)))
  tendsto_normalized_action : ∀ c y, A.is_scale_bounded_sequence lam c y → Tendsto (fun J => (y J).mul_volume_ball_le_lintegral_of_circle_average / lam J) 𝒰 (𝓝 (cls y).mul_volume_ball_le_lintegral_of_circle_average)
  scaled_limit_add : ∀ c y z, A.is_scale_bounded_sequence lam c y → A.is_scale_bounded_sequence lam c z → cls (fun J => y J ⊞₂ z J) = cls y ⊞₂ cls z
  tendsto_scaled_dist_smul : ∀ c y z (ξ : ℝ≥0), A.is_scale_bounded_sequence lam c y → A.is_scale_bounded_sequence lam c z →
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) 𝒰 (𝓝 (dist (ξ • cls y) (cls z)))
  equivariant_permutation : ∀ c y (g : ℕ → configuration_permutation_subgroup prime_measure_index), A.is_scale_bounded_sequence lam c y →
    v.exists_fixed_tripotent_of_idempotent (cls fun J => A.toNormalizedMeasureAction.aeval_preserves_congruence (g J) (y J)) = mv g (v.exists_fixed_tripotent_of_idempotent (cls y))
  pairing_action_invariant : ∀ c y (g : ℕ → configuration_permutation_subgroup prime_measure_index) n, A.is_scale_bounded_sequence lam c y →
    v.b (cls fun J => A.toNormalizedMeasureAction.aeval_preserves_congruence (g J) (y J)) (mv g n) = v.b (cls y) n
  local_measure_condition_3 : ∀ (c : ℕ) (y z : ℕ → A.M.F) (R' R : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ≥0),
    (∀ J, A.type_a_weight_parity_condition (y J) ∧ A.type_a_weight_parity_condition (z J) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y J) (R' J) ∧ weighted_atlas_transform.is_bounded_integral_filtration (z J) (R J) ∧
      R' J ≤ c * lam J ∧ R J ≤ c * lam J ∧ 1 ≤ |x J|) →
    Tendsto (fun J => Real.log |(x J : ℝ)| / Real.log (u J)) 𝒰 (𝓝 ξ) →
    Tendsto (fun J => d.leading_derivative_estimate (y J) (z J) (R' J) (R J) (x J) / ((lam J : ℝ) ^ 2 * Real.log (u J))) 𝒰
      (𝓝 (v.b (cls y) (v.exists_fixed_tripotent_of_idempotent (ξ • cls z))))
  subspace_filter_bound : ∀ c y z (κ : ℝ), A.is_scale_bounded_sequence lam c y → A.is_scale_bounded_sequence lam c z →
    (∀ᶠ J in (𝒰 : Filter ℕ), d.profile_distance (y J) (z J) ≤ κ * ((lam J : ℝ) ^ 2 * Real.log (u J))) →
    ∀ n ∈ v.B, v.compact_chart_density_gluing n = 0 → v.b (cls y) n + v.b (cls z) n - κ ≤ v.b (cls y ⊞₂ cls z) n

attribute [instance] UltrafilterValuationData.rk

end SubspaceDegree
end Ari_102
