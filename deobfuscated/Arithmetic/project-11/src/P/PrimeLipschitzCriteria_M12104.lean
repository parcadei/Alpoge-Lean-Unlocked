import P.ExistsThresholdForLogBound_M45441
import P.ScaleRadiusOneIff_M73340
import P.EventuallyPrimeBound_M62650
import P.OneLeHeight_M51952
import P.MapLeOfEntrywiseLe_M90125
import P.DisjointAverageNormDistBounds_M28661
import P.RepresentsUltralimitScalarAction_M84128
import P.CompactChartDensityGluing_M24585
import P.LocalPairWeight_M99433

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.PrimeCounting_1
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

def masked_submodule_weight (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ :=
  d.deg T + Real.log q * A.local_subspace_mass q T n

def prime_fiber_weight (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ :=
  d.D y - Real.log q * (A.pl q).b y n

def local_subspace_distance_1 (A : DenseRationalPlaceSystem) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  PrimeIndexedFamilies.rational_place_distance A U U' - Real.log q * A.prime_local_discrepancy q U U'

def unimodular_tuple_height {k : ℕ} (E : IntegralUnimodularTuple A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.exi_113 (0, 1)) + 186 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)

abbrev permute_subspace (A : DenseRationalPlaceSystem) (g : configuration_permutation_subgroup prime_measure_index) (T : A.M.Sub Unit) : A.M.Sub Unit :=
  (A.act.hom g).app Unit T

def prime_place_weight {A : DenseRationalPlaceSystem} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).exists_fixed_tripotent_of_idempotent x) - matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation

def prime_lattice_reindexing_condition : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (k : ℕ) (E : IntegralUnimodularTuple A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
    (u : ℤ) ∣ s → E.uniform_polynomial_criterion (0, 1) → E.uniform_polynomial_criterion ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * PrimeIndexedFamilies.local_pair_weight_1 A u G ((E.exi_113 (0, 1)).step a) ((E.exi_113 ((s : ℚ), 1)).step ((a : ℝ) -
          G * k)) ≤
        unimodular_tuple_height d E

def prime_lattice_height_condition : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (q : Nat.Primes) (g : configuration_permutation_subgroup prime_measure_index) (n : A.X q),
    (∀ T, A.local_subspace_mass q (permute_subspace A g T) (g • n) = A.local_subspace_mass q T n) ∧
    (∀ T, A.GeneratedSublattice T → masked_submodule_weight d q (g • n) (permute_subspace A g T) = masked_submodule_weight d q n T) ∧
    (∀ y, A.type_a_weight_parity_condition y → prime_fiber_weight d q (g • n) (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = prime_fiber_weight d q n y) ∧
    ∀ y z, A.homogeneous_gradient_estimate q (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) (A.toNormalizedMeasureAction.aeval_preserves_congruence g z) = A.homogeneous_gradient_estimate q y z

def prime_norm_condition_2 : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).compact_chart_density_gluing n = 0 →
    (A.pl q).compact_chart_density_gluing n' = 0 →
    (∀ T, |masked_submodule_weight d q n T - masked_submodule_weight d q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |prime_fiber_weight d q n y - prime_fiber_weight d q n' y| ≤ Real.log q * (isi_100 y.exists_maximal_ideal_of_valuation * dist n n')) ∧
    (∀ S T : A.M.Sub Unit, |A.local_subspace_mass q S n - A.local_subspace_mass q T n| ≤ √(Con_101.is_term_conditional_prod S T) * dist n ProjectiveKobayashiChain.o) ∧
    (∀ y, A.type_a_weight_parity_condition y → -prime_fiber_weight d q n y ≤ Real.log q * dist n ProjectiveKobayashiChain.o * isi_100 y.exists_maximal_ideal_of_valuation) ∧
    ∀ y w : A.M.F, prime_fiber_weight d q ((A.pl q).exists_fixed_tripotent_of_idempotent w) y ≤ d.D y - Real.log q * matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation w.exists_maximal_ideal_of_valuation

def prime_generator_depth_condition : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (q : Nat.Primes) (n : A.X q), (A.pl q).compact_chart_density_gluing n = 0 →
    (∀ (T : A.M.Sub Unit) (c : ℝ≥0),
      prime_fiber_weight d q n (c • Mri_100.algebraic_independent_of_adjoin_eq_top T) = -(c * masked_submodule_weight d q n T)) ∧
    ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.measure_bound_condition C → 1 ≤ R → A.type_a_weight_parity_condition y → A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration y R →
      weighted_atlas_transform.is_bounded_integral_filtration z R →
      prime_fiber_weight d q n (y ⊞₂ z) ≤
        prime_fiber_weight d q n y + prime_fiber_weight d q n z + C * R * Real.log (2 * R)

def residue_value_join_meet_inequality : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (q : Nat.Primes) (n : A.X q)
    (S T : A.M.Sub Unit), A.GeneratedSublattice S → A.GeneratedSublattice T → 0 ≤ local_subspace_distance_1 A q S T ∧
    masked_submodule_weight d q n S + masked_submodule_weight d q n T + local_subspace_distance_1 A q S T ≤
      masked_submodule_weight d q n (S ⊔ T) + masked_submodule_weight d q n (S ⊓ T) + 4

def prime_residual_independence_condition : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
    (A.pl q).compact_chart_density_gluing n = 0 → A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y R → 0 < L →
    A.type_a_weight_parity_condition (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) ∧
    weighted_atlas_transform.is_bounded_integral_filtration (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
    d.D (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧
    isi_100 (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).exists_maximal_ideal_of_valuation ≤ isi_100 y.exists_maximal_ideal_of_valuation ∧
    (∀ P, A.map_105 P (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) =
      number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) (A.map_105 P y)) ∧ ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
      prime_fiber_weight d q n (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) - prime_fiber_weight d q n y ≤
        L * masked_submodule_weight d q n (y.step c)

def prime_local_integrality_condition : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (_ : SubspaceDegree A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.GeneratedSublattice U → A.GeneratedSublattice U' →
    (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → PrimeIndexedFamilies.local_pair_weight_1 A m φ U U' ≤ PrimeIndexedFamilies.local_pair_weight_1
        A m φ' U U') ∧
    (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m → PrimeIndexedFamilies.local_pair_weight_1 A m φ (U ⊔
        U') V ≤
          PrimeIndexedFamilies.local_pair_weight_1 A m φ U V + PrimeIndexedFamilies.local_pair_weight_1 A m φ U' V + local_subspace_distance_1 A q U
              U' ∧
        PrimeIndexedFamilies.local_pair_weight_1 A m φ V (U ⊓ U') ≤
          PrimeIndexedFamilies.local_pair_weight_1 A m φ V U + PrimeIndexedFamilies.local_pair_weight_1 A m φ V U' + local_subspace_distance_1 A q U
              U') ∧
    ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
      Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
      ∑ f, (Real.log (m f) * φ f * Con_101.rel U U' - PrimeIndexedFamilies.local_pair_weight_1 A (m f) (φ f) U U') ≤
        local_subspace_distance_1 A q U U'

def prime_period_derivation_condition : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (g : configuration_permutation_subgroup prime_measure_index) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
    PrimeIndexedFamilies.local_pair_weight_1 A m φ (permute_subspace A g U) (permute_subspace A g U') = PrimeIndexedFamilies.local_pair_weight_1
        A m φ U U'

def finite_prime_lattice_condition : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (q : Nat.Primes) (x Θ T : A.M.F),
    (A.pl q).b T ((A.pl q).exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation - isi_100 T.exists_maximal_ideal_of_valuation * √(2 * prime_place_weight q Θ x) ≤
      (A.pl q).b T ((A.pl q).exists_fixed_tripotent_of_idempotent (x ⊞₂ Θ))

def finite_prime_distance_condition : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (_ : SubspaceDegree A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ)
    (m : ℝ≥0), A.type_a_weight_parity_condition w → A.type_a_weight_parity_condition Θ → weighted_atlas_transform.is_bounded_integral_filtration w R → weighted_atlas_transform.is_bounded_integral_filtration Θ R → 0 < N →
    prime_place_weight q (m • Θ) (m • w) ≤ m * (A.homogeneous_gradient_estimate q ((N : ℝ≥0) • w) Θ + m * isi_100 Θ.exists_maximal_ideal_of_valuation ^ 2 / (2 * N))

structure PrimeLipschitzCriteria : Prop where
  unimodular_tuple_condition : prime_lattice_reindexing_condition
  intermediate_field_valuation_spec : prime_lattice_height_condition
  lipschitz : prime_norm_condition_2
  large_parameter_bound_add : prime_generator_depth_condition
  prime_index_condition_5 : residue_value_join_meet_inequality
  prime_residual_independence_condition_holds : prime_residual_independence_condition
  local_pair_weight_1 : prime_local_integrality_condition
  finite_prime_property : prime_period_derivation_condition
  difference_eq_sum_self_pairings : finite_prime_lattice_condition
  prime_place_weight : finite_prime_distance_condition

end ExplicitBounds_1.PrimeCounting_1
