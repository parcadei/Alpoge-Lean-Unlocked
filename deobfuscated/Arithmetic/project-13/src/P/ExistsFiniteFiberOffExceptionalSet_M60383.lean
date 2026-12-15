import P.PolynomialAtlasHypotheses_M50986
import P.IntegralDifferentialBasis_M38895
import P.FieldRangeLeOfRatiosGenerate_M39727
import P.PrimeIdealExtensionStep_M55885

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply incidence_update FilteredValuationUnit)

namespace MaskedCoefficientBounds
variable (A : MaskedCoefficientBounds)
def ProbabilityAction (R : ℕ) (D : ℝ) (y : A.M.F) : Prop := A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y R ∧ A.D y ≤ D
def rooted_direction_relation (f : A.IntegralFieldRealization → ℝ) (g : Nat.Primes → ℝ) : Prop :=
  (∀ P, 0 ≤ f P) ∧ ∀ (P : Nat.Primes) (s : Finset (A.Pol_101 →+* witt_vector_ring P)), ∑ τ ∈ s, f ⟨P, τ⟩ ≤ A.dim * g P
structure FixedPairDecomposition (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F) where
  E : A.B.IntegralUnimodularTuple k
  exists_factorial_unit_threshold_of_std : ∀ v, E.exists_factorial_unit_threshold_of_std v = PrimeResidues_4.prime_ideal_extension_step (N v)
  scaled_pair_sum : ∀ v, E.z v = z v
  range : ∀ v, E.R v = R
  bounded_weight_decomposition : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H
variable {A} in
def FixedPairDecomposition.exi_113 {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z) (s : A.Pol_101) :
    A.M.F :=
  C.E.exi_113 ((s : A.F), 1)
end MaskedCoefficientBounds

def prime_weight_threshold_condition (g : Nat.Primes → ℝ) (X : ℝ) : Prop :=
  (∀ P, 0 ≤ g P) ∧ ∀ s : Finset Nat.Primes, ∑ P ∈ s, g P * Real.log (P : ℕ) ≤ X
def prime_counting_scale (c : ℝ) (k R H : ℕ) : ℝ := c * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R))

variable (A : MaskedCoefficientBounds) (c : ℝ)
structure WeightedBoxBounds : Prop where
  box : ∀ (y z : A.M.F) (R : ℕ), 1 ≤ R → A.type_a_weight_parity_condition y → A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration y R → weighted_atlas_transform.is_bounded_integral_filtration z R →
    prime_weight_threshold_condition (fun ℓ => A.B.homogeneous_gradient_estimate ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + c * R * Real.log (2 * R)) ∧
    A.rooted_direction_relation (fun P => dist (A.map_105 P (y ⊞₂ z)) (A.map_105 P y ⊞₂ A.map_105 P z) ^ 2)
        (fun ℓ => 8 * R * A.B.homogeneous_gradient_estimate ℓ y z) ∧
    A.rooted_direction_relation (fun P => matrix_family_bilinear_form (A.map_105 P y) (A.map_105 P z) - matrix_family_bilinear_form y z) (fun ℓ => 4 * R * A.B.homogeneous_gradient_estimate ℓ y z)
  sup : ∀ U U' : A.M.Sub Unit, A.GeneratedSublattice U → A.GeneratedSublattice U' →
    prime_weight_threshold_condition (fun ℓ => A.B.prime_local_discrepancy ℓ U U') (4 - A.finrank_adjoin_le_card_of_galois_labels U - A.finrank_adjoin_le_card_of_galois_labels U') ∧
    A.finrank_adjoin_le_card_of_galois_labels U + A.finrank_adjoin_le_card_of_galois_labels U' - 4 ≤ A.finrank_adjoin_le_card_of_galois_labels (U ⊔ U') ∧ A.finrank_adjoin_le_card_of_galois_labels U + A.finrank_adjoin_le_card_of_galois_labels U' - 4 ≤ A.finrank_adjoin_le_card_of_galois_labels (U ⊓ U') ∧
    A.rooted_direction_relation (fun P => Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error P (U ⊔ U')) (A.dist_le_of_rare_residue_error P U ⊔ A.dist_le_of_rare_residue_error P U'))
        (fun ℓ => A.B.prime_local_discrepancy ℓ U U') ∧
    A.rooted_direction_relation (fun P => Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error P (U ⊓ U')) (A.dist_le_of_rare_residue_error P U ⊓ A.dist_le_of_rare_residue_error P U'))
        (fun ℓ => A.B.prime_local_discrepancy ℓ U U')
  step : ∀ (y : A.M.F) (R : ℕ) (l : ℤ), A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y R → -A.finrank_adjoin_le_card_of_galois_labels (y.step l) ≤ A.D y
  ext : ∀ (y : A.A₀.M.F) (R : ℕ), A.A₀.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y R → A.ProbabilityAction R (A.d₀.D y) (A.B.extend_derivation_fraction_field y)

structure ResidueActionInvariance : Prop where
  inv : ∀ (q : Nat.Primes) (g : configuration_permutation_subgroup) (n : A.X q),
      (∀ T, A.GeneratedSublattice T → A.projective_residue_value q (g • n) (A.exists_bounded_metric_extension g T) = A.projective_residue_value q n T) ∧
    ∀ y, A.type_a_weight_parity_condition y → A.prime_local_weight_1 q (g • n) (g • y) = A.prime_local_weight_1 q n y
  exists_eval_growth_lipschitz : ∀ (q : Nat.Primes) (n n' : A.X q), (A.exi_101 q).compact_chart_density_gluing n = 0 → (A.exi_101 q).compact_chart_density_gluing n' = 0 →
    (∀ T, |A.projective_residue_value q n T - A.projective_residue_value q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.prime_local_weight_1 q n y - A.prime_local_weight_1 q n' y| ≤ Real.log q * (isi_100 y.exists_maximal_ideal_of_valuation * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.local_subspace_mass q S n - A.B.local_subspace_mass q T n| ≤ √(Con_101.is_term_conditional_prod S T) * dist n ProjectiveKobayashiChain.o
  ind : ∀ (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.exi_101 q).compact_chart_density_gluing n = 0 →
    A.prime_local_weight_1 q n (x • Mri_100.algebraic_independent_of_adjoin_eq_top T) = -(x * A.projective_residue_value q n T)
  box : ∀ (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.exi_101 q).compact_chart_density_gluing n = 0 → 1 ≤ R →
      A.type_a_weight_parity_condition y → A.type_a_weight_parity_condition z →
    weighted_atlas_transform.is_bounded_integral_filtration y R → weighted_atlas_transform.is_bounded_integral_filtration z R → A.prime_local_weight_1 q n (y ⊞₂ z) ≤
        A.prime_local_weight_1 q n y + A.prime_local_weight_1 q n z + c * R * Real.log (2 * R)
  configuration_mem_of_cases : ∀ (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.GeneratedSublattice S → A.GeneratedSublattice T → 0 ≤
      A.B.prime_local_pairing q S T ∧
    A.projective_residue_value q n S + A.projective_residue_value q n T + A.B.prime_local_pairing q S T ≤ A.projective_residue_value q n (S ⊔ T) + A.projective_residue_value q n (S ⊓ T) + 4
  weight_sequence_bounds : ∀ (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.exi_101 q).compact_chart_density_gluing n = 0 →
      A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y R →
    0 < L → A.ProbabilityAction (R + L) (A.D y) (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) ∧
    isi_100 (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).exists_maximal_ideal_of_valuation ≤ isi_100 y.exists_maximal_ideal_of_valuation ∧
    (∀ P, A.map_105 P (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) =
        number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) (A.map_105 P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.prime_local_weight_1 q n (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) - A.prime_local_weight_1 q n y ≤ L * A.projective_residue_value q n (y.step l)
  difference_eq_sum_self_pairings : ∀ (q : Nat.Primes) (x Θ T : A.M.F), (A.exi_101 q).b T ((A.exi_101 q).exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation -
    isi_100 T.exists_maximal_ideal_of_valuation * √(2 * A.B.prime_place_weight q Θ x) ≤ (A.exi_101 q).b T ((A.exi_101 q).exists_fixed_tripotent_of_idempotent (x ⊞₂ Θ))
  cross : ∀ (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.type_a_weight_parity_condition w → A.type_a_weight_parity_condition Θ →
      weighted_atlas_transform.is_bounded_integral_filtration w R → weighted_atlas_transform.is_bounded_integral_filtration Θ R →
    0 < N → A.B.prime_place_weight q (m • Θ) (m • w) ≤
        m * (A.B.homogeneous_gradient_estimate q ((N : ℝ≥0) • w) Θ + m * isi_100 Θ.exists_maximal_ideal_of_valuation ^ 2 / (2 * N))

structure LocalLogBounds : Prop where
  le : ∀ (q : Nat.Primes) (a : A.Pol_101) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.prime_pair_weight_2 q a U U' ∧ A.B.prime_pair_weight_2 q a U U' ≤ log_residue_norm a * Con_101.rel U U'
  exi_200 : ∀ (q : Nat.Primes) (a : A.Pol_101) (U U' h_arg_1029 : A.M.Sub Unit), a ≠ 0 →
    A.B.prime_pair_weight_2 q a U h_arg_1029 ≤ A.B.prime_pair_weight_2 q a U U' + A.B.prime_pair_weight_2 q a U' h_arg_1029
  index : ∀ (q : Nat.Primes) (a : A.Pol_101) (U U' V : A.M.Sub Unit), a ≠ 0 → A.GeneratedSublattice U → A.GeneratedSublattice U' →
    A.B.prime_pair_weight_2 q a (U ⊔ U') V ≤ A.B.prime_pair_weight_2 q a U V + A.B.prime_pair_weight_2 q a U' V + A.B.prime_local_pairing q U U' ∧
    A.B.prime_pair_weight_2 q a V (U ⊓ U') ≤ A.B.prime_pair_weight_2 q a V U + A.B.prime_pair_weight_2 q a V U' + A.B.prime_local_pairing q U U' ∧
    prime_integral_weight q a * Con_101.rel U U' - A.B.prime_pair_weight_2 q a U U' ≤ A.B.prime_local_pairing q U U'

structure Bou_101 : Prop where
  exists_of_small_exception : ∀ (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.type_a_weight_parity_condition (z v) ∧ weighted_atlas_transform.is_bounded_integral_filtration (z v) R) → Nonempty (A.FixedPairDecomposition k R H N z)
  height : ∀ {k R H N z} (C : A.FixedPairDecomposition k R H N z) (s : A.Pol_101), (∀ v, s ≠ N v) → A.ProbabilityAction (k * R)
    (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * lie_hom_of_commutator s + 2 *
        (k * R) * number_field_prime_constant A.F + prime_counting_scale c k R H) (C.exi_113 s)
  red : ∀ {k R H N z} (C : A.FixedPairDecomposition k R H N z), ∃ (f : A.IntegralFieldRealization → ℝ) (g : Nat.Primes → ℝ), A.rooted_direction_relation f g ∧
    prime_weight_threshold_condition g (2 * (k * R) * (∑ v, A.D (z v) + prime_counting_scale c k R H)) ∧ ∀ (P : A.IntegralFieldRealization) (s : A.Pol_101),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : witt_vector_ring P.1))) → dist (A.map_105 P (C.exi_113 s))
        (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) (fun v => A.map_105 P (z v))
                 (witt_to_projective_point (P.2 s))) ^ 2 ≤ 4 * (k * R) * f P
  local_exponent_sum_sub_correction : ∀ {k R H N z} (C : A.FixedPairDecomposition k R H N z) (u : ℕ), 0 < u → (∀ v, N v < 0) → A.D (C.exi_113 u) ≤
      ∑ v, A.D (z v) +
    Real.log u * (isi_100 (C.exi_113 u).exists_maximal_ideal_of_valuation * (∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation - isi_100 (C.exi_113 u).exists_maximal_ideal_of_valuation)) +
        (k + 1) * prime_measure_bound c k R H
  step : ∀ {k R H N z} (C : A.FixedPairDecomposition k R H N z), 2 ≤ k → (∀ v, N v < 0) → ∃ g : Nat.Primes → ℝ,
    prime_weight_threshold_condition g (∑ v, A.D (z v) + prime_counting_scale c k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.exi_113 0))
          ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.exi_113 ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)
  level : ∀ {k R H N z} (C : A.FixedPairDecomposition k R H N z) (q : Nat.Primes) (s u : A.Pol_101) (G L : ℕ) (a₀ : ℤ), 2 ≤
      k → s ≠ 0 → u ∣ s →
    (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.prime_pair_weight_2 q (u ^ G) ((C.exi_113 0).step a) ((C.exi_113 s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.exi_113 0) + prime_counting_scale c k R H

structure EquivariantRadialContraction : Prop where
  nonneg : 0 ≤ c
  box : WeightedBoxBounds A c
  twist : ResidueActionInvariance A c
  len : LocalLogBounds A
  has_100 : Bou_101 A c

def number_field_prime_condition_28 : Prop := ∀ A : MaskedCoefficientBounds, EquivariantRadialContraction A 2000

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
