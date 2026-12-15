import P.IntegralFiltrationAtInfty_M29951

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def affine_function_ratio {A : MaskedCoefficientBounds} {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (v : Fin k) (p : ℤ × ℤ) : ℤ :=
  E.exists_factorial_unit_threshold_of_std v 0 0 * p.1 + E.exists_factorial_unit_threshold_of_std v 0 1 * p.2

def hilbert_growth_and_card_bound (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (cast_int_matrix A.F t)) +
    A.B.local_component_lifting t S

def prime_place_condition_2 : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (p : ℤ × ℤ) (j : ℕ), IsCoprime p.1 p.2 →
      E.uniform_polynomial_criterion ((p.1 : A.F), (p.2 : A.F)) →
    j < 2 * E.arithmetic_compatibility_of_three_comparisons →
    hilbert_growth_and_card_bound A (E.map_111 (j + 1)) (weighted_atlas_transform.binary_monomial_row p (j + 1)) ≤
      j * ht p * Fin_101.eta_100 ((E.exi_113 ((p.1 : A.F), (p.2 : A.F))).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)) + 3 * scaled_observable_preserves_invariant_tensors
          (4 * E.arithmetic_compatibility_of_three_comparisons + 1)

def arithmetic_prime_hypothesis : Prop :=
  ∀ (A : MaskedCoefficientBounds) (p : ℤ × ℤ) {e : ℕ} (S : A.M.Sub (Fin e)), IsCoprime p.1 p.2 →
      A.B.toNormalizedMeasureAction.GeneratedSublattice S →
    A.dg.deg (S.map (cast_int_matrix A.F (weighted_atlas_transform.linear_form_mul_matrix p.2 (-p.1) e))) ≤
        A.dg.deg S - Fin_101.eta_100 S * ht p + 2 * scaled_observable_preserves_invariant_tensors (2 * e + 1)

def padic_weighted_pairing_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (ℓ : Nat.Primes) (p : ℤ × ℤ) (v : Fin k) (e : ℕ),
    E.uniform_polynomial_criterion ((p.1 : A.F), (p.2 : A.F)) →
    (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * padicValInt ℓ (affine_function_ratio E v p) *
        Fin_101.eta_100 ((E.map_111 e).map (cast_int_matrix A.F (weighted_atlas_transform.binary_monomial_row p e))) -
      A.B.local_subspace_mass ℓ ((E.map_111 e).map (cast_int_matrix A.F (weighted_atlas_transform.binary_monomial_row p e)))
        ((A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ (affine_function_ratio E v p) : ℝ≥0) • E.z v)) ≤
    (A.B.local_matrix_error ℓ (weighted_atlas_transform.binary_monomial_row p e) (E.map_111 e)).toReal

def hilbert_growth_prime_splitting_condition : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes) (j : ℕ),
      IsCoprime p.1 p.2 →
    E.uniform_polynomial_criterion ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.map_111 (j + 1)) - A.dg.deg (E.map_111 j) + Fin_101.eta_100 (E.map_111 j) * ht p - 2 * scaled_observable_preserves_invariant_tensors (2 * j + 1) +
        (∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (affine_function_ratio E v p) * Real.log ℓ) *
          Fin_101.eta_100 ((E.exi_113 ((p.1 : A.F), (p.2 : A.F))).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)) -
        ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.local_subspace_mass ℓ
            ((E.exi_113 ((p.1 : A.F), (p.2 : A.F))).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j))
          ((A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ (affine_function_ratio E v p) : ℝ≥0) • E.z v)) -
        hilbert_growth_and_card_bound A (E.map_111 (j + 1)) (weighted_atlas_transform.binary_monomial_row p (j + 1)) ≤
      A.finrank_adjoin_le_card_of_galois_labels ((E.exi_113 ((p.1 : A.F), (p.2 : A.F))).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j))

def weighted_log_prime_sum_lower_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes),
      IsCoprime p.1 p.2 →
    E.uniform_polynomial_criterion ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) + ht p * (isi_100 (E.exi_113 ((p.1 : A.F), (p.2 : A.F))) ^ 2 - E.arithmetic_compatibility_of_three_comparisons ^ 2) +
        (E.arithmetic_compatibility_of_three_comparisons + (E.exi_113 ((p.1 : A.F), (p.2 : A.F))).mul_volume_ball_le_lintegral_of_circle_average) *
          ∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (affine_function_ratio E v p) * Real.log ℓ -
        200 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.exi_101 ℓ).b (E.exi_113 ((p.1 : A.F), (p.2 : A.F)))
          ((A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ (affine_function_ratio E v p) : ℝ≥0) • E.z v)) -
        A.D (E.exi_113 ((p.1 : A.F), (p.2 : A.F)))

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
