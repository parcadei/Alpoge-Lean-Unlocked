import P.UnimodularTupleDegreeLowerBound_M06702

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def number_field_prime_condition_3 : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (s : A.F) (j : ℕ), 2 ≤ k → E.uniform_polynomial_criterion (s, 1) →
    E.map_111 (j + 1) ≤ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun i : Fin (j + 1) =>
      (E.exi_113 (s, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - (i : ℕ) * k)).map (weighted_atlas_transform.symmetric_power_matrix !![1, -s; 0, 1] (j + 1))

def has_density_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (ℓ : Nat.Primes) (s u : A.Pol_101) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
    E.uniform_polynomial_criterion (0, 1) → E.uniform_polynomial_criterion ((s : A.F), 1) →
    (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)))
      (A.B.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 ((s : A.F), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.exi_101 ℓ).T.o) ≤
      A.B.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1))

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
