module
public import P.ExistsAlgClosedValuationExtension_M66040

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.translated_modular_norm

def number_field_polynomial_condition_17 : Prop :=
  ∀ q s l m κ d r k : ℕ, arithmetic_parameter_condition q s l m κ → 1 ≤ d → 3 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → theta_table_size d q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ L : BlowupSequenceOpenCover p (PrimeLocalAnalysis.padic_matrix_set_transform p) d q, ∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ e : Fin d → ℕ, disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (∏ i, X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ e i) ∈
        weighted_polynomial_subspaces p (PrimeLocalAnalysis.padic_matrix_set_transform p) d r m k (L.witt_constraint_polynomials r (arithmetic_growth_bound q m)) τ (recursive_weight_bound_1 d q r s l m κ τ)
          (geometric_stage_bound d q s l m κ) (d + 1)


def bivariate_specialization {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R := aeval ![1, Polynomial.X] G

def witt_linear_factorization_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (eval_bivariate G 0 1) →
    ∀ (h_loc_24364 : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (u w : Polynomial (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))), IsUnit h_loc_24364 →
      u * bivariate_specialization G + w * Polynomial.derivative (bivariate_specialization G) = Polynomial.C h_loc_24364 →
      ∃ θ : Fin q → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (eval_bivariate G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

section Field
variable {F : Type} [Field F] [NumberField F]

structure AuxiliaryPolynomialRelations_1 (d q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (h o A N : ℝ)
    (z : SevenIndexConstraint r → 𝓞 F) : Prop where
  rel : ∀ i, eval z (rational_shadow_estimate (𝓞 F) r K' G s₀ n₀ M i) = 0
  exists_homogeneous_substitution : G.IsHomogeneous q
  coeff : ∀ i, lie_hom_of_commutator (G.coeff i) ≤ o
  scaled_ball_mean_le_integral : ∃ (h_loc_24364 : 𝓞 F) (u w : Polynomial (𝓞 F)), Δ = eval_bivariate G 0 1 * h_loc_24364 ∧
    u * bivariate_specialization G + w * Polynomial.derivative (bivariate_specialization G) = Polynomial.C h_loc_24364
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ Δ ≠ 0 ∧ z SevenIndexConstraint.auxiliary_variable_polynomial_transform ≠ 0
  const : r * derivation_finset_prod s₀ ≤ o ∧ derivation_finset_prod n₀ ≤ o ∧ derivation_finset_prod M ≤ o ∧ lie_hom_of_commutator Δ ≤ o
  small : 0 ≤ o ∧ o ≤ h
  point : lie_hom_of_commutator (z SevenIndexConstraint.auxiliary_variable_polynomial_transform) ≤ h + o ∧ lie_hom_of_commutator (z SevenIndexConstraint.exists_common_polynomial_denominator) ≤ h + o
  norm_a : d * (h - o) ≤ derivation_finset_prod (Algebra.norm ℤ (z SevenIndexConstraint.auxiliary_variable_polynomial_transform))
  mean : 0 ≤ A ∧ A ≤ q * h + o
  beta : lie_hom_of_commutator (z SevenIndexConstraint.beta) ≤ (q * h - A + o) / r
  core : lie_hom_of_commutator (z SevenIndexConstraint.exists_quartic_duplication_matrix) ≤ A + o
  lead : d * (K' * (h - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤ derivation_finset_prod (Algebra.norm ℤ (z SevenIndexConstraint.lead))
  all : ∀ x, lie_hom_of_commutator (z x) ≤ (2 * K' + 9 * d * q) * h

end Field

def is_field_bound (cF : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d q r K' : ℕ), Module.finrank ℚ F = d → 3 ≤ q → 2 ≤ r →
    ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, 0 ≤ B → (∀ i, lie_hom_of_commutator (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → eval_bivariate G a b ≠ 0 →
      cF d q r * (number_field_log_bound F + B) ≤ AbcStatement_1.ht ((a : F) / b) →
      ∃ (h : ℝ) (G' : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (A : ℝ) (z : SevenIndexConstraint r → 𝓞 F),
        AbcStatement_1.ht ((a : F) / b) ≤ h ∧
        AuxiliaryPolynomialRelations_1 d q r K' G' s₀ n₀ M Δ h (cF d q r * (number_field_log_bound F + B)) A (binary_eval_weight q G a b) z

end w_arith.ridout_form_condition
