import P.AuxiliaryPolynomialRelations_M09725
import P.RelationTermWeight_M43982

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1

abbrev SevenIndexConstraint (r : ℕ) : Type := polynomial_parameter_space_1 r

namespace SevenIndexConstraint
variable {r : ℕ}
abbrev auxiliary_variable_polynomial_transform : SevenIndexConstraint r := .inl 0
abbrev exists_common_polynomial_denominator : SevenIndexConstraint r := .inl 1
abbrev beta : SevenIndexConstraint r := .inl 2
abbrev exists_quartic_duplication_matrix : SevenIndexConstraint r := .inl 3
abbrev zeta : SevenIndexConstraint r := .inl 4
abbrev complex_derivative_term : SevenIndexConstraint r := .inl 5
abbrev com_108 : SevenIndexConstraint r := .inl 6
abbrev lead : SevenIndexConstraint r := .inl 7
abbrev left_index_constraint : SevenIndexConstraint r := .inl 8
abbrev right_index_constraint : SevenIndexConstraint r := .inl 9
abbrev weighted_sum_on_count_fibre (j : Fin (r ^ 2 + 1)) : SevenIndexConstraint r := .inr j
end SevenIndexConstraint

abbrev block_index (r m : ℕ) : SevenIndexConstraint r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def witt_lift_of_constraints (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) : WittCoordinateLift p (Fin 5) (Pol_101 K (block_index r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* Pol_101 K (block_index r m))) (exists_universal_support_polynomial p (block_index r m) K) (ρ j)

def witt_relation_span (k : ℕ) (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) : Submodule K (Pol_101 K (block_index r m)) :=
  associated_submodule_2 p K (m + 1) k (witt_lift_of_constraints p K r m ρ)

def idempotent_block_polynomial (y : SevenIndexConstraint r) : Pol_101 K (block_index r m) := disjoint_average_norm_dist_bounds p (block_index r m) K (X y)

def binary_witt_lift_1 : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)) :=
  ![exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform, exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator]

def witt_constraint_polynomials_1 (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K) :=
  witt_lift_of_bivariate_polynomial r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def eval_witt_bivariate (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (Pol_101 K (block_index r m)) :=
  eval₂ (WittVector.map (C : K →+* Pol_101 K (block_index r m))) (binary_witt_lift_1 p K r m) G

def witt_block_coordinate {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (Pol_101 K (block_index r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator - WittVector.map C (θ w) * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform)

end

def family_evaluation (q r : ℕ) (τ : SevenIndexConstraint r → ℝ) : ℝ :=
  max (τ SevenIndexConstraint.auxiliary_variable_polynomial_transform) (max (τ SevenIndexConstraint.exists_common_polynomial_denominator) ((r * τ SevenIndexConstraint.beta + τ SevenIndexConstraint.exists_quartic_duplication_matrix) / q))

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
