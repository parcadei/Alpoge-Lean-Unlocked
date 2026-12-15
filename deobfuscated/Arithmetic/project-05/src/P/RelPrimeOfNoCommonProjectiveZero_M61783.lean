module
public import P.ExistsNonzeroCoeffExpansion_M26306
public import P.PolynomialDependencyCondition_M08075

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def eval_iterate_forms_eq_iterate_lift : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousBinaryMap F δ) (i : ℕ) (x : Fin 2 → F) (e : Fin 2),
    eval x (f.iterate_forms i e) = (f.lift^[i] x) e

def dedekind_ideal_condition_21 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousBinaryMap F δ) (i : ℕ) (e : Fin 2), (f.iterate_forms i e).IsHomogeneous (δ ^ i)

def number_field_arithmetic_condition_1 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousBinaryMap F δ) (i : ℕ) (x : Fin 2 → AlgebraicClosure F),
    (∀ e, aeval x (f.iterate_forms i e) = 0) → x = 0

def rel_prime_of_no_common_projective_zero : Prop :=
  ∀ (F : Type) [Field F] (U V : MvPolynomial (Fin 2) F) (D D' : ℕ), U.IsHomogeneous D → V.IsHomogeneous D' →
    (∀ x : Fin 2 → AlgebraicClosure F, aeval x U = 0 → aeval x V = 0 → x = 0) → IsRelPrime U V

def dedekind_arithmetic_condition_24 : Prop :=
  ∀ (F : Type) [Field F] (U V : MvPolynomial (Fin 2) F) (D m n : ℕ) (A : Fin n → MvPolynomial (Fin 2) F),
    U.IsHomogeneous D → V.IsHomogeneous D → IsRelPrime U V → m < D → (∀ a, (A a).IsHomogeneous m) →
      ∑ a, A a * U ^ (a : ℕ) * V ^ (n - 1 - a) = 0 → ∀ a, A a = 0

def number_field_prime_condition_63 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousBinaryMap F δ) (j : ℕ) (a : Fin j → Fin δ), 1 ≤ δ →
    (f.indexed_binary_polynomial_1 j a).IsHomogeneous (δ ^ j - 1)

def dedekind_integrality_hypothesis : Prop := dedekind_ideal_condition_21 → number_field_prime_condition_63

def number_field_local_condition_7 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : HomogeneousBinaryMap F δ) (j : ℕ), 1 ≤ δ → LinearIndependent F (f.indexed_binary_polynomial_1 j)

def dedekind_integrality_property : Prop :=
  dedekind_ideal_condition_21 → number_field_arithmetic_condition_1 → rel_prime_of_no_common_projective_zero → dedekind_arithmetic_condition_24 → number_field_prime_condition_63 →
    number_field_local_condition_7

def number_field_global_condition_2 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (P : MvPolynomial (Fin 2) F) (x : Fin (n + 1) → Fin 2 → F),
    P.IsHomogeneous n → pair_family_condition x → (∀ b, eval (x b) P = 0) → P = 0

def dedekind_extension_condition_82 : Prop :=
  ∀ (F : Type) [Field F] (k : ℕ) (s : Fin k → MvPolynomial (Fin 2) F) (x : Fin k → Fin 2 → F), 1 ≤ k →
    (∀ a, (s a).IsHomogeneous (k - 1)) → LinearIndependent F s → pair_family_condition x →
      (Matrix.of fun a b => eval (x b) (s a)).det ≠ 0

def dedekind_integrality_criterion : Prop := number_field_global_condition_2 → dedekind_extension_condition_82

end w_arith.uniform_boundedness_of_preperiodic_points
