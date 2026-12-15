import P.FinsumOverFiberEqBaseAddIte_M06603

noncomputable section

namespace w_arith.witt_homogeneous_certificate.discriminant_error_bound

open NumberField Height MvPolynomial Module

def top_differential_form {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (p : Fin 3 × Fin 3) :
    MvPolynomial (Fin 3) F :=
  pderiv p.1 G * (if p.1 ∈ Λ then X p.1 else 1) * X p.2 ^ (Λ.erase p.1).card

def tangent_dimension_le_one : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z : Fin 3 → F) (q : ℕ)
    (y : Fin q → Fin 3 → F), G.IsHomogeneous N → ternary_polynomial_condition_1 Λ G → eval z G = 0 →
    (∀ j, HomogeneousOppositeMap (fun _ : Unit => G) z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → Fin 3 → F) →
    q ≤ 1

def tangent_cross_product_gradient_condition : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z y : Fin 3 → F),
    G.IsHomogeneous N → ternary_polynomial_condition_1 Λ G → eval z G = 0 → HomogeneousOppositeMap (fun _ : Unit => G) z y →
    LinearIndependent F ![z, y] → ∃ c : F, c ≠ 0 ∧ crossProduct z y = c • fun i => eval z (pderiv i G)

def top_forms_homogeneous_and_common_zero : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [CharZero F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F), 0 < N →
    G.IsHomogeneous N → ternary_polynomial_condition_1 Λ G → (∀ p, (top_differential_form Λ G p).IsHomogeneous (N - 1 + Λ.card)) ∧
      ∀ t : Fin 3 → AlgebraicClosure F, (∀ p, aeval t (top_differential_form Λ G p) = 0) → t = 0

def number_field_polynomial_condition_35 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z y : Fin 3 → F) (c : F),
    c ≠ 0 → (∀ l ∈ Λ, z l ≠ 0) → crossProduct z y = c • (fun i => eval z (pderiv i G)) →
    logHeight (fun p => eval z (top_differential_form Λ G p)) ≤ number_field_family_height_1 (Λ : Set (Fin 3)) z (fun _ : Fin 1 => y)

def plane_curve_height_bound : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F), 0 < N →
    G.IsHomogeneous N → coeffHeight_1 (top_differential_form Λ G) ≤ coeffHeight_1 (fun _ : Unit => G) + finrank ℚ F * Real.log N

def polynomial_condition_of_plane_curve_height : Prop :=
  degree_mul_log_height_le_eval_height_add_error → tangent_dimension_le_one → tangent_cross_product_gradient_condition → top_forms_homogeneous_and_common_zero → number_field_polynomial_condition_35 → plane_curve_height_bound → fiber_sum_number_field_polynomial_condition

end w_arith.witt_homogeneous_certificate.discriminant_error_bound
