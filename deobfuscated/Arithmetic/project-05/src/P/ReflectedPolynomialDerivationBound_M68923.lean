import P.FinsumOverFiberEqBaseAddIte_M06603
import P.DirectionalDerivativeNonnegCriterion_M94209

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial Module Height AmpleCotangent_1.PolynomialHeights

open Classical in
def reflected_polynomial_derivation_bound {F τ : Type} [Field F] {Λ : Set τ} (s : CosetPolynomialFamily F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (b : τ) (a : Fin s.N) : MvPolynomial (Fin q) F :=
  aeval (Sum.elim (fun l => C (z l)) fun l => (if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j) (s.σ (a, b))

def number_field_absolute_value_condition_26 : Prop :=
  ∀ (F τ : Type) [Field F] (Λ : Set τ) (s : CosetPolynomialFamily F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N), (reflected_polynomial_derivation_bound s z y b a).IsHomogeneous s.m

def number_field_absolute_value_condition_86 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : CosetPolynomialFamily F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (G : Matrix (Fin q) (Fin q) F) (c : Fin q → F)
    (b : τ), s.HomogeneousGluingLaw ρ z → (∀ j, HomogeneousOppositeMap ρ z (y j)) →
    (∀ a, reflected_polynomial_derivation_bound s z (fun j => ∑ k, G j k • y k + c j • z) b a = subst G.transpose (reflected_polynomial_derivation_bound s z y b a)) ∧
      ∀ p, coordinate_minor_polynomial_1 z (fun j => ∑ k, G j k • y k + c j • z) p = subst G.transpose (coordinate_minor_polynomial_1 z y p)

def chart_change_identity : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : CosetPolynomialFamily F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F), s.HomogeneousGluingLaw ρ z → (∀ j, HomogeneousOppositeMap ρ z (y j)) →
    ∀ b b' a, C (z b') ^ (s.W + s.k) * reflected_polynomial_derivation_bound s z y b a = C (z b) ^ (s.W + s.k) * reflected_polynomial_derivation_bound s z y b' a

def common_zero_eq_origin : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : CosetPolynomialFamily F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b : τ), s.HomogeneousGluingLaw ρ z →
    (∀ j, HomogeneousOppositeMap ρ z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) → z b ≠ 0 →
    ∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (reflected_polynomial_derivation_bound s z y b a) = 0) → t = 0

open Classical in
def local_coefficient_sup_bound : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (n : ℕ) (τ : Type) [Fintype τ] (Λ : Set τ) (s : CosetPolynomialFamily F Λ)
    (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b b' : τ) (a : Fin s.N), Fintype.card τ ≤ n → s.m ≤ n → s.W ≤ n →
    (∀ l, v (z l) ≤ v (z b)) → (∀ l ∈ Λ, z l ≠ 0) → (∀ j l, v (y j l) ≤ v (if l ∈ Λ then z l else z b)) →
    mvp_100 v (reflected_polynomial_derivation_bound s z y b' a) ≤
        (2 * n + 1) ^ (2 * n) * q ^ s.m * (⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)) * v (z b) ^ s.W ∧
      (IsNonarchimedean v → coefficient_norm v (reflected_polynomial_derivation_bound s z y b' a) ≤
        (⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)) * v (z b) ^ s.W)

open Classical in
def log_height_le_empty_tangent_height : Prop :=
  ∀ (F τ : Type) [Field F] [NumberField F] [Fintype τ] (Λ : Set τ) (z : τ → F) (y : Fin 0 → τ → F),
    logHeight z ≤ number_field_family_height_1 Λ z y

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
