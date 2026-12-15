import P.ValuationExtensionBound_M73091
import P.HomogeneousOppositeMap_M17856

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V MvPolynomial _root_.AbcStatement_1 w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open Fintype (card)

structure PointedFieldExtension (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ

attribute [instance] PointedFieldExtension.fintype

namespace PointedFieldExtension
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : PointedFieldExtension σ r)

def Pol_100 (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, Bounded_1 g (𝓛.R i)) ∧ ∀ i, Bounded_1 g (𝓛.ρ i)

def height_1 : ℝ := 1 + ∑ k, ht (𝓛.c k)

def augmented_coordinate_pair_condition (x v : σ ⊕ Fin r → ℚ) : Prop :=
  ∀ i, ∑ l, eval_sum_vars 𝓛.c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure EtaleSolution (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) :
    Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, eval_sum_vars 𝓛.c x (𝓛.ρ i) = 0
  jacobian_ne_zero : aeval x (complement_jacobian fun i => MultivariateArithmetic.exponential_integrability_inequality.subst 𝓛.c (𝓛.ρ i)) ≠ 0
  etale : polynomial_coordinate_family_condition (Finset.univ.map 𝓛.e)
      (fun i => MultivariateArithmetic.exponential_integrability_inequality.subst 𝓛.c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, 𝓛.augmented_coordinate_pair_condition x (V i)
  exists_log_in_span : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  sequence_conditions : ∀ k, 𝓛.augmented_coordinate_pair_condition x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, eval_sum_vars 𝓛.c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k
        (.inl l) = 0

def RelatedMatrixImages {r' : ℕ} (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
    (Λ : ℝ) : Prop :=
  (∀ b, 𝓛.augmented_coordinate_pair_condition x (ν b)) ∧ (∀ z : σ → ℚ, ∃ y y', ∀ i, z i =
    (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧ ∃ m₀ m₁ : ℕ, 0 < m₀ ∧ 0 < m₁ ∧
      Real.log (m₀ * m₁) ≤ Λ ∧ ∀ w, ∃ B : Fin 𝓛.s → σ ⊕ Fin r, (A.submatrix id B).det ≠ 0 ∧ ∀ b y,
        (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) → ∀ l,
            LocalArithmetic_1.rational_place_norm w (m₀ * ((ν b + Matrix.vecMul y A) l / x l)) ≤ w.elim (m₀ * m₁ : ℝ)
                fun _ => 1

def matrix_vector_height_condition (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (g : ℕ)
    (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → ℚ) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ),
    card γ' ≤ g ∧ (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧
        (∀ b l, Quo_100 g (Sum.elim c' x) (ν b l)) ∧ 𝓛.RelatedMatrixImages x A ν Λ
end PointedFieldExtension

variable (a : ℕ) (G : ℕ → ℕ)

def arithmetic_polynomial_bound_3 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : PointedFieldExtension σ r)
    (K k δ l y g Q : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (MultivariateArithmetic.exponential_integrability_inequality.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10
      * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.Pol_100 g → 𝓛.EtaleSolution x V A →
      𝓛.matrix_vector_height_condition x A g Λ →
  (Q + 2) ^ G g * (𝓛.height_1 + Λ) ≤ J → ∑ l, Height.logHeight₁ (x l) ≤ K * J →
    matrix_coordinate_bound x V (J / k) → tuple_height_bound_1 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
