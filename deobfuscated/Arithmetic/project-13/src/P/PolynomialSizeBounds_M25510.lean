import P.ValuationExtensionBound_M13424
import P.ExistsConjugateCompanionOfTraceZero_M57360

section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial AbcStatement_1 w_arith.V.EffectiveForm_1 w_arith.One
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.V.weighted_order_bound (rational_place_norm)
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

end PointedFieldExtension

variable (a : ℕ) (G : ℕ → ℕ)

end w_arith.V.CoprimeSumHypotheses

end

end

section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial NumberField AbcStatement_1 w_arith.V.EffectiveForm_1
open w_arith.V.weighted_order_bound (rational_place_norm)
open Fintype (card)

structure MonicPolynomialSystem (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic

namespace MonicPolynomialSystem
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ}
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)

def finsum_over_fiber_eq_base_add_ite (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * eval_polynomial_mv_polynomial c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative f) * d 𝒮.W / eval_polynomial_mv_polynomial c t ϑ
      (Polynomial.derivative 𝒮.W)

def extended_substitution (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ z (𝒮.A l) / eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) - 𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ z 𝒮.B / eval_polynomial_mv_polynomial c t ϑ 𝒮.B

def row_100 (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.extended_substitution c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det

end MonicPolynomialSystem

variable (a : ℕ) (G : ℕ → ℕ)

end w_arith.V.CoprimeSumHypotheses

end

end
