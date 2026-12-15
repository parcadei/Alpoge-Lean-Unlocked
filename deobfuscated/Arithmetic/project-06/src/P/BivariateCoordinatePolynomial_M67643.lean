module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial

def bivariate_coordinate_polynomial {K : Type} [Field K] {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) : MvPolynomial (Fin 2) K :=
  C g₀ * ∏ w ∈ Finset.univ.erase v, (X 1 - C (θ w) * X 0)

def polynomial_atlas_condition : Prop :=
  ∀ (K : Type) [Field K] (q C N : ℕ) (g₀ : K) (θ : Fin q → K), 1 ≤ q → g₀ ≠ 0 → Function.Injective θ → q * C ≤ N →
    ∀ P : MvPolynomial (Fin 2) K, P.IsHomogeneous N →
      ∃ h : Fin q → MvPolynomial (Fin 2) K, (∀ v, (h v).IsHomogeneous (N - (q - 1) * C)) ∧
        P = ∑ v, h v * bivariate_coordinate_polynomial g₀ θ v ^ C

end w_arith.ridout_form_condition
