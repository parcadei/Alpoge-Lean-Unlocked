import P.ProjectiveKobayashiChain_M78943
import P.PolynomialRelationCondition_M53518

noncomputable section

open MvPolynomial w_arith w_arith.V.SchemeSetting_1 w_arith.Hyperbolic_1

namespace SmoothHypersurfaces_1.Quantitative_1

def valuation_growth_condition_1 : Prop := ∀ (n d N s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (x : Fin N → K)
  (g : Fin s → MvPolynomial (Fin N) k) (F : MvPolynomial (Fin n) K), 3 ≤ d → x ≠ 0 → (∀ l, (g l).IsHomogeneous e) →
  F.IsHomogeneous d → IsSmoothForm_1 F →
  (∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → Log_1.OffBoundary_1 g e x O →
    ∃ (F' : MvPolynomial (Fin n) K) (h : GL (Fin n) (AlgebraicClosure K)),
      (∃ F₀ : MvPolynomial (Fin n) O, map O.subtype F₀ = F' ∧ IsSmoothForm_1 F₀) ∧
        map (algebraMap K (AlgebraicClosure K)) F' = subst h.val (map (algebraMap K (AlgebraicClosure K)) F)) →
    (∃ h : GL (Fin n) (AlgebraicClosure K), ∀ α,
      IsAlgebraic k ((subst h.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios_1 k p m (fun i => dyadic_derivation_condition.exists_joint_modular_model k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → Log_1.IsLogOn_1 g e x O (dyadic_derivation_condition.exists_joint_modular_model k m τ (f i))

end SmoothHypersurfaces_1.Quantitative_1
