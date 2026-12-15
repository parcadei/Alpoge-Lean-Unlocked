module
public import P.PairedThetaEvaluation_M38560

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

def chart_function_rational_representation : Prop :=
  ∀ (d : ℕ) (F : Polynomial (MvPolynomial (Fin d) ℂ)) (D : MvPolynomial (Fin d) ℂ),
    F.Monic → Irreducible F → D ≠ 0 →
    (∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable) →
    ∀ (Q : Polynomial (Polynomial (MvPolynomial (Fin d) ℂ))) (v : (Fin d → ℂ) × ℂ → ℂ), Q.Monic →
      (∀ p : (Fin d → ℂ) × ℂ, eval p.1 D ≠ 0 → chart_pair_evaluation F p.1 p.2 = 0 →
        (Q.map (Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2)).eval (v p) = 0) →
      ContinuousOn v {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ chart_pair_evaluation F p.1 p.2 = 0} →
      ∃ (B : MvPolynomial (Fin d) ℂ) (A : Polynomial (MvPolynomial (Fin d) ℂ)), B ≠ 0 ∧
        ∀ p : (Fin d → ℂ) × ℂ, eval p.1 D ≠ 0 → chart_pair_evaluation F p.1 p.2 = 0 →
          eval p.1 B * v p = chart_pair_evaluation A p.1 p.2

def continuous_algebraic_branch_polynomial : Prop :=
  ∀ (d : ℕ) (D : MvPolynomial (Fin d) ℂ) (Q : Polynomial (MvPolynomial (Fin d) ℂ))
    (f : (Fin d → ℂ) → ℂ), D ≠ 0 → Q.Monic →
    (∀ s : Fin d → ℂ, eval s D ≠ 0 → (Q.map (MvPolynomial.eval s)).eval (f s) = 0) →
    ContinuousOn f {s : Fin d → ℂ | eval s D ≠ 0} →
      ∃ c : MvPolynomial (Fin d) ℂ, ∀ s : Fin d → ℂ, eval s D ≠ 0 → f s = eval s c

def continuous_polynomial_condition_35 : Prop :=
  continuous_algebraic_branch_polynomial → chart_function_rational_representation

def continuous_polynomial_condition_10 : Prop :=
  chart_function_rational_representation → rational_representation_of_continuous_root

end w_arith.AbelianHeights_1
