import P.ValuationExtensionBound_M73091
import P.SiegelGeneratorStep_M66203

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
open w_arith MvPolynomial w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.FiltrationBreakpoints
open Fintype (card)

def augmented_substitution {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → MvPolynomial ι K :=
  Sum.elim X fun o => o.elim (∑ l, C (x l) * X l) fun i => C (t i)

def extended_coordinate_tuple {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (μ : ι → ℕ) (x : ι → K)
    (t : Fin s → K) :
    ι ⊕ Option (Fin s) → K :=
  Sum.elim (fun l => (μ l : K)) fun o => o.elim (∑ l, (μ l : K) * x l) t

variable (a : ℕ) (G : ℕ → ℕ)

def exists_vanishing_specialization : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
  (∀ i, Bounded_1 g (ρ i)) → polynomial_coordinate_family_condition (Finset.univ.map e)
      (fun i => MultivariateArithmetic.exponential_integrability_inequality.subst c (ρ i)) x →
    ∃ P : MvPolynomial (γ ⊕ (ι ⊕ Option (Fin s))) ℤ, Bounded_1 (G g) P ∧ MultivariateArithmetic.exponential_integrability_inequality.subst
        c P ≠ 0 ∧
      aeval (augmented_substitution x (x ∘ e)) (MultivariateArithmetic.exponential_integrability_inequality.subst c P) = 0

def augmented_substitution_pderiv_identity : Prop := ∀ (s : ℕ) (F K ι : Type) [Field F] [CharZero F] [Field K]
    [Algebra F K] [Fintype ι]
  (W : MvPolynomial (ι ⊕ Option (Fin s)) F) (x : ι → K) (t : Fin s → K), W ≠ 0 →
      AlgebraicIndependent F t →
  aeval (augmented_substitution x t) W = 0 → ∃ (V : MvPolynomial (ι ⊕ Option (Fin s)) F) (μ : ι → ℕ), V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ (∀ l, μ l ≤ W.totalDegree) ∧ aeval (extended_coordinate_tuple μ x t) V = 0 ∧
    aeval (extended_coordinate_tuple μ x t) (pderiv (.inr none) V) ≠ 0 ∧
    ∀ l, x l * aeval (extended_coordinate_tuple μ x t) (pderiv (.inr none) V) =
        -aeval (extended_coordinate_tuple μ x t) (pderiv (.inl l) V)

def bounded_monic_presentation : Prop := ∀ (s : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K]
  (W : MvPolynomial (Option (Fin s)) F) (ϑ : K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (fun o : Option (Fin s) => o.elim ϑ t) W = 0 → ∃ V :
    MvPolynomial (Option (Fin s)) F, V ∣ W ∧ (∃ α, V.coeff α = 1) ∧
        aeval (fun o : Option (Fin s) => o.elim ϑ t) V = 0 ∧ 0 < V.degreeOf none ∧
    ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < V.degreeOf none →
      b.eval₂ (aeval t).toRingHom ϑ = 0 → b = 0

def vanishing_specialization_of_iterated_majorant : Prop := ∀ a G, is_monotone_majorant a G → valuation_extension_polynomial_estimate a G → exists_vanishing_specialization a G^[2]

end ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
