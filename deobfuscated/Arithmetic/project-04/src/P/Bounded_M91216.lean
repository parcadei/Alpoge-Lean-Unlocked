module
public import Mathlib

@[expose] public section

noncomputable section
namespace IntegralPolynomials.EffectiveForm_1
open MvPolynomial

def Bounded_1 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def height_polynomial_bound (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, Bounded_1 g (q.coeff k)

def Exceptional_1 (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded_1 e H ∧ aeval t H = 0

def Alg_102 (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional_1 g fun o : Option τ => o.elim x y

def Quo_100 (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded_1 g a ∧ Bounded_1 g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

def bombieri_lang_height_conjecture_1 : Prop := ∀ (σ τ : Type) (g g' : ℕ) (P Q : MvPolynomial σ ℤ),
  (g ≤ g' → Bounded_1 g P → Bounded_1 g' P) ∧ Bounded_1 g (0 : MvPolynomial σ ℤ) ∧ (∀ i : σ, Bounded_1 1 (X i : MvPolynomial σ ℤ)) ∧
  (∀ m : ℤ, m.natAbs ≤ 2 ^ g → Bounded_1 g (C m : MvPolynomial σ ℤ)) ∧ (Bounded_1 g P → Bounded_1 g (-P)) ∧
  (Bounded_1 g P → Bounded_1 g Q → Bounded_1 (g + 1) (P + Q)) ∧ (Bounded_1 g P → Bounded_1 g' Q → Bounded_1 (g + g') (P * Q)) ∧
  (Bounded_1 g P → ∀ k, Bounded_1 (k * g) (P ^ k)) ∧ (Bounded_1 g P → ∀ i, Bounded_1 (2 * g) (pderiv i P)) ∧
  (Bounded_1 g P → ∀ f : σ → τ, Bounded_1 g (rename f P)) ∧ (Bounded_1 g P → P.support.card ≤ 2 ^ g) ∧
  (Bounded_1 g P → ∀ f : σ → MvPolynomial τ ℤ, (∀ i, Bounded_1 g' (f i)) → Bounded_1 (g + g * g') (aeval f P)) ∧
  (∀ (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, Bounded_1 g (f i)) →
    Bounded_1 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded_1 (s.card * g) (∏ i ∈ s, f i)) ∧
  (∀ [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ)), (∀ i j, Bounded_1 g (M i j)) →
    Bounded_1 (Fintype.card τ * (g + Fintype.card τ)) M.det) ∧
  (∀ R : MvPolynomial (σ ⊕ τ) ℤ, Bounded_1 g R → ∀ a, Bounded_1 g ((sumAlgEquiv ℤ σ τ R).coeff a)) ∧
  (∀ R : MvPolynomial (Option σ) ℤ, Bounded_1 g R → height_polynomial_bound g (optionEquivLeft ℤ σ R)) ∧
  ∀ R : MvPolynomial (Option σ) ℤ, height_polynomial_bound g (optionEquivLeft ℤ σ R) → Bounded_1 (2 * g + 1) R

end IntegralPolynomials.EffectiveForm_1
