module
public import Mathlib

@[expose] public section

noncomputable section

namespace w_arith.AmpleCotangent_1

open NumberField Height Module MvPolynomial

variable {F : Type} [Field F] {r : ℕ} {ι : Type}

def Tangent_1 (ρ : ι → MvPolynomial (Fin (r + 1)) F) {L : Type} [Field L] [Algebra F L] (x y : Fin (r + 1) → L) :
    Prop :=
  x ≠ 0 ∧ ∀ i, aeval x (ρ i) = 0 ∧ ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

structure CosetPolynomialFamily (ρ : ι → MvPolynomial (Fin (r + 1)) F) where
  m : ℕ
  M : ℕ
  N : ℕ
  σ : Fin N → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F
  pos : 0 < m
  homogeneous : ∀ a b,
    (σ a b).IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (M, m)
  glue : ∀ (L : Type) [Field L] [Algebra F L] (x y : Fin (r + 1) → L), Tangent_1 ρ x y → ∀ a b c,
    x c ^ (M + m + 1) * aeval (Sum.elim x y) (σ a b) = x b ^ (M + m + 1) * aeval (Sum.elim x y) (σ a c)
  split_coordinate_poly : ∀ (L : Type) [Field L] [Algebra F L] (x y : Fin (r + 1) → L), Tangent_1 ρ x y → ∀ a b (t : L),
    aeval (Sum.elim x (y + t • x)) (σ a b) = aeval (Sum.elim x y) (σ a b)

def CosetPolynomialFamily.coset_polynomial_condition {ρ : ι → MvPolynomial (Fin (r + 1)) F} (s : CosetPolynomialFamily ρ)
    (g : MvPolynomial (Fin (r + 1)) F) : Prop :=
  ∀ (L : Type) [Field L] [Algebra F L] (x y : Fin (r + 1) → L), Tangent_1 ρ x y → aeval x g ≠ 0 →
    (∀ a b, aeval (Sum.elim x y) (s.σ a b) = 0) → ∃ t : L, y = t • x

def augmented_minor {K : Type} [CommRing K] {κ : Type} {n : ℕ} (z : κ → K) (y : Fin n → κ → K)
    (I : Fin (n + 1) → κ) : K :=
  (Matrix.of fun j i => (Fin.cons z y : Fin (n + 1) → κ → K) j (I i)).det

def effective_faltings_cosets_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ)
    (g : MvPolynomial (Fin (r + 1)) F) (e : ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → g.IsHomogeneous e →
    ∀ s : CosetPolynomialFamily ρ, s.coset_polynomial_condition g →
      {P : Projectivization F (Fin (r + 1) → F) | (∀ i, eval P.rep (ρ i) = 0) ∧ eval P.rep g ≠ 0}.Finite

end w_arith.AmpleCotangent_1
