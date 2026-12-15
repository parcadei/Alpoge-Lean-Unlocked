module
public import Mathlib

@[expose] public section

namespace w_arith.V.EffectiveForm_1
open MvPolynomial

def Num_100 (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b

def jump_1 (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def Lift (G G' : ℕ → ℕ) : Prop := Num_100 G ∧ ∀ b, G^[99] b ≤ G' b

def theta_locus_at (i : ℕ) (G G' : ℕ → ℕ) : Prop := Num_100 G ∧ ∀ b, jump_1^[i] G b ≤ G' b

def StableLiftFamily (G : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G' : ℕ → ℕ, (∀ b, G b ≤ G' b) → P G'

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

def polynomial_coordinate_family_condition {ι R F : Type} [Fintype ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι) (ρ : ι → MvPolynomial ι R)
    (x : ι → F) : Prop :=
  (∀ i ∉ T, aeval x (ρ i) = 0) ∧ ∀ v : ι → F, (∀ l ∈ T, v l = 0) →
    (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0

def Specialises_1 {τ K F : Type} [CommRing K] [CommRing F] (w : τ → K) (w' : τ → F) : Prop :=
  ∀ f : MvPolynomial τ ℤ, aeval w f = 0 → aeval w' f = 0

def iterate_and_jump_growth_laws : Prop := ∀ G, Num_100 G → (∀ b, b < G b) ∧ (∀ i, Num_100 G^[i + 1]) ∧ Num_100 (jump_1 G) ∧
  (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
  (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧
    2 ^ x ≤ G^[i + 1] b ∧ x.factorial ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧ (∀ b, 10 ^ 9 ≤ G^[3] b) ∧
  (∀ (b n : ℕ) (x : ℕ → ℕ), n ≤ G^[97] b → x 0 ≤ G^[99] b → (∀ j < n, x (j + 1) ≤ G^[99] (x j)) →
    G^[99] (x n) ≤ jump_1 G b) ∧
  (∀ i j, i < j → Lift G^[99 ^ i] G^[99 ^ j]) ∧ (∀ i ≤ 99, ∀ b, G^[99 ^ i] b ≤ jump_1 G b) ∧
  (∀ i j, theta_locus_at i G (jump_1^[i + j] G)) ∧ ∀ i G', theta_locus_at (i + 1) G G' → Lift G G' ∧ theta_locus_at i (jump_1 G) G'

def bombieri_lang_height_conjecture : Prop := ∀ G : ℕ → ℕ, Computable G → Computable (jump_1 G)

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

end w_arith.V.EffectiveForm_1
