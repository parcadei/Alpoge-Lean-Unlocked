module
public import P.ExistsChartForParameterFiber_M91011

@[expose] public section

noncomputable section
namespace w_arith.AmpleCotangent_1
open NumberField Height Module MvPolynomial
variable {F : Type} [Field F] {r : ℕ} {ι : Type}

def Tangent_1 (ρ : ι → MvPolynomial (Fin (r + 1)) F) {L : Type} [Field L] [Algebra F L] (x y : Fin (r + 1) → L) : Prop :=
  x ≠ 0 ∧ ∀ i, aeval x (ρ i) = 0 ∧ ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

structure CosetPolynomialFamily (ρ : ι → MvPolynomial (Fin (r + 1)) F) where
  m : ℕ
  M : ℕ
  N : ℕ
  σ : Fin N → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F
  pos : 0 < m
  homogeneous : ∀ a b, (σ a b).IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (M, m)
  glue : ∀ (L : Type) [Field L] [Algebra F L] (x y : Fin (r + 1) → L), Tangent_1 ρ x y → ∀ a b c,
    x c ^ (M + m + 1) * aeval (Sum.elim x y) (σ a b) = x b ^ (M + m + 1) * aeval (Sum.elim x y) (σ a c)
  split_coordinate_poly : ∀ (L : Type) [Field L] [Algebra F L] (x y : Fin (r + 1) → L), Tangent_1 ρ x y → ∀ a b (t : L),
    aeval (Sum.elim x (y + t • x)) (σ a b) = aeval (Sum.elim x y) (σ a b)

def CosetPolynomialFamily.coset_polynomial_condition {ρ : ι → MvPolynomial (Fin (r + 1)) F} (s : CosetPolynomialFamily ρ) (g : MvPolynomial (Fin (r + 1)) F) :
    Prop := ∀ (L : Type) [Field L] [Algebra F L] (x y : Fin (r + 1) → L), Tangent_1 ρ x y → aeval x g ≠ 0 →
  (∀ a b, aeval (Sum.elim x y) (s.σ a b) = 0) → ∃ t : L, y = t • x

def effective_faltings_cosets_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type)
  (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ) (g : MvPolynomial (Fin (r + 1)) F) (e : ℕ),
  (∀ i, (ρ i).IsHomogeneous (deg i)) → g.IsHomogeneous e → ∀ s : CosetPolynomialFamily ρ, s.coset_polynomial_condition g →
  {P : Projectivization F (Fin (r + 1) → F) | (∀ i, eval P.rep (ρ i) = 0) ∧ eval P.rep g ≠ 0}.Finite

def augmented_minor {n : ℕ} (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (I : Fin (n + 1) → Fin (r + 1)) : F :=
  (Matrix.of fun j i => (Fin.cons z y : Fin (n + 1) → Fin (r + 1) → F) j (I i)).det

def effective_coset_condition : Prop := ∀ m n N : ℕ, ∃ N₀, ∀ (K : Type) [Field K] (ω : Fin N → MvPolynomial (Fin n) K),
  (∀ a, (ω a).IsHomogeneous m) → (∀ t : Fin n → AlgebraicClosure K, (∀ a, aeval t (ω a) = 0) → t = 0) →
  ∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N₀ → q ∈ Ideal.span (Set.range ω)
def effective_coset_bound_1 : Prop := ∀ (K : Type) [Field K] (n N : ℕ) (A : Matrix (Fin n) (Fin n) K)
  (T : homogeneousSubmodule (Fin n) K N →ₗ[K] homogeneousSubmodule (Fin n) K N),
  (∀ q, (T q : MvPolynomial (Fin n) K) = aeval (fun i => ∑ j, C (A i j) * X j) (q : MvPolynomial (Fin n) K)) →
  LinearMap.det T ^ n = A.det ^ (N * finrank K (homogeneousSubmodule (Fin n) K N))
def uniform_dimension_bound_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type)
  (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ) (g : MvPolynomial (Fin (r + 1)) F),
  (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ s : CosetPolynomialFamily ρ, s.coset_polynomial_condition g → ∀ n, 0 < n → ∃ c > (0 : ℝ), ∃ C : ℝ,
  ∀ (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, Tangent_1 ρ z (y j)) → eval z g ≠ 0 → augmented_minor z y ≠ 0 →
    (n + 1 + c) * logHeight z ≤ logHeight (augmented_minor z y) + C
def finite_coset_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (S : Set (Projectivization F (Fin (r + 1) → F))),
  S.Infinite → ∃ n, 0 < n ∧ ∀ ε > (0 : ℝ), ∃ (C : ℝ) (S' : Set _), S' ⊆ S ∧ S'.Infinite ∧ ∀ P ∈ S',
    ∃ y : Fin n → Fin (r + 1) → F, augmented_minor P.rep y ≠ 0 ∧ logHeight (augmented_minor P.rep y) ≤ (n + 1 + ε) * logHeight P.rep + C ∧
      ∀ (G : MvPolynomial (Fin (r + 1)) F) (e : ℕ), G.IsHomogeneous e → (∀ Q ∈ S, eval Q.rep G = 0) →
        ∀ j, ∑ l, y j l * eval P.rep (pderiv l G) = 0
def faltings_coset_bound_3 : Prop := effective_coset_condition → effective_coset_bound_1 → uniform_dimension_bound_2
def effective_faltings_coset_condition : Prop := AbcStatement_1.parameter_fiber_height_condition → finite_coset_condition
def PoleBoundData : Prop := uniform_dimension_bound_2 → finite_coset_condition → effective_faltings_cosets_2
end w_arith.AmpleCotangent_1
