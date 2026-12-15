import P.BlockDiagonalAdjoint_M53059
import P.ArithmeticAction_M01580
import P.ExistsResidueSpecialization_M80446
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArithmeticPolynomials_5.C
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.IntegralPolynomialCoordinates
open E291425 (base_field)
open ValuedFieldExtensions_6 (affineHeight_1)
open Fintype (card)
noncomputable section

abbrev field_predicate (γ : Type) : Type 1 := ∀ (Ω : Type) [Field Ω], (γ → Ω) → Prop
abbrev OrthogonalTripotentDecomposition (γ τ : Type) : Type 1 := ∀ (Ω : Type) [Field Ω], (γ → Ω) → MvPolynomial τ Ω
def expression_bound_condition {γ : Type} (g : ℕ) (P : field_predicate γ) : Prop := ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ g ∧ (∀ i, Bounded_1 g (Y i)) ∧ ∀ (Ω : Type) [Field Ω] (c : γ → Ω), P Ω c ↔ mv_polynomial_family_specialization Y c
def PadicComplexValuation {γ τ : Type} (g : ℕ) (p : OrthogonalTripotentDecomposition γ τ) : Prop := ∃ R : MvPolynomial (τ ⊕ γ) ℤ, Bounded_1 g R ∧
  ∀ (Ω : Type) [Field Ω] (c : γ → Ω), p Ω c = aeval (Sum.elim X fun j => C (c j)) R
def exists_homogeneous_of_bounded_polynomial {Ω : Type} [Field Ω] {N e : ℕ} (c : (Fin (N + 1) → Fin (e + 1)) → Ω) : MvPolynomial (Fin (N + 1)) Ω :=
  ∑ μ, c μ • AlgebraicCoordinates_1.exi_136 Ω N e μ

structure ValuationDegreeRules : Prop where
  mono : ∀ {γ τ g g'} {p : OrthogonalTripotentDecomposition γ τ}, g ≤ g' → PadicComplexValuation g p → PadicComplexValuation g' p
  var : ∀ {γ τ} (t : τ), PadicComplexValuation (γ := γ) 1 fun _ _ _ => X t
  par : ∀ {γ τ} (j : γ), PadicComplexValuation (τ := τ) 1 fun _ _ c => C (c j)
  one : ∀ {γ τ}, PadicComplexValuation (γ := γ) (τ := τ) 0 fun _ _ _ => 1
  sub : ∀ {γ τ g} {p q : OrthogonalTripotentDecomposition γ τ}, PadicComplexValuation g p → PadicComplexValuation g q → PadicComplexValuation (g + 1) fun Ω _ c => p Ω c - q Ω c
  mul : ∀ {γ τ g g'} {p q : OrthogonalTripotentDecomposition γ τ}, PadicComplexValuation g p → PadicComplexValuation g' q → PadicComplexValuation (g + g') fun Ω _ c => p Ω c * q Ω c
  pow : ∀ {γ τ g} {p : OrthogonalTripotentDecomposition γ τ} (k : ℕ), PadicComplexValuation g p → PadicComplexValuation (k * g) fun Ω _ c => p Ω c ^ k
  sum : ∀ {γ τ ι : Type} [Fintype ι] {g} {p : ι → OrthogonalTripotentDecomposition γ τ}, (∀ i, PadicComplexValuation g (p i)) → PadicComplexValuation (g + card ι) fun Ω _ c => ∑ i, p i Ω c
  det : ∀ {γ τ ι : Type} [Fintype ι] [DecidableEq ι] {g} {p : ι → ι → OrthogonalTripotentDecomposition γ τ}, (∀ i j, PadicComplexValuation g (p i j)) →
    PadicComplexValuation (card ι * (g + card ι)) fun Ω _ c => (Matrix.of fun i j => p i j Ω c).det
  bind : ∀ {γ τ τ' g g'} {p : OrthogonalTripotentDecomposition γ τ} {q : τ → OrthogonalTripotentDecomposition γ τ'}, PadicComplexValuation g p → (∀ t, PadicComplexValuation g' (q t)) →
    PadicComplexValuation (g * (g' + 2)) fun Ω _ c => bind₁ (fun t => q t Ω c) (p Ω c)
  exists_homogeneous_of_bounded_polynomial : ∀ {γ N e} (j : (Fin (N + 1) → Fin (e + 1)) → γ), PadicComplexValuation ((e + 2) ^ (N + 2)) fun _ _ c => exists_homogeneous_of_bounded_polynomial (c ∘ j)
structure FieldPredicateClosure : Prop where
  mono : ∀ {γ g g'} {P : field_predicate γ}, g ≤ g' → expression_bound_condition g P → expression_bound_condition g' P
  iff : ∀ {γ g} {P Q : field_predicate γ}, (∀ (Ω : Type) [Field Ω] c, P Ω c ↔ Q Ω c) → expression_bound_condition g P → expression_bound_condition g Q
  zero : ∀ {γ τ g} {p : OrthogonalTripotentDecomposition γ τ}, PadicComplexValuation g p → expression_bound_condition g fun Ω _ c => p Ω c = 0
  ne : ∀ {γ τ : Type} [Fintype τ] {g} {p : OrthogonalTripotentDecomposition γ τ}, PadicComplexValuation g p → expression_bound_condition (g + card τ + 2) fun Ω _ c => ∃ x, eval x (p Ω c) ≠ 0
  and : ∀ {γ g g'} {P Q : field_predicate γ}, expression_bound_condition g P → expression_bound_condition g' Q → expression_bound_condition (g + g') fun Ω _ c => P Ω c ∧ Q Ω c
  all : ∀ {γ ι : Type} [Fintype ι] {g} {P : ι → field_predicate γ}, (∀ i, expression_bound_condition g (P i)) → expression_bound_condition (card ι * g) fun Ω _ c => ∀ i, P i Ω c
  ex : ∀ {γ ι : Type} [Fintype ι] {g} {P : field_predicate (γ ⊕ ι)}, expression_bound_condition g P → expression_bound_condition (g + card ι) fun Ω _ c => ∃ y, P Ω (Sum.elim c y)
  exists_polynomial_lift_with_support : ∀ {γ γ' g} {P : field_predicate γ} (j : γ → γ'), expression_bound_condition g P → expression_bound_condition g fun Ω _ c => P Ω (c ∘ j)
def square_corner_polynomial_hypothesis : Prop := ∀ (γ : Type) [Fintype γ] (g : ℕ) (P : field_predicate (Option γ)) (c : γ → base_field) (H : ℝ), card γ ≤ g → expression_bound_condition g P → 1 ≤ H →
  (∀ j, affineHeight_1 ![1, c j] ≤ H) → (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra base_field Ω] (a : Ω),
    P Ω (fun o => o.elim a fun j => algebraMap base_field Ω (c j)) → IsAlgebraic base_field a) →
  ∃ s : Finset base_field, s.card ≤ T 6 g ∧ (∀ a ∈ s, affineHeight_1 ![1, a] ≤ (T 6 g : ℕ) * H) ∧ ∀ a, P base_field (fun o => o.elim a c) → a ∈ s
def polynomial_method_condition : Prop := ∀ (γ ι : Type) [Fintype γ] [Fintype ι] (g : ℕ) (P : field_predicate (γ ⊕ ι)) (E : field_predicate (ι ⊕ ι)) (c : γ → base_field) (H : ℝ),
  card γ + card ι ≤ g → expression_bound_condition g P → expression_bound_condition g E → 1 ≤ H → (∀ j, affineHeight_1 ![1, c j] ≤ H) →
  (∀ (Ω : Type) [Field Ω], Equivalence fun x y => E Ω (Sum.elim x y)) →
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra base_field Ω] (x : ι → Ω), P Ω (Sum.elim (algebraMap base_field Ω ∘ c) x) →
    ∃ y : ι → base_field, E Ω (Sum.elim x (algebraMap base_field Ω ∘ y))) →
  ∀ x, P base_field (Sum.elim c x) → ∃ y, E base_field (Sum.elim x y) ∧ ∀ i, affineHeight_1 ![1, y i] ≤ (T 20 g : ℕ) * H
def bounded_degree_field_witness : Prop := ∀ (γ ι K : Type) [Fintype γ] [Fintype ι] [Field K] [NumberField K] (g : ℕ) (P : field_predicate (γ ⊕ ι)) (c : γ → K)
  (σ : K →+* base_field) (x : ι → base_field), card ι ≤ g → expression_bound_condition g P → P base_field (Sum.elim (σ ∘ c) x) → ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra K E) (y : ι → E), Module.finrank K E ≤ T 8 g ∧ P E (Sum.elim (algebraMap K E ∘ c) y)

end
end ArithmeticPolynomials_5.C
