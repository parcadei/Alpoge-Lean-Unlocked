import Mathlib

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods
open MvPolynomial

def ContainsSpecialLinear_1 (R : ℕ) : Prop := 65536 ≤ R
def A (k R : ℕ) : ℕ := (ack 6)^[k] R
structure GradedFractionGenerators (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ R, A 9 R ≤ F R
def mem_succ_of_bounded_iteration (F : ℕ → ℕ) : ℕ → ℕ := F^[99]
def derivation_finset_prod (F : ℕ → ℕ) (R : ℕ) : ℕ := F^[F R] R

def is_dependent_over_set {K : Type} [CommRing K] (R : ℕ) (z : K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0
def ZeroFreePolydisc {σ K : Type} [CommRing K] (R : ℕ) (P : MvPolynomial σ K) : Prop := P.totalDegree ≤ R ∧ ∀ m, is_dependent_over_set R (P.coeff m)

class WeightedAutomorphyFactor (K α : Type) where
  ι : Type
  [fin : Fintype ι]
  e : α ≃ (ι → K)
attribute [instance] WeightedAutomorphyFactor.fin
instance (K : Type) : WeightedAutomorphyFactor K K := ⟨Unit, (Equiv.funUnique Unit K).symm⟩
instance : WeightedAutomorphyFactor ℝ ℂ := ⟨Fin 2, Complex.equivRealProd.trans (finTwoArrowEquiv ℝ).symm⟩
instance (K : Type) : WeightedAutomorphyFactor K Unit := ⟨Empty, Equiv.ofUnique _ _⟩
instance (K α β : Type) [a : WeightedAutomorphyFactor K α] [b : WeightedAutomorphyFactor K β] : WeightedAutomorphyFactor K (α × β) :=
  ⟨a.ι ⊕ b.ι, (a.e.prodCongr b.e).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm⟩
instance (K σ α : Type) [Fintype σ] [a : WeightedAutomorphyFactor K α] : WeightedAutomorphyFactor K (σ → α) :=
  ⟨σ × a.ι, (Equiv.arrowCongr (.refl σ) a.e).trans (Equiv.curry _ _ _).symm⟩
instance (K σ τ α : Type) [Fintype σ] [Fintype τ] [WeightedAutomorphyFactor K α] : WeightedAutomorphyFactor K (Matrix σ τ α) := inferInstanceAs (WeightedAutomorphyFactor K (σ → τ → α))
def smooth_transition_chain_rule (K α : Type) [WeightedAutomorphyFactor K α] : ℕ := Fintype.card (WeightedAutomorphyFactor.ι K α)

structure EvenAutomorphicFunctionConditions (K : Type) where
  W : Type
  r : W → K → K → Prop
def period_point_functional : EvenAutomorphicFunctionConditions ℂ := ⟨Unit, fun _ x y => x = y⟩
def complex_series_value : EvenAutomorphicFunctionConditions ℝ := ⟨Unit, fun _ x y => x ≤ y⟩
def complex_automorphic_norm : EvenAutomorphicFunctionConditions ℂ := ⟨{O : ValuationSubring ℂ // O ≠ ⊤}, fun O x y => O.1.valuation x ≤ O.1.valuation y⟩

section
variable {K : Type} [Field K] (T : EvenAutomorphicFunctionConditions K) {α β : Type} [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] (R : ℕ)
def ev (a : α) (P : MvPolynomial (WeightedAutomorphyFactor.ι K α) K) : K := eval (WeightedAutomorphyFactor.e a) P
def Eqv (w : T.W) (a : α) (w' : T.W) (a' : α) : Prop :=
  ∀ P Q, ZeroFreePolydisc R P → ZeroFreePolydisc R Q → (T.r w (ev a P) (ev a Q) ↔ T.r w' (ev a' P) (ev a' Q))
def expression_bound_condition (S : T.W → α → Prop) : Prop := ∀ w a w' a', Eqv T R w a w' a' → S w a → S w' a'
variable (K)
def GeneratedDegreeBound (f : α → β) : Prop := ∀ j, ∃ P, ZeroFreePolydisc R P ∧ ∀ a, WeightedAutomorphyFactor.e (K := K) (f a) j = ev a P
def dependent_automorphy_entries (b : β) : Prop := ∀ j, is_dependent_over_set R (WeightedAutomorphyFactor.e (K := K) b j)
def ArithmeticProjectorData (a : α) (b : β) : Prop := ∀ j, ∃ P : MvPolynomial (WeightedAutomorphyFactor.ι K (α × K)) K, ZeroFreePolydisc R P ∧
  ev (a, WeightedAutomorphyFactor.e (K := K) b j) P = 0 ∧ ∃ t : K, ev (a, t) P ≠ 0
end
abbrev bounded_automorphy_condition {α : Type} [WeightedAutomorphyFactor ℂ α] (R : ℕ) (S : α → Prop) : Prop := expression_bound_condition period_point_functional R fun _ => S
abbrev PointedDifferentialAlgebra {α : Type} [WeightedAutomorphyFactor ℝ α] (R : ℕ) (S : α → Prop) : Prop := expression_bound_condition complex_series_value R fun _ => S
abbrev valuation_subring_family_condition {α : Type} [WeightedAutomorphyFactor ℂ α] (R : ℕ) (S : ValuationSubring ℂ → α → Prop) : Prop := expression_bound_condition complex_automorphic_norm R fun O => S O.1
def Ab (b : ℕ) (P : ℕ → ValuationSubring ℂ → Prop) : Prop :=
  ∀ p : ℕ, p.Prime → b < p → ∀ V : ValuationSubring ℂ, V.valuation p < 1 → P p V
def finite_place_sum {σ : Type} (k : IntermediateField ℚ ℂ) (η : ℝ) (x : σ → ℂ) : Prop := FiniteDimensional ℚ k ∧ 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧
  ∀ i : Option σ, s * i.elim 1 x ∈ k ∧ IsIntegral ℤ (s * i.elim 1 x) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ (s * i.elim 1 x)‖ ≤ Real.exp η

end PolynomialMethods
