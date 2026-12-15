import Mathlib
set_option autoImplicit false

namespace RecursiveComplexity
variable {σ : Type} (HasComplexityBound : σ → Type)
structure ComplexityInterpretation : Type 1 where
  T : σ → Type
  ap : ∀ {a b c : σ}, (HasComplexityBound a → HasComplexityBound b → HasComplexityBound c) → T a → T b → T c
  matrix_reduction_of_auxiliary_bounds : ∀ {a : σ}, HasComplexityBound a → T a
  partial_derivative_relations : ∀ {a b : σ}, (HasComplexityBound a → HasComplexityBound b → Prop) → T a → T b → Prop
def eventually_zero_of_wronskian_eq_zero : ComplexityInterpretation HasComplexityBound := ⟨HasComplexityBound, fun f => f, fun c => c, fun r => r⟩
variable {HasComplexityBound}
def RationalMatrixAlgebraConditions (M : ComplexityInterpretation HasComplexityBound) : List σ → Type
  | [] => Unit
  | s :: Γ => M.T s × RationalMatrixAlgebraConditions M Γ
inductive IsTerm : (Γ : List σ) → (s : σ) → (∀ M : ComplexityInterpretation HasComplexityBound, RationalMatrixAlgebraConditions M Γ → M.T s) → Prop
  | hd (Γ s) : IsTerm (s :: Γ) s fun _ e => e.1
  | tendsto_coeff_sum_smul {Γ s t} (s') : IsTerm Γ s t → IsTerm (s' :: Γ) s fun M e => t M e.2
  | matrix_reduction_of_auxiliary_bounds (Γ s) (c : HasComplexityBound s) : IsTerm Γ s fun M _ => M.matrix_reduction_of_auxiliary_bounds c
  | ap {Γ a b c t u} (f : HasComplexityBound a → HasComplexityBound b → HasComplexityBound c) : IsTerm Γ a t → IsTerm Γ b u → IsTerm Γ c fun M e => M.ap f (t M e) (u M e)
inductive DefinableFormula : (Γ : List σ) → (∀ M : ComplexityInterpretation HasComplexityBound, RationalMatrixAlgebraConditions M Γ → Prop) → Prop
  | eq {Γ s t u} : IsTerm Γ s t → IsTerm Γ s u → DefinableFormula Γ fun M e => t M e = u M e
  | partial_derivative_relations {Γ a b t u} (r : HasComplexityBound a → HasComplexityBound b → Prop) : IsTerm Γ a t → IsTerm Γ b u → DefinableFormula Γ fun M e => M.partial_derivative_relations r (t M e) (u M e)
  | not {Γ φ} : DefinableFormula Γ φ → DefinableFormula Γ fun M e => ¬ φ M e
  | and {Γ φ ψ} : DefinableFormula Γ φ → DefinableFormula Γ ψ → DefinableFormula Γ fun M e => φ M e ∧ ψ M e
  | all {Γ s φ} : DefinableFormula (s :: Γ) φ → DefinableFormula Γ fun M e => ∀ x : M.T s, φ M (x, e)
def IntegralMatrixHypotheses (P : ComplexityInterpretation HasComplexityBound → Prop) : Prop := ∃ φ, DefinableFormula [] φ ∧ φ (eventually_zero_of_wronskian_eq_zero HasComplexityBound) () ∧ ∀ M, φ M () → P M
theorem IntegralMatrixHypotheses.eve_100 {P Q : ComplexityInterpretation HasComplexityBound → Prop} : IntegralMatrixHypotheses P → IntegralMatrixHypotheses Q → IntegralMatrixHypotheses fun M => P M ∧ Q M
  | ⟨_, a, b, c⟩, ⟨_, a', b', c'⟩ => ⟨_, a.and a', ⟨b, b'⟩, fun M h => ⟨c M h.1, c' M h.2⟩⟩
theorem IntegralMatrixHypotheses.mono {P Q : ComplexityInterpretation HasComplexityBound → Prop} (h : IntegralMatrixHypotheses P) (i : ∀ M, P M → Q M) : IntegralMatrixHypotheses Q :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun M m => i M (h.2.2 M m)⟩
def ComplexityInterpretation.exists_exponential_counting_parameters (M : ComplexityInterpretation HasComplexityBound) {n : σ} (z : HasComplexityBound n) (sc : HasComplexityBound n → HasComplexityBound n → HasComplexityBound n) (k : ℕ) : M.T n := (fun x => M.ap sc x x)^[k] (M.matrix_reduction_of_auxiliary_bounds z)
def computable_list_condition_2 : Prop := ∀ (σ : Type) (HasComplexityBound : σ → Type) [∀ s, Nonempty (HasComplexityBound s)] (n : σ) (z : HasComplexityBound n) (sc : HasComplexityBound n → HasComplexityBound n → HasComplexityBound n)
  (lt reduction_of_canonical_height_hypotheses : HasComplexityBound n → HasComplexityBound n → Prop), (IntegralMatrixHypotheses fun M : ComplexityInterpretation HasComplexityBound => ∀ k B, (∀ j, M.partial_derivative_relations lt (M.exists_exponential_counting_parameters z sc j) B) → ¬ M.partial_derivative_relations reduction_of_canonical_height_hypotheses (M.exists_exponential_counting_parameters z sc k) B) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k B, (∀ j ≤ G k, lt ((eventually_zero_of_wronskian_eq_zero HasComplexityBound).exists_exponential_counting_parameters z sc j) B) → ¬ reduction_of_canonical_height_hypotheses ((eventually_zero_of_wronskian_eq_zero HasComplexityBound).exists_exponential_counting_parameters z sc k) B

end RecursiveComplexity
