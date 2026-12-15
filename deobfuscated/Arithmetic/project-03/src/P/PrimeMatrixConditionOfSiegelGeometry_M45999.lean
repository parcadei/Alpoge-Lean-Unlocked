module
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Module

section Curves_1
variable (F K : Type) [Field F] [Field K] [Algebra F K]

structure RegularFunctionField : Prop where
  fg : (⊤ : IntermediateField F K).FG
  trdeg : Algebra.trdeg F K = 1
  closed : ∀ x : K, IsAlgebraic F x → x ∈ Set.range (algebraMap F K)

def valuation_subring_condition_1 (O : ValuationSubring K) : Prop := ∀ c : F, algebraMap F K c ∈ O

def chart_fiber_condition (O : ValuationSubring K) (s : Ω[K⁄F]) : Prop :=
  ∃ (n : ℕ) (a u : Fin n → K), (∀ i, a i ∈ O) ∧ (∀ i, u i ∈ O) ∧ s = ∑ i, a i • KaehlerDifferential.D F K (u i)

def is_regular_differential_1 (s : Ω[K⁄F]) : Prop := ∀ O : ValuationSubring K, valuation_subring_condition_1 F K O → chart_fiber_condition F K O s

def prime_matrix_condition_of_siegel_geometry : ℕ := finrank F (Submodule.span F {s : Ω[K⁄F] | is_regular_differential_1 F K s})

def stable_lift_count_estimate : Set (ValuationSubring K) :=
  {O | valuation_subring_condition_1 F K O ∧ ∀ x ∈ O, ∃ c : F, O.valuation (x - algebraMap F K c) < 1}

end Curves_1

end w_arith.tower_pairing_criterion
