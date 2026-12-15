module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

class Con_101 (L : Type*) [Lattice L] where
  val : L → ℝ
  sym_101 : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  strict : StrictMono val
  up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
  down : ∀ a : ℕ → L, Antitone a → BddBelow (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
export Con_101 (val)

namespace Con_101
variable {L : Type*} [Lattice L] [Con_101 L]
def rel (a b : L) : ℝ := val a - val (a ⊓ b)
def is_term_conditional_prod (a b : L) : ℝ := val (a ⊔ b) - val (a ⊓ b)
end Con_101

class CompleteValuedLattice (L : Type*) extends CompleteLattice L, Con_101 L where
  val_bot : val (⊥ : L) = 0
def paired_integrals_eq_diagonal (L : Type*) [CompleteValuedLattice L] : ℝ := val (⊤ : L)

class ShiftedValuedLattice (L : Type*) [Lattice L] extends Con_101 L where
  rank : ℝ
  shift : ℝ → L ≃o L
  shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a)
  eval_append_replicate : ∀ s a, val (shift s a) = val a + s * rank
  base : L
  eval_section_le_sum : val base = 0
  base_le_shift : ∀ s, 0 ≤ s → base ≤ shift s base

end Ari_102
