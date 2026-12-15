module
public import Mathlib

@[expose] public section

namespace w_arith.Roth_1.Subspace_1

def recStep_1 (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

def recSeq_1 (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (recStep_1 N c)^[k] u0 ⟨0, h⟩ else 0

def SkolemBound_1 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, recSeq_1 N c u0 k = 0) → ∃ k ≤ B N M, recSeq_1 N c u0 k = 0

def skolem_problem_condition : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ SkolemBound_1 B

def recSeqList_1 (c u0 : List ℤ) (k : ℕ) : ℤ :=
  recSeq_1 c.length (fun i => c.get i) (fun i => u0.getD i 0) k

def SkolemDecidable_1 : Prop := ComputablePred fun p : List ℤ × List ℤ => ∃ k, recSeqList_1 p.1 p.2 k = 0

def SkolemZeroSet_1 : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧ ∀ (p : List ℤ × List ℤ) (k : ℕ),
    recSeqList_1 p.1 p.2 k = 0 ↔ k ∈ (Z p).1 ∨ ∃ partial_derivative_relations ∈ (Z p).2, partial_derivative_relations.1 ≤ k ∧ k % partial_derivative_relations.2 = partial_derivative_relations.1 % partial_derivative_relations.2

end w_arith.Roth_1.Subspace_1
