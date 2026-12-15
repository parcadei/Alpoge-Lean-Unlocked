import P.TendstoOfFlatValuationTransfer_M08963

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module Set
open scoped NNReal Classical

namespace IntermediateFieldRank

variable {G : Type} [AddCommGroup G] {C valuation_subring_tuple_condition : Set G} {r : ℕ} {I : (Fin (r + 1) → G) → ℝ} (h : Inter C valuation_subring_tuple_condition I)
include h

theorem update_eq_cons_of_invariant (A : Fin (r + 1) → G) (j : Fin (r + 1)) (B : G) :
    I (Function.update A j B) = I (Fin.cons B (Fin.tail (A ∘ Equiv.swap 0 j))) := by
  rw [← h.symm (Equiv.swap 0 j), Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right,
    ← Fin.update_cons_zero ((A ∘ Equiv.swap 0 j) 0), Fin.cons_self_tail]

theorem hom (A : Fin (r + 1) → G) (hA : ∀ j, A j ∈ C) (j : Fin (r + 1)) {B : G} (hB : B ∈ C) {a : ℕ} (ha : 0 < a) :
    I (Function.update A j (a • B)) = a * I (Function.update A j B) := by
  simp only [update_eq_cons_of_invariant h]
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    rw [succ_nsmul, h.add (Fin.tail (A ∘ Equiv.swap 0 j)) (fun _ => hA _) _ (h.toAnalyticFamilyOnDomain.nsmul_mem_of_mem_kernel hB ha) _ hB, ih]
    push_cast
    ring

omit h [AddCommGroup G] in
theorem pow_mul_mem_of_span_mul_le {ι : Type} (s : Finset ι) {A A' : ι → G} (hA : ∀ j, A j ∈ C) (hA' : ∀ j, A' j ∈ C) (j : ι)
    [∀ j, Decidable (j ∈ s)] : s.piecewise A' A j ∈ C := s.piecewise_cases A' A (fun x : G => x ∈ C) (hA' j) (hA j)

omit h [AddCommGroup G] in
theorem completion_limit_of_lie_relations {ι : Type} [DecidableEq ι] {s : Finset ι} (A A' : ι → G) {j : ι} (hj : j ∉ s) :
    Function.update (s.piecewise A' A) j (A j) = s.piecewise A' A :=
  Function.update_eq_self_iff.2 (s.piecewise_eq_of_notMem _ _ hj).symm

end IntermediateFieldRank

open IntermediateFieldRank in
theorem finite_valuation_restriction : valued_intermediate_field_condition_3 := by
  intro G _ C valuation_subring_tuple_condition r I h
  refine ⟨fun A hA j B hB B' hB' => ?_, fun A A' hA hA' he => ?_, fun A hA a ha => ?_⟩
  · simp only [update_eq_cons_of_invariant h]
    exact h.add _ (fun _ => hA _) _ hB _ hB'
  · have : ∀ s : Finset (Fin (r + 1)), I A ≤ I (s.piecewise A' A) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.piecewise_insert, update_eq_cons_of_invariant h]
        rw [← completion_limit_of_lie_relations A A' hj, update_eq_cons_of_invariant h] at ih
        exact ih.trans (h.mono _ (fun _ => pow_mul_mem_of_span_mul_le s hA hA' _) _ (hA j) _ (hA' j) (he j))
    simpa using this Finset.univ
  · have : ∀ s : Finset (Fin (r + 1)), I (s.piecewise (fun j => a j • A j) A) = (∏ j ∈ s, (a j : ℝ)) * I A := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.piecewise_insert, hom h _ (fun _ => pow_mul_mem_of_span_mul_le s hA (fun i => h.toAnalyticFamilyOnDomain.nsmul_mem_of_mem_kernel (hA i) (ha i)) _) j (hA j)
          (ha j), completion_limit_of_lie_relations A _ hj, ih, Finset.prod_insert hj, mul_assoc]
    simpa using this Finset.univ

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
