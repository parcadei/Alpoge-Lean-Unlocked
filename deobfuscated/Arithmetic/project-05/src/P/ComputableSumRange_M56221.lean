module

public import P.FgAdjoinAndIsTranscendenceBasis_M67032

@[expose] public section

namespace w_arith.V.SchemeSetting_1

private lemma computable_nat_find (hc : primrec_height_index_test) (h : exists_passing_height_index_test) :
    Computable fun i => Nat.find (h i) := by
  refine (Partrec.rfind hc.to_comp.partrec₂).of_eq_tot fun i => ?_
  refine Nat.mem_rfind.2 ⟨?_, fun hm => ?_⟩
  · simpa using Nat.find_spec (h i)
  · simpa using Nat.find_min (h i) hm

private lemma computable_sum_range_1 (hc : primrec_height_index_test) (h : exists_passing_height_index_test) :
    Computable fun g : ℕ => ∑ i ∈ Finset.range g, Nat.find (h i) := by
  have exists_square_parameter_configuration : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + Nat.find (h p.1) :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      ((computable_nat_find hc h).comp (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec Computable.id (Computable.const 0) exists_square_parameter_configuration).of_eq fun g => ?_
  induction g with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem finite_nat_bound_computable : height_bound_condition_2 := fun hc h =>
  (computable_sum_range_1 hc h).comp Computable.succ |>.of_eq fun _ => rfl

end w_arith.V.SchemeSetting_1
