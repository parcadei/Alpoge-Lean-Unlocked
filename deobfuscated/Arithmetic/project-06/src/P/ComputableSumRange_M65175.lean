import P.IterateUpperBound_M49271

namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open w_arith.V.EffectiveForm_1 (jump_1)

namespace subextension_condition_1

private theorem sum_range_eq_rec (h : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range k, h j = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + h y) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]

private theorem computable_sum_range_3 {h : ℕ → ℕ} (hh : Computable h) :
    Computable fun k => ∑ j ∈ Finset.range k, h j := by
  simp only [sum_range_eq_rec]
  exact Computable.nat_rec Computable.id (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hh.comp (Computable.fst.comp Computable.snd))).to₂

private theorem computable_base_bound {B : ℕ → ℕ} (hB : Computable B) : Computable (baseBound_1 B) := by
  have log_height_add_le_of_finrank_le : ∀ m, Computable fun k : ℕ => k + m := fun m =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const m)
  have ten_101 : Computable fun k : ℕ => (k + 2) ^ (k + 2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (log_height_add_le_of_finrank_le 2) (log_height_add_le_of_finrank_le 2)
  exact Primrec.nat_add.to_comp.comp ten_101 ((computable_sum_range_3 hB).comp (log_height_add_le_of_finrank_le 1))

private theorem computable_iterated_jump (blo_104 : w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture) {G : ℕ → ℕ} (hG : Computable G)
    (n : ℕ) : Computable (jump_1^[n] G) := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact blo_104 _ ih

end subextension_condition_1

open subextension_condition_1 in
theorem subextension_condition_holds : subextension_condition_1 := fun blo_104 _ hB =>
  computable_iterated_jump blo_104 (computable_base_bound hB) 7

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
