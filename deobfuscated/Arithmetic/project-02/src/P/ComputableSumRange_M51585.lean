module
public import P.PolynomialSizeBounds_M51912

@[expose] public section

namespace w_arith.V.EffectiveForm_1

private theorem computable_sum_range_3 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun n => ∑ j ∈ Finset.range n, f j := by
  have h : Computable fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s + f j) n :=
    Computable.nat_rec Computable.id (Computable.const 0) <|
      Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.fst.comp Computable.snd)) |>.to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem computable_base_bound {B blockSize_1 : ℕ → ℕ} (hB : Computable B) (hs : Computable blockSize_1) :
    Computable (baseBound_1 B blockSize_1) := by
  have add : ∀ c, Computable fun k : ℕ => k + c := fun c =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const c)
  have term : Computable fun j => (B (blockSize_1 j) + 1) * (blockSize_1 j + 1) :=
    Primrec.nat_mul.to_comp.comp ((add 1).comp (hB.comp hs)) ((add 1).comp hs)
  have pow : Computable₂ fun a b : ℕ => a ^ b := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact Primrec.nat_add.to_comp.comp (pow.comp (add 2) (add 2))
    ((computable_sum_range_3 term).comp (add 1))

private theorem computable_iterate_jump (blo_104 : bombieri_lang_height_conjecture) {G : ℕ → ℕ} (hG : Computable G) :
    ∀ n, Computable (jump_1^[n] G)
  | 0 => hG
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact blo_104 _ (computable_iterate_jump blo_104 hG n)

theorem effective_faltings_coset_estimate : effective_faltings_cosets_5 := by
  intro blo_104 B blockSize_1 hB hs szp_100
  have he : Computable (vojtaBound_1 B blockSize_1) :=
    computable_iterate_jump blo_104 (computable_base_bound hB hs) 7
  exact ⟨he, vojtaBound_1 B blockSize_1, faltings_coset_bound (vojtaBound_1 B blockSize_1), he, he.comp Primrec.nat_add.to_comp,
    szp_100.2.1⟩

end w_arith.V.EffectiveForm_1
