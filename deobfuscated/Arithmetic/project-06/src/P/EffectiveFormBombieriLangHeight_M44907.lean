module
public import P.Bounded_M51105

@[expose] public section

namespace w_arith.V.EffectiveForm_1

private theorem computable_parametric_iterate {G : ℕ → ℕ} (hG : Computable G) :
    Computable fun p : ℕ × ℕ => G^[p.1] p.2 := by
  have h : Computable fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) p.2 (fun _ y => G y) p.1 :=
    Computable.nat_rec Computable.fst Computable.snd
      (hG.comp (Computable.snd.comp Computable.snd)).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨n, b⟩ := p
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]

theorem effective_form_bombieri_lang_height : bombieri_lang_height_conjecture := fun G hG => by
  have hI := computable_parametric_iterate hG
  have h_loc_21002 : Computable fun b : ℕ => G^[99] b :=
    hI.comp ((Computable.const 99).pair Computable.id)
  exact (hI.comp (h_loc_21002.pair Computable.id)).of_eq fun b => rfl

end w_arith.V.EffectiveForm_1
