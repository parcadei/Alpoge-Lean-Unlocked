module
public import P.Bounded_M51105
public import Mathlib.Computability.Partrec

@[expose] public section

namespace w_arith.AnalyticHypotheses
open w_arith.V.EffectiveForm_1

theorem computable_parametric_iterate {G : ℕ → ℕ} (hG : Computable G) : Computable fun x : ℕ × ℕ => G^[x.1] x.2 := by
  have h : Computable fun x : ℕ × ℕ => Nat.rec (motive := fun _ => ℕ) x.2 (fun _ IH => G IH) x.1 :=
    Computable.nat_rec Computable.fst Computable.snd (hG.comp (Computable.snd.comp Computable.snd)).to₂
  refine h.of_eq fun ⟨n, b⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]

theorem effective_form_bombieri_lang_height : bombieri_lang_height_conjecture := by
  intro G hG
  have h := computable_parametric_iterate hG
  exact (h.comp ((h.comp ((Computable.const 99).pair Computable.id)).pair Computable.id)).of_eq
    fun _ => rfl

end w_arith.AnalyticHypotheses
