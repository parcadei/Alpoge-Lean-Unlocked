module
public import P.Bounded_M51105

@[expose] public section

namespace w_arith.V.EffectiveForm_1

private theorem computable_parametric_iterate {G f g : ℕ → ℕ} (hG : Computable G) (hf : Computable f)
    (hg : Computable g) : Computable fun b => G^[f b] (g b) :=
  (Computable.nat_rec hf hg (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => by
    induction f b <;> simp [*, -Function.iterate_succ, Function.iterate_succ']

theorem effective_form_bombieri_lang_height : bombieri_lang_height_conjecture := fun _ hG =>
  computable_parametric_iterate hG (computable_parametric_iterate hG (Computable.const 99) Computable.id) Computable.id

end w_arith.V.EffectiveForm_1
