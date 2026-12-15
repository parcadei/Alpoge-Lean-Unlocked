module
public import P.Specialise_M96793
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Corollaries_1.GeneratedCotangent_1

theorem computable_iterated_jump (blo_104 : w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture) {G : ℕ → ℕ} (hG : Computable G)
    (i : ℕ) : Computable (w_arith.V.EffectiveForm_1.jump_1^[i] G) := by
  induction i with
  | zero => exact hG
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact blo_104 _ ih

theorem computable_faltings_coset_bound {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (w_arith.V.EffectiveForm_1.faltings_coset_bound G) :=
  hG.comp Primrec.nat_add.to_comp

end Corollaries_1.GeneratedCotangent_1
