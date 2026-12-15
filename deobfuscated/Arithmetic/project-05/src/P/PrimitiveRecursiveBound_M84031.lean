import P.IsComputable_M56867
import P.EffectiveFormBombieriLangHeight_M29224

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

theorem primitive_recursive_bound_6 : recursive_function_condition := by
  have h₀ : Computable fun b => ack (4 * b + 21) (b + 5) := computable₂_ack.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 21)).to_comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp
  have all : ∀ i, Computable (jump_1^[i] fun b => ack (4 * b + 21) (b + 5)) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact effective_form_bombieri_lang_height _ ih
  exact all 10

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
