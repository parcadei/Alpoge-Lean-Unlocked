import P.PrimitiveRecursionCondition_M08933
import P.ComputableConstNat_M19983

namespace w_arith.E.MultiplicativeMajorantFamily
open w_arith w_arith.translated_modular_norm

theorem primitive_recursive_condition_holds : primitive_recursion_condition_2 := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primitive_recursion_condition_holds : primitive_recursion_condition_1 := fun _ _ _ _ hf hg =>
  ⟨add_residue_representatives hf hg, coeff_mul_sub_extremes_mem hf hg, cartier_operator_pow_sub_pow hf hg, Primrec.nat_max.to_comp.comp hf hg,
      Primrec.nat_sub.to_comp.comp hf hg⟩

end w_arith.E.MultiplicativeMajorantFamily
