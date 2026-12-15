import P.PrimitiveRecursionCondition_M79687
import P.ComputableConstNat_M19983

namespace w_arith.E.MultiplicativeMajorantFamily
open w_arith w_arith.translated_modular_norm

theorem primitive_recursive_condition_holds : primitive_recursion_condition_2 := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primitive_recursion_condition_holds : primitive_recursion_condition_1 := fun _ _ _ _ hf hg =>
  ⟨add_residue_representatives hf hg, coeff_mul_sub_extremes_mem hf hg, cartier_operator_pow_sub_pow hf hg, Primrec.nat_max.to_comp.comp hf hg, Primrec.nat_sub.to_comp.comp hf hg⟩

theorem computability_of_primrec : primitive_recursive_condition_4 := by
  intro α _ f m n hf hm hn
  have key : ∀ (k a : ℕ), Nat.rec (motive := fun _ => ℕ) a (fun _ IH => f IH) k = f^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  exact (Computable.nat_rec (h := fun _ p => f p.2) hm hn
    (hf.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun x => key _ _

theorem natural_computability_condition_1 : effective_computation_condition := by
  have key : ∀ m n : ℕ, (fun y => 2 ^ y)^[m] n = tower_1 m n := by
    intro m n
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
  exact (computability_of_primrec (ℕ × ℕ) (fun y => 2 ^ y) Prod.fst Prod.snd (cartier_operator_pow_sub_pow (computable_const_nat 2) Computable.id) Computable.fst
    Computable.snd).of_eq fun p => key _ _

end w_arith.E.MultiplicativeMajorantFamily
