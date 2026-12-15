import P.PolynomialSizeBounds_M51912
import P.ZeroFamilyAdmissible_M37779
import P.PrimitiveRecursiveConditionHolds_M37572
import P.ComputableBlockSizeOfPrimitiveRecursio_M69720

namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open w_arith.V.EffectiveForm_1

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

theorem computable_base_bound : Computable (baseBound_1 E.constantZero_1 blockSize_1) := by
  have hB : Computable E.constantZero_1 := E.MultiplicativeMajorantFamily.fueter_polya_conjecture_holds_2.2 _ _ E.ConstantFamily_1.component_count_le E.MultiplicativeMajorantFamily.fueter_polya_conjecture_holds_2.1
  have hs : Computable blockSize_1 := E.MultiplicativeMajorantFamily.computable_block_size_of_primitive_recursion E.MultiplicativeMajorantFamily.primitive_recursive_condition_holds E.MultiplicativeMajorantFamily.primitive_recursion_condition_holds
  have add : ∀ c, Computable fun k : ℕ => k + c := fun c =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const c)
  have term : Computable fun j => (E.constantZero_1 (blockSize_1 j) + 1) * (blockSize_1 j + 1) :=
    Primrec.nat_mul.to_comp.comp ((add 1).comp (hB.comp hs)) ((add 1).comp hs)
  have pow : Computable₂ fun a b : ℕ => a ^ b := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact Primrec.nat_add.to_comp.comp (pow.comp (add 2) (add 2)) ((computable_sum_range_3 term).comp (add 1))

end w_arith.scalar_extension_condition_1.EffectiveForm_1
