module
public import P.NumberFieldDegreeCondition_M22588
public import P.ComputableFactorial_M41312

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

section Choose
variable {α : Type} [Primcodable α]

private theorem computable_choose_two {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).choose 2 :=
  (computable_nat_div (coeff_mul_sub_extremes_mem hf (computable_nat_sub hf (computable_const_nat 1))) (computable_const_nat 2)).of_eq fun a => (Nat.choose_two_right (f a)).symm

end Choose

theorem computability_criterion_4 : number_field_height_condition_24 := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have wed_100 : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.1 + 1, p.2.1, 2 * p.2.2 + 1) :=
    hA.comp ((add_residue_representatives hn (computable_const_nat 1)).pair ((add_residue_representatives hn (computable_const_nat 1)).pair (hd.pair (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) ht) (computable_const_nat 1)))))
  exact (add_residue_representatives (add_residue_representatives (computable_const_nat 1) hd) (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem hn hd) (add_residue_representatives (add_residue_representatives (computable_const_nat 3) hd)
    (add_residue_representatives (add_residue_representatives (add_residue_representatives hn (computable_const_nat 1)) wed_100) (coeff_mul_sub_extremes_mem hd (add_residue_representatives (add_residue_representatives hn (computable_const_nat 2)) wed_100)))))).of_eq fun _ => rfl

theorem computability_bound : number_field_basis_condition_1 := by
  intro A hA
  have hk : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have wed_100 : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.2.1, p.2.2) :=
    hA.comp ((add_residue_representatives hk (computable_const_nat 1)).pair (hd.pair ht))
  exact (add_residue_representatives (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem wed_100 (add_residue_representatives hk (computable_const_nat 1))) (coeff_mul_sub_extremes_mem hk hd))
    (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) hk) (add_residue_representatives hk (computable_const_nat 2)))) (computable_const_nat 1)).of_eq fun _ => rfl

theorem number_field_embedding_condition_holds_1 : number_field_embedding_condition_8 := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have wed_100 : Computable fun p : ℕ × ℕ × ℕ => A (p.1, p.2.1, (p.2.2 + 1) * (p.1.choose 2 + 1)) :=
    hA.comp (hn.pair (hd.pair (coeff_mul_sub_extremes_mem (add_residue_representatives ht (computable_const_nat 1)) (add_residue_representatives (computable_choose_two hn) (computable_const_nat 1)))))
  exact (add_residue_representatives wed_100 (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) hn) hn)).of_eq fun _ => rfl

theorem computability_condition_20 : number_field_discriminant_condition_3 := by
  intro A hA
  refine ⟨?_, ?_⟩
  · have hn : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have hd : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
    have wed_100 : Computable fun p : ℕ × ℕ => A (p.1, p.2, 0) := hA.comp (hn.pair (hd.pair (computable_const_nat 0)))
    exact (add_residue_representatives (add_residue_representatives (add_residue_representatives wed_100 (coeff_mul_sub_extremes_mem (add_residue_representatives (computable_choose_two hn) (computable_const_nat 1))
      (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) hn) (computable_const_nat 1)))) hn) (computable_const_nat 1)).of_eq fun _ => rfl
  · have wed_100 : Computable fun n : ℕ => A (n, 1, 0) := hA.comp (Computable.id.pair ((computable_const_nat 1).pair (computable_const_nat 0)))
    exact (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) wed_100) (computable_choose_two Computable.id)) (computable_const_nat 1)).of_eq fun _ => rfl

end w_arith.Roth_1.Subspace_1
