module
public import P.NumberFieldDegreeCondition_M22588
public import P.ComputableFactorial_M41312

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

theorem sup_range_eq_rec (F : ℕ → ℕ) (m : ℕ) :
    (Finset.range m).sup F = Nat.rec (motive := fun _ => ℕ) 0 (fun k x => max (F k) x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ih]

theorem computable_finset_bound_1 {A : ℕ × ℕ × ℕ → ℕ} (hA : Computable A) :
    Computable fun p : ℕ × ℕ => ideal_bound (fun n d t => A (n, d, t)) p.1 p.2 := by
  have exists_square_parameter_configuration : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => max (A (x.2.1, x.1.2, 0)) x.2.2 :=
    Primrec.nat_max.to_comp.comp
      (hA.comp ((Computable.fst.comp Computable.snd).pair
        ((Computable.snd.comp Computable.fst).pair (computable_const_nat 0))))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) Computable.fst (computable_const_nat 0) exists_square_parameter_configuration.to₂).of_eq fun p =>
    (sup_range_eq_rec (fun n => A (n, p.2, 0)) p.1).symm

theorem number_field_uniformity_condition_holds : number_field_uniformity_condition := by
  intro A extension_set_of_finset hA extension_size_le
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have he : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hc : Computable fun p : ℕ × ℕ × ℕ => extension_set_of_finset p.2.2 := extension_size_le.comp hd
  have hM : Computable fun p : ℕ × ℕ × ℕ => ideal_bound (fun n d t => A (n, d, t)) p.1 p.2.2 :=
    ((computable_finset_bound_1 hA).comp (hn.pair hd)).of_eq fun _ => rfl
  have hq : Computable fun p : ℕ × ℕ × ℕ => 2 * (p.1 ^ 2 + 2) :=
    coeff_mul_sub_extremes_mem (computable_const_nat 2) (add_residue_representatives (cartier_operator_pow_sub_pow hn (computable_const_nat 2)) (computable_const_nat 2))
  have hE : Computable fun p : ℕ × ℕ × ℕ =>
      2 * extension_set_of_finset p.2.2 * (2 * (p.1 ^ 2 + 2) * (p.1 + 1 + p.1 * p.2.1) + ideal_bound (fun n d t => A (n, d, t)) p.1 p.2.2) +
        (extension_set_of_finset p.2.2 * (2 * (p.1 ^ 2 + 2) * p.1 * p.2.1)) ^ 2 :=
    add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) hc) (add_residue_representatives (coeff_mul_sub_extremes_mem hq (add_residue_representatives (add_residue_representatives hn (computable_const_nat 1)) (coeff_mul_sub_extremes_mem hn he))) hM))
      (cartier_operator_pow_sub_pow (coeff_mul_sub_extremes_mem hc (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem hq hn) he)) (computable_const_nat 2))
  exact hE.of_eq fun p => by rw [extension_degree_budget]

end w_arith.Roth_1.Subspace_1
