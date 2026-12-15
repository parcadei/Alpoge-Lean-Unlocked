module
public import P.NumberFieldDegreeCondition_M22588
public import P.ComputableFactorial_M41312

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

theorem recursive_independence_bound_succ (A : ℕ → ℕ → ℕ → ℕ → ℕ) (d t m : ℕ) : recursive_independence_bound A (m + 1) d t =
    Nat.rec (motive := fun _ => ℕ) d
      (fun k x => max (d * (k + 3 + A (k + 2) (k + 3) d t)) (x * (2 + A (k + 2) (k + 3) d t))) m := by
  induction m with
  | zero => exact (by rw [recursive_independence_bound] : recursive_independence_bound A 1 d t = d)
  | succ m ih => rw [recursive_independence_bound, ih]

theorem effective_computability_condition : number_field_degree_condition_18 := by
  intro A hA
  have hm : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have exists_square_parameter_configuration : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
      max (x.1.1.2.1 * (x.2.1 + 3 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2)))
        (x.2.2 * (2 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2))) := by
    have f1 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have k : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
    have e : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    have wed_100 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
        A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2) :=
      hA.comp ((add_residue_representatives k (computable_const_nat 2)).pair ((add_residue_representatives k (computable_const_nat 3)).pair ((hd.comp f1).pair (ht.comp f1))))
    exact Primrec.nat_max.to_comp.comp (coeff_mul_sub_extremes_mem (hd.comp f1) (add_residue_representatives (add_residue_representatives k (computable_const_nat 3)) wed_100))
      (coeff_mul_sub_extremes_mem e (add_residue_representatives (computable_const_nat 2) wed_100))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd (hd.comp Computable.fst) exists_square_parameter_configuration.to₂
  refine (Computable.nat_casesOn hm (computable_const_nat 0) hrec.to₂).of_eq fun p => ?_
  obtain ⟨n, d, t⟩ := p
  cases n with
  | zero => exact (by rw [recursive_independence_bound] : recursive_independence_bound (fun n R d t => A (n, R, d, t)) 0 d t = 0).symm
  | succ m => exact (recursive_independence_bound_succ (fun n R d t => A (n, R, d, t)) d t m).symm

end w_arith.Roth_1.Subspace_1
