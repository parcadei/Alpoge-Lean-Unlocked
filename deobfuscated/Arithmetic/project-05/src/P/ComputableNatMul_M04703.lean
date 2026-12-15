module
public import P.DegreeMajorant_M53100

@[expose] public section

namespace Corollaries_1

variable {α : Type} [Primcodable α]

private theorem computable_nat_add_3 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem com_126 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_polynomial_part_pow {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem sum_range_eq_rec (f : ℕ → ℕ) (n : ℕ) :
    ∑ e ∈ Finset.range (n + 1), f e =
      Nat.rec (motive := fun _ => ℕ) (f 0) (fun k s => f (k + 1) + s) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, add_comm]

private theorem computable_sum_range_3 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun d => ∑ e ∈ Finset.range (d + 1), f e := by
  have step : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) => f (q.1 + 1) + q.2 :=
    computable_nat_add_3 (hf.comp (computable_nat_add_3 (Computable.fst.comp Computable.snd)
      (Computable.const 1))) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.id (Computable.const (f 0)) step).of_eq fun d =>
    (sum_range_eq_rec f d).symm

private theorem computable_field_bound_1 : Computable₂ field_height_bound_2 :=
  show Computable fun p : ℕ × ℕ =>
      3 ^ p.2 * (p.1 * (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1)) from
    com_126 (computable_polynomial_part_pow (Computable.const 3) Computable.snd)
      (com_126 Computable.fst
        (computable_polynomial_part_pow
          (computable_nat_add_3
            (com_126
              (computable_polynomial_part_pow (Computable.const 2)
                (computable_nat_add_3 Computable.fst (Computable.const 1)))
              (computable_polynomial_part_pow (Computable.const 9)
                (com_126 Computable.fst Computable.snd)))
            (Computable.const 1))
          (computable_nat_add_3 Computable.fst (Computable.const 1))))

private theorem computable_finset_bound {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable (degree_majorant B) :=
  show Computable fun d => (d + 1) * (∑ e ∈ Finset.range (d + 1), B e 1 + 1) from
    com_126 (computable_nat_add_3 Computable.id (Computable.const 1))
      (computable_nat_add_3 (computable_sum_range_3 (hB.comp Computable.id (Computable.const 1)))
        (Computable.const 1))

private theorem computable_degree_sum {A : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) : Computable (combined_degree_bound A C) :=
  computable_sum_range_3 (computable_nat_add_3 (hA.comp Computable.id (Computable.const 0)) hC)

private theorem computable_intermediate_field_bound {A : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) : Computable (quadratic_combined_degree_bound A C) :=
  have hM := computable_degree_sum hA hC
  show Computable fun d =>
      2 * (5 + combined_degree_bound A C d + combined_degree_bound A C d * combined_degree_bound A C d * d) from
    com_126 (Computable.const 2)
      (computable_nat_add_3 (computable_nat_add_3 (Computable.const 5) hM)
        (com_126 (com_126 hM hM) Computable.id))

private theorem computable_scaled_field_bound {A : ℕ → ℕ → ℕ} {C g : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) (hg : Computable g) : Computable (degree_majorant_1 A C g) :=
  have hK := computable_intermediate_field_bound hA hC
  show Computable fun d => quadratic_combined_degree_bound A C d * g d + quadratic_combined_degree_bound A C d + 1 from
    computable_nat_add_3 (computable_nat_add_3 (com_126 hK hg) hK) (Computable.const 1)

theorem finite_set_computability_condition : intermediate_field_condition_56 :=
  ⟨computable_finset_bound computable_field_bound_1, fun _ _ hA hC =>
    computable_scaled_field_bound hA hC (computable_finset_bound computable_field_bound_1)⟩

end Corollaries_1
