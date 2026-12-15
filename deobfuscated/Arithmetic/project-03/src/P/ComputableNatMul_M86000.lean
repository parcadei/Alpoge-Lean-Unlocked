module

public import P.NumberFieldCoordinateCondition_M82179

@[expose] public section

namespace w_arith.Roth_1.Subspace_1

variable {α : Type} [Primcodable α]

private theorem primrec_nat_pow : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem primrec_factorial_1 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [id_eq] at ih ⊢
    rw [Nat.factorial_succ, ← ih]

private theorem computable_nat_add_3 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem com_126 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_polynomial_part_pow {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_nat_pow.to_comp.comp hf hg

private theorem computable_factorial_1 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrec_factorial_1.to_comp.comp hf

private theorem computable_matrix_entry_bound {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => matrix_entry_bound_2 (f a) (g a) := by
  unfold matrix_entry_bound_2
  exact com_126 (computable_factorial_1 hf)
    (computable_polynomial_part_pow (computable_nat_add_3 hg (Computable.const 1)) hf)

private theorem computable_matrix_bound {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => unit_product_matrix_height_bound (f a) (g a) := by
  unfold unit_product_matrix_height_bound
  exact com_126 (com_126 (computable_nat_add_3 hf (Computable.const 1))
    (computable_matrix_entry_bound hf hg)) (computable_nat_add_3 hg (Computable.const 1))

private theorem computable_finite_set_bound {A : ℕ → ℕ} (hA : Computable A) {f : α → ℕ}
    (hf : Computable f) : Computable fun a => matrix_growth_bound A (f a) := by
  have hrec : Computable fun s : ℕ =>
      Nat.rec (motive := fun _ => ℕ) (A 0) (fun y sum => sum + A (y + 1)) s :=
    Computable.nat_rec Computable.id (Computable.const (A 0))
      (computable_nat_add_3 (Computable.snd.comp Computable.snd)
        (hA.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine (hrec.comp hf).of_eq fun a => ?_
  unfold matrix_growth_bound
  induction f a with
  | zero => simp
  | succ n ih => simp only at ih ⊢; rw [Finset.sum_range_succ, ← ih]

private theorem computable_matrix_family_bound {A : ℕ → ℕ} (hA : Computable A) {s G P : α → ℕ}
    (hs : Computable s) (hG : Computable G) (hP : Computable P) :
    Computable fun a => unit_product_matrix_size_bound A (s a) (G a) (P a) := by
  unfold unit_product_matrix_size_bound
  have hs1 := computable_nat_add_3 hs (Computable.const 1)
  exact com_126 (computable_polynomial_part_pow (com_126 (com_126 (Computable.const 2)
    (computable_polynomial_part_pow hG hs1)) (computable_polynomial_part_pow hP hs1)) (computable_finite_set_bound hA hs)) hG

private theorem computable_polynomial_family_degree {A : ℕ → ℕ} (hA : Computable A) {s L H : α → ℕ}
    (hs : Computable s) (hL : Computable L) (hH : Computable H) :
    Computable fun a => polynomial_family_degree A (s a) (L a) (H a) := by
  unfold polynomial_family_degree
  have hF := computable_matrix_entry_bound hL hH
  exact computable_nat_add_3 (computable_nat_add_3 hF (computable_factorial_1 hF))
    (com_126 (computable_nat_add_3 hs (Computable.const 2))
      (computable_matrix_family_bound hA hs (computable_matrix_bound hL hH)
        (computable_nat_add_3 hH (Computable.const 1))))

private theorem computable_matrix_height_bound {A : ℕ → ℕ} (hA : Computable A) {s L H : α → ℕ}
    (hs : Computable s) (hL : Computable L) (hH : Computable H) :
    Computable fun a => polynomial_family_height_budget A (s a) (L a) (H a) := by
  unfold polynomial_family_height_budget
  have hle_101 := computable_nat_add_3 hH (Computable.const 1)
  exact computable_nat_add_3 hle_101 (com_126 (com_126 hs hle_101)
    (computable_polynomial_part_pow hle_101 (computable_polynomial_family_degree hA hs hL hH)))

theorem computable_combinatorial_bound : uniform_polynomial_bound_16 := by
  intro A hA
  have hs : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hL : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hD : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hH : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  unfold linear_system_bound
  have hF := computable_matrix_entry_bound hL hH
  exact computable_nat_add_3 (computable_nat_add_3 (computable_polynomial_family_degree hA hs hL hH) hF)
    (com_126 (com_126 hL hF) (computable_nat_add_3 (computable_matrix_height_bound hA hs hL hH)
      (com_126 (com_126 hD (computable_nat_add_3 hH (Computable.const 1))) hF)))

end w_arith.Roth_1.Subspace_1
