import P.DominantModulus_M75304
import P.LaurentMonomial_M37901

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1

def finite_size_bound (k B : ℕ) : ℕ := skolem_positivity_bound_degree_height k.factorial (B + 1)

def auxiliary_growth_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (k B : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    A n k d (2 * finite_size_bound k B * (B + 1))

def diagonal_growth_bound_1 (C : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  (Finset.range (k * (k + 2) + 1)).sup fun N => (Finset.range (k.factorial + 1)).sup fun d => C N d

def factorial_index_bound (k B : ℕ) : ℕ :=
  k * ((k + 1) * (B + 1)) ^ (k.factorial + 1) * (4 * finite_size_bound k B) ^ (k * (k.factorial + 1)) *
    (k * (k.factorial + 1)).factorial

def composite_count_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k B : ℕ) : ℕ :=
  auxiliary_growth_bound A k B * (1 + (k + 1) * (B + 1) + diagonal_growth_bound_1 C k * (B + 2)) +
    4 * finite_size_bound k B * factorial_index_bound k B + B + 4

section Computable

variable {α : Type*} [Primcodable α]

private theorem primrec_nat_pow_3 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem primrec_factorial : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computable_nat_add_2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_mul_2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow_1 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_nat_pow_3.to_comp.comp hf hg

private theorem computable_factorial {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrec_factorial.to_comp.comp hf

private theorem computable_sup_range_1 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => (Finset.range (N a)).sup (F a) := by
  refine (Computable.nat_rec (h := fun a p => max (F a p.1) p.2) hN (.const 0)
    (Primrec.nat_max.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ← ih]

private theorem computable_finset_bound_2 {k B : α → ℕ} (hk : Computable k) (hB : Computable B) :
    Computable fun a => finite_size_bound (k a) (B a) := by
  unfold finite_size_bound skolem_positivity_bound_degree_height
  exact computable_mul_2 (.const 2) (computable_nat_pow_1 (.const 3)
    (computable_mul_2 (computable_factorial hk) (computable_nat_add_2
      (computable_mul_2 (.const 4) (computable_nat_add_2 hB (.const 1))) (.const 1))))

end Computable

theorem computable_combined_bound_2 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) (hB : Computable₂ B) :
    Computable₂ fun k H => composite_count_bound A C k (B k H) := by
  have hk : Computable fun p : ℕ × ℕ => p.1 := .fst
  have hB' : Computable fun p : ℕ × ℕ => B p.1 p.2 := hB
  have hG := computable_finset_bound_2 hk hB'
  have h_loc_20630 : Computable fun p : ℕ × ℕ => auxiliary_growth_bound A p.1 (B p.1 p.2) := by
    unfold auxiliary_growth_bound
    refine computable_sup_range_1 (computable_nat_add_2 hk (.const 1)) ?_
    refine computable_sup_range_1 (computable_nat_add_2 (computable_factorial (hk.comp .fst)) (.const 1)) ?_
    exact hA.comp ((Computable.snd.comp .fst).pair ((hk.comp (Computable.fst.comp .fst)).pair
      (Computable.snd.pair (computable_mul_2 (computable_mul_2 (.const 2)
        (hG.comp (Computable.fst.comp .fst))) (computable_nat_add_2 (hB'.comp
          (Computable.fst.comp .fst)) (.const 1))))))
  have h_loc_18780 : Computable fun p : ℕ × ℕ => diagonal_growth_bound_1 C p.1 := by
    unfold diagonal_growth_bound_1
    refine computable_sup_range_1 (computable_nat_add_2 (computable_mul_2 hk (computable_nat_add_2 hk (.const 2)))
      (.const 1)) ?_
    refine computable_sup_range_1 (computable_nat_add_2 (computable_factorial (hk.comp .fst)) (.const 1)) ?_
    exact hC.comp ((Computable.snd.comp .fst).pair .snd)
  have hE : Computable fun p : ℕ × ℕ => p.1 * (p.1.factorial + 1) :=
    computable_mul_2 hk (computable_nat_add_2 (computable_factorial hk) (.const 1))
  have hP : Computable fun p : ℕ × ℕ => factorial_index_bound p.1 (B p.1 p.2) := by
    unfold factorial_index_bound
    exact computable_mul_2 (computable_mul_2 (computable_mul_2 hk (computable_nat_pow_1
      (computable_mul_2 (computable_nat_add_2 hk (.const 1)) (computable_nat_add_2 hB' (.const 1)))
      (computable_nat_add_2 (computable_factorial hk) (.const 1))))
      (computable_nat_pow_1 (computable_mul_2 (.const 4) hG) hE)) (computable_factorial hE)
  unfold composite_count_bound
  exact computable_nat_add_2 (computable_nat_add_2 (computable_nat_add_2 (computable_mul_2 h_loc_20630
    (computable_nat_add_2 (computable_nat_add_2 (.const 1) (computable_mul_2 (computable_nat_add_2 hk (.const 1))
      (computable_nat_add_2 hB' (.const 1)))) (computable_mul_2 h_loc_18780 (computable_nat_add_2 hB' (.const 2)))))
    (computable_mul_2 (computable_mul_2 (.const 4) hG) hP)) hB') (.const 4)

end w_arith.Roth_1.Positivity_1
