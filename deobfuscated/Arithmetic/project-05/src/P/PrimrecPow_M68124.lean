module
public import P.FilteredFinsetCondition_M01028

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

private theorem primrec_pow : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨a, n⟩ := p
  show (fun x => a * x)^[n] 1 = a ^ n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

private theorem primrec_factorial_1 : Primrec Nat.factorial := by
  have h : Primrec (Nat.rec (motive := fun _ => ℕ) 1 fun k acc => (k + 1) * acc) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem primrec_sum_range_2 {α : Type*} [Primcodable α] {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun x n => ∑ i ∈ Finset.range n, f x i := by
  have h := Primrec.nat_rec (f := fun _ : α => 0) (g := fun x p => p.2 + f x p.1) (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  refine h.of_eq fun x n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem primrec_prime_finset : Primrec prime_index_bound := by
  have h_loc_22908 : Primrec prime_degree_bound :=
    Primrec.nat_add.comp (primrec_pow.comp (Primrec.nat_mul.comp (Primrec.const 60) Primrec.id)
      (Primrec.const 2)) (Primrec.const 100)
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (primrec_pow.comp h_loc_22908 Primrec.id))
    (Primrec.nat_mul.comp (Primrec.const 5)
      (primrec_pow.comp (Primrec.nat_mul.comp (Primrec.const 1200) Primrec.id) Primrec.id))

private theorem primrec_prime_set_bound : Primrec₂ prime_index_affine_step_bound := by
  have polynomial_differentiation : Primrec fun p : ℕ × ℕ => p.1 + 2 := Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 8)
          (primrec_pow.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))))
        (Primrec.nat_mul.comp (Primrec.const 2) (primrec_prime_finset.comp polynomial_differentiation)))
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
    (Primrec.const 1)

private theorem primrec_binary_bound_1 : Primrec₂ prime_index_bound_1 := by
  have hg : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have hj : Primrec fun p : ℕ × ℕ => p.2 + 1 := Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  have hsq : ∀ {f : ℕ × ℕ → ℕ}, Primrec f → Primrec fun p => f p ^ 2 :=
    fun hf => primrec_pow.comp hf (Primrec.const 2)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 128) (hsq hg)) (hsq hj))
        (Primrec.const 1))
      Primrec.fst)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 8) hj)
      (hsq (primrec_factorial_1.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 8) hg) hj) (Primrec.const 1)))))

private theorem primrec_sum_range_bound : Primrec₂ fun a j : ℕ =>
    ∑ g ∈ Finset.range (prime_index_affine_step_bound a j + 1),
      prime_index_bound_1 g (2 * (j + 1) * prime_index_affine_step_bound a j ^ (a + 1)) := by
  have h_loc_11894 : Primrec fun q : (ℕ × ℕ) × ℕ => prime_index_affine_step_bound q.1.1 q.1.2 :=
    primrec_prime_set_bound.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  have hf : Primrec₂ fun (p : ℕ × ℕ) (g : ℕ) =>
      prime_index_bound_1 g (2 * (p.2 + 1) * prime_index_affine_step_bound p.1 p.2 ^ (p.1 + 1)) :=
    primrec_binary_bound_1.comp Primrec.snd
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)))
        (primrec_pow.comp h_loc_11894 (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1))))
  exact (primrec_sum_range_2 hf).comp Primrec.id
    (Primrec.nat_add.comp (primrec_prime_set_bound.comp Primrec.fst Primrec.snd) (Primrec.const 1))

private theorem computable_prime_finset_bound {c : ℕ → ℕ → ℕ} (hc : Computable₂ c) :
    Computable (prime_family_step c) := by
  have hk : Computable fun k : ℕ => 60 * k := (Primrec.nat_mul.comp (Primrec.const 60) Primrec.id).to_comp
  exact Primrec.nat_add.to_comp.comp
    (primrec_pow.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (primrec_pow.to_comp.comp (Computable.const 4) hk)
        (hc.comp hk (Computable.const 1)))
      (Computable.const 2))
    (Computable.const 1)

theorem computability_criterion_2 : asymptotic_count_condition := by
  intro c hc
  have h_loc_15793 : Computable fun p : ℕ × ℕ => 8 * (p.2 + 1) * prime_family_step c (p.1 + 2) ^ (p.1 + 1) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.comp (Primrec.const 8) (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))).to_comp
      (primrec_pow.to_comp.comp
        ((computable_prime_finset_bound hc).comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).to_comp)
        (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).to_comp)
  exact (Primrec.nat_add.to_comp.comp h_loc_15793 primrec_sum_range_bound.to_comp).to₂

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
