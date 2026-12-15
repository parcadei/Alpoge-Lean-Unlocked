module

public import P.SkolemZerosPeriodic_M75280

@[expose] public section

namespace w_arith.Roth_1.Subspace_1

variable {α : Type*} [Primcodable α]

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem primrec_factorial_1 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computable_nat_add_3 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem com_126 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_polynomial_part_pow {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_pow.to_comp.comp hf hg

private theorem computable_factorial_1 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrec_factorial_1.to_comp.comp hf

private theorem computable_sum_range_1 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => ∑ i ∈ Finset.range (N a), F a i := by
  refine (Computable.nat_rec (h := fun a p => F a p.1 + p.2) hN (.const 0)
    (Primrec.nat_add.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; exact Nat.add_comm _ _

private theorem computable_torsion_bound {d : α → ℕ} (hd : Computable d) :
    Computable fun a => torsionBound_1 (d a) := by
  unfold torsionBound_1
  exact computable_polynomial_part_pow (com_126 (.const 2) hd) (computable_nat_add_3 hd (.const 1))

private theorem computable_skolem_period {N : α → ℕ} (hN : Computable N) :
    Computable fun a => skolemPeriod_1 (N a) := by
  unfold skolemPeriod_1
  exact computable_factorial_1 (computable_torsion_bound (computable_factorial_1 hN))

private theorem computable_integral_parameter_1 {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => recurrence_length_bound (N a) (M a) := by
  unfold recurrence_length_bound
  exact com_126 (computable_factorial_1 hN) (computable_polynomial_part_pow (com_126
    (computable_polynomial_part_pow hN hN) (computable_polynomial_part_pow (computable_nat_add_3 hM (.const 1)) hN)) hN)

private theorem computable_integral_interval_bound {N M L R : α → ℕ} (hN : Computable N)
    (hM : Computable M) (hL : Computable L) (hR : Computable R) :
    Computable fun a => auxiliary_dimension (N a) (M a) (L a) (R a) := by
  unfold auxiliary_dimension
  exact com_126 (com_126 (com_126 (computable_polynomial_part_pow hN (.const 2))
    (computable_polynomial_part_pow (computable_nat_add_3 hM (.const 1)) hL))
    (computable_polynomial_part_pow (com_126 (.const 2) hL) hN)) hR

private theorem computable_integral_bound_1 {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => recurrence_height_bound (N a) (M a) := by
  unfold recurrence_height_bound
  exact computable_integral_interval_bound hN hM (computable_skolem_period hN)
    (computable_integral_parameter_1 hN hM)

private theorem computable_finset_envelope {A : ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) {N : α → ℕ}
    (hN : Computable N) : Computable fun a => skolem_factorial_range_sum A (N a) := by
  have hN' : Computable fun p : α × ℕ => N p.1 := hN.comp .fst
  have inner : Computable fun p : α × ℕ =>
      ∑ d ∈ Finset.range ((N p.1).factorial + 1), A p.2 (N p.1) d :=
    computable_sum_range_1 (computable_nat_add_3 (computable_factorial_1 hN') (.const 1))
      (hA.comp (Computable.pair (Computable.snd.comp .fst)
        (Computable.pair (hN'.comp .fst) .snd)))
  unfold skolem_factorial_range_sum
  exact computable_sum_range_1 (computable_nat_add_3 hN (.const 1)) inner

private theorem computable_finset_majorant {C : ℕ → ℕ → ℕ}
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N : α → ℕ}
    (hN : Computable N) : Computable fun a => auxiliary_size_bound_3 C (N a) := by
  have hN' : Computable fun p : α × ℕ => N p.1 := hN.comp .fst
  have inner : Computable fun p : α × ℕ =>
      ∑ d ∈ Finset.range ((N p.1).factorial + 1), C p.2 d :=
    computable_sum_range_1 (computable_nat_add_3 (computable_factorial_1 hN') (.const 1))
      (hC.comp (Computable.pair (Computable.snd.comp .fst) .snd))
  unfold auxiliary_size_bound_3
  exact computable_sum_range_1 (computable_nat_add_3 hN (.const 1)) inner

private theorem computable_double_envelope {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => skolem_bound_2 A C (N a) (M a) := by
  have hR := computable_integral_bound_1 hN hM
  unfold skolem_bound_2
  exact computable_nat_add_3 (computable_nat_add_3 (com_126 (computable_finset_envelope hA hN)
    (computable_nat_add_3 (computable_nat_add_3 (computable_nat_add_3 (.const 1)
      (com_126 (computable_skolem_period hN) (computable_nat_add_3 hM (.const 1))))
      (com_126 hN hR))
      (com_126 (computable_finset_majorant hC hN) (computable_nat_add_3 hM (.const 2))))) hR)
    (.const 1)

private theorem computable_finite_bound_1 {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => combined_parameter_bound_1 A C (N a) (M a) := by
  have term : Computable fun p : α × ℕ =>
      skolemPeriod_1 p.2 * (skolem_bound_2 A C p.2 (M p.1) + 1) :=
    com_126 (computable_skolem_period .snd)
      (computable_nat_add_3 (computable_double_envelope hA hC .snd (hM.comp .fst)) (.const 1))
  unfold combined_parameter_bound_1
  exact computable_nat_add_3 (computable_sum_range_1 (computable_nat_add_3 hN (.const 1)) term) hN

private theorem computable_double_majorant {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => combined_degree_bound_of_two_parameters A C (N a) (M a) := by
  unfold combined_degree_bound_of_two_parameters
  exact computable_nat_add_3 (computable_finite_bound_1 hA hC hN hM) (computable_skolem_period hN)

theorem skolem_recurrence_condition_holds_1 : skolem_recurrence_condition_1 := by
  intro A C hA hC
  exact ⟨computable_skolem_period Computable.id,
    computable_finite_bound_1 hA hC .fst .snd,
    computable_double_majorant hA hC .fst .snd⟩

end w_arith.Roth_1.Subspace_1
