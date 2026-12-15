module
public import P.ScaledPowLtFactorial_M65462

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

namespace finite_natural_set_bound

variable {α : Type*} [Primcodable α]

theorem primrec_nat_pow_4 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq
    fun a n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, ← ih]

theorem primrec_pow {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a ^ g a :=
  primrec_nat_pow_4.comp hf hg

theorem primrec_log_bound {m k : α → ℕ} (hm : Primrec m) (hk : Primrec k) :
    Primrec fun a => finite_selection_bound (m a) (k a) :=
  primrec_pow (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hk hm)) hk

theorem primrec_log_bound_with_parameter {m k c : α → ℕ} (hm : Primrec m) (hk : Primrec k)
    (hc : Primrec c) : Primrec fun a => logarithmic_cardinality_bound (m a) (k a) (c a) := by
  have hS := primrec_log_bound hm hk
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.const 1) hS)
    (primrec_pow
      (Primrec.nat_mul.comp (primrec_pow (Primrec.nat_add.comp hc (Primrec.const 1)) hk)
        (primrec_pow (Primrec.nat_mul.comp hS (primrec_pow hk hk))
          (Primrec.nat_add.comp hk (Primrec.const 1))))
      hk)

theorem primrec_log_cutoff {k : α → ℕ} (hk : Primrec k) :
    Primrec fun a => logarithmic_count_bound (k a) :=
  primrec_pow (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.nat_add.comp hk (Primrec.const 1)) hk)

theorem primrec_finite_log_function {m k c : α → ℕ} (hm : Primrec m) (hk : Primrec k)
    (hc : Primrec c) : Primrec fun a => logarithmic_card_bound (m a) (k a) (c a) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 4) (primrec_log_bound_with_parameter hm hk hc))
      (primrec_pow (primrec_log_cutoff hk) (Primrec.const 2)))
    (Primrec.nat_mul.comp (Primrec.const 2) (primrec_pow hk hk))

theorem computable_sum_log_bounds {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ =>
      ∑ k ∈ Finset.range p.2, logarithmic_card_bound p.1 k (K (k - 1)) := by
  have hbound : Computable fun r : ℕ × ℕ × ℕ => logarithmic_card_bound r.1 r.2.1 r.2.2 :=
    (primrec_finite_log_function Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to_comp
  have h_loc_9650 : Computable fun q : ℕ × ℕ => (q.1, q.2, K (q.2 - 1)) :=
    Computable.pair Computable.fst (Computable.pair Computable.snd
      (hK.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).to_comp))
  have h_loc_5629 : Computable fun q : ℕ × ℕ => logarithmic_card_bound q.1 q.2 (K (q.2 - 1)) :=
    Computable.comp (f := fun r : ℕ × ℕ × ℕ => logarithmic_card_bound r.1 r.2.1 r.2.2)
      (g := fun q : ℕ × ℕ => (q.1, q.2, K (q.2 - 1))) hbound h_loc_9650
  have h_loc_7251 : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => (x.1.1, x.2.1) :=
    Computable.pair (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have exists_square_parameter_configuration : Computable fun x : (ℕ × ℕ) × ℕ × ℕ =>
      x.2.2 + logarithmic_card_bound x.1.1 x.2.1 (K (x.2.1 - 1)) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.comp (f := fun q : ℕ × ℕ => logarithmic_card_bound q.1 q.2 (K (q.2 - 1)))
        (g := fun x : (ℕ × ℕ) × ℕ × ℕ => (x.1.1, x.2.1)) h_loc_5629 h_loc_7251)
  refine (Computable.nat_rec (f := fun p : ℕ × ℕ => p.2) (g := fun _ => 0)
    (h := fun p q => q.2 + logarithmic_card_bound p.1 q.1 (K (q.1 - 1)))
    Computable.snd (Computable.const 0) exists_square_parameter_configuration.to₂).of_eq ?_
  rintro ⟨m, n⟩
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ, ← ih]

end finite_natural_set_bound

open finite_natural_set_bound in
theorem finite_nat_set_estimate : finite_natural_set_bound := by
  refine ⟨primrec_finite_log_function Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd), fun K hK => ?_⟩
  have hsum := computable_sum_log_bounds hK
  have h_loc_9650 : Computable fun m : ℕ => (m, m + 2) :=
    Computable.pair Computable.id (Primrec.nat_add.comp Primrec.id (Primrec.const 2)).to_comp
  have shear_error_le_max : Computable fun m : ℕ =>
      ∑ k ∈ Finset.range (m + 2), logarithmic_card_bound m k (K (k - 1)) :=
    Computable.comp (f := fun p : ℕ × ℕ =>
      ∑ k ∈ Finset.range p.2, logarithmic_card_bound p.1 k (K (k - 1)))
      (g := fun m : ℕ => (m, m + 2)) hsum h_loc_9650
  exact Primrec.nat_add.to_comp.comp (Computable.const 1) shear_error_le_max

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
