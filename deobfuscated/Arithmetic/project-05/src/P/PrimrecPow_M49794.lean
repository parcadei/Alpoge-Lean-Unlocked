module
public import P.NatBoundOfNaturalInequalities_M82168

@[expose] public section

namespace Corollaries_1.PrimeExponentialSum

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem find_greatest_two_pow_eq_log (n : ℕ) :
    Nat.findGreatest (fun k => 2 ^ k ≤ n) n = Nat.log 2 n := by
  rw [Nat.findGreatest_eq_iff]
  refine ⟨Nat.log_le_self 2 n, fun h => Nat.pow_log_le_self 2 ?_, fun k hk _ analytic_bound_of_normalizer_reduction => ?_⟩
  · rintro rfl
    simp at h
  · exact hk.not_ge (Nat.le_log_of_pow_le one_lt_two analytic_bound_of_normalizer_reduction)

theorem primrec_log_two : Primrec (Nat.log 2) :=
  (Primrec.nat_findGreatest (p := fun n k => 2 ^ k ≤ n) Primrec.id
    (Primrec.nat_le.comp (primrec_pow.comp (Primrec.const 2) Primrec.snd) Primrec.fst)).of_eq
    find_greatest_two_pow_eq_log

theorem primrec_polynomial_prime_bound : Primrec₂ prime_degree_cutoff :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (primrec_pow.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
      (Primrec.succ.comp Primrec.fst))

theorem primrec_ternary_bound :
    Primrec fun t : ℕ × ℕ × ℕ => prime_bound_by_degree_and_size t.1 t.2.1 t.2.2 := by
  have hd : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hL : Primrec fun t : ℕ × ℕ × ℕ => prime_degree_cutoff t.2.1 t.2.2 :=
    primrec_polynomial_prime_bound.comp hd (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp hL
      (Primrec.nat_mul.comp (Primrec.const 3) (primrec_pow.comp (Primrec.const 256) hd)))
    (primrec_log_two.comp (primrec_pow.comp (Primrec.nat_mul.comp
      (primrec_pow.comp Primrec.fst (Primrec.const 2)) (primrec_pow.comp hL (Primrec.const 9))) hd))

theorem primrec_binary_bound : Primrec₂ prime_stage_bound := by
  have hk : Primrec fun t : ℕ × ℕ => 6 * (t.2 + 1) :=
    Primrec.nat_mul.comp (Primrec.const 6) (Primrec.succ.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 13)
      (Primrec.nat_mul.comp (Primrec.const 6) (primrec_log_two.comp Primrec.fst)))
    (primrec_pow.comp (Primrec.nat_mul.comp (Primrec.const 8)
      (primrec_pow.comp hk (Primrec.succ.comp (primrec_pow.comp (Primrec.const 2) hk)))) hk)

theorem computable_degree_parameter_bound {K : ℕ → ℕ} (hK : Computable K) :
    Computable₂ fun e M : ℕ => prime_bound_by_degree_and_size (K (2 * e + 3)) (e + 2) M := by
  have he : Primrec fun t : ℕ × ℕ => 2 * t.1 + 3 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 3)
  have hd : Primrec fun t : ℕ × ℕ => t.1 + 2 :=
    Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  have ht : Computable fun t : ℕ × ℕ => (K (2 * t.1 + 3), t.1 + 2, t.2) :=
    (hK.comp he.to_comp).pair (hd.to_comp.pair Computable.snd)
  exact (primrec_ternary_bound.to_comp.comp ht).of_eq fun _ => rfl

theorem computable_fixed_parameter_bound (K : ℕ) : Computable (prime_stage_bound K) :=
  (primrec_binary_bound.comp (Primrec.const K) Primrec.id).to_comp

end Corollaries_1.PrimeExponentialSum
