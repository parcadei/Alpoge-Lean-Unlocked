module
public import P.ExistsInvariantLeftIdentity_M93393

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness

def prime_of_mem_prime_factors {n : ℕ} (p : n.primeFactors) : Nat.Primes :=
  ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩

def prime_divisors (v : ℤ) : Finset Nat.Primes :=
  v.natAbs.primeFactors.attach.map
    ⟨prime_of_mem_prime_factors, fun _ _ h => Subtype.ext (congrArg Subtype.val h :)⟩

theorem mem_prime_support_iff_dvd {v : ℤ} (wed_100 : v ≠ 0) (q : Nat.Primes) :
    q ∈ prime_divisors v ↔ ((q : ℕ) : ℤ) ∣ v := by
  rw [prime_divisors, Finset.mem_map, Int.natCast_dvd]
  constructor
  · rintro ⟨p, -, rfl⟩
    exact Nat.dvd_of_mem_primeFactors p.2
  · intro h
    exact ⟨⟨q, Nat.mem_primeFactors.2 ⟨q.2, h, Int.natAbs_ne_zero.2 wed_100⟩⟩,
      Finset.mem_attach _ _, rfl⟩

theorem sum_primes_eq_sum_prime_factors (v : ℤ) (g : ℕ → ℝ) :
    ∑ q ∈ prime_divisors v, g q = ∑ n ∈ v.natAbs.primeFactors, g n := by
  rw [prime_divisors, Finset.sum_map]
  exact Finset.sum_attach _ _

theorem sum_padic_val_mul_log {v : ℤ} (wed_100 : v ≠ 0) :
    ∑ q ∈ prime_divisors v, (padicValInt q v : ℝ) * Real.log (q : ℕ) = derivation_finset_prod v := by
  have h1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs wed_100
  have h2 : ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h3 : derivation_finset_prod v = ∑ n ∈ v.natAbs.primeFactors, (v.natAbs.factorization n : ℝ) * Real.log n := by
    rw [derivation_finset_prod, max_eq_right h1, ← h2, Real.log_nat_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization]
  rw [h3, sum_primes_eq_sum_prime_factors v fun n => (padicValInt n v : ℝ) * Real.log n]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hn), padicValInt]

def prime_class_product {φ : Type} [DecidableEq φ] (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
    (triple_iterate_le_of_ack_bound : Nat.Primes → ℕ) (f : φ) : ℕ :=
  ∏ q ∈ Ps.filter (fun q => cls q = f), (q : ℕ) ^ triple_iterate_le_of_ack_bound q

variable {φ : Type} [DecidableEq φ]

theorem class_prime_product_pos (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ) (triple_iterate_le_of_ack_bound : Nat.Primes → ℕ)
    (f : φ) : 0 < prime_class_product Ps cls triple_iterate_le_of_ack_bound f :=
  Finset.prod_pos fun q _ => pow_pos q.2.pos _

theorem log_class_product_eq_sum (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ) (triple_iterate_le_of_ack_bound : Nat.Primes → ℕ)
    (f : φ) : Real.log (prime_class_product Ps cls triple_iterate_le_of_ack_bound f) =
      ∑ q ∈ Ps.filter (fun q => cls q = f), (triple_iterate_le_of_ack_bound q : ℝ) * Real.log (q : ℕ) := by
  rw [prime_class_product, Nat.cast_prod,
    Real.log_prod fun q _ => by exact_mod_cast (pow_pos q.2.pos (triple_iterate_le_of_ack_bound q)).ne']
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Nat.cast_pow, Real.log_pow]

theorem log_class_product_le {v : ℤ} (wed_100 : v ≠ 0) (cls : Nat.Primes → φ) {triple_iterate_le_of_ack_bound : Nat.Primes → ℕ}
    (hk : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → triple_iterate_le_of_ack_bound q ≤ 2 * padicValInt q v) (f : φ) :
    Real.log (prime_class_product (prime_divisors v) cls triple_iterate_le_of_ack_bound f) ≤ 2 * derivation_finset_prod v := by
  have exh_100 : ∀ q : Nat.Primes, 0 ≤ Real.log (q : ℕ) := fun q =>
    Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  rw [log_class_product_eq_sum, ← sum_padic_val_mul_log wed_100, Finset.mul_sum]
  calc ∑ q ∈ (prime_divisors v).filter (fun q => cls q = f), (triple_iterate_le_of_ack_bound q : ℝ) * Real.log (q : ℕ)
      ≤ ∑ q ∈ (prime_divisors v).filter (fun q => cls q = f),
          2 * ((padicValInt q v : ℝ) * Real.log (q : ℕ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h := hk q ((mem_prime_support_iff_dvd wed_100 q).1 (Finset.mem_filter.1 hq).1)
        have h' : (triple_iterate_le_of_ack_bound q : ℝ) ≤ 2 * padicValInt q v := by exact_mod_cast h
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h' (exh_100 q)
    _ ≤ ∑ q ∈ prime_divisors v, 2 * ((padicValInt q v : ℝ) * Real.log (q : ℕ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
          mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) (exh_100 q))

theorem valuation_class_product (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
    (triple_iterate_le_of_ack_bound : Nat.Primes → ℕ) {q : Nat.Primes} (hq : q ∈ Ps) :
    padicValNat q (prime_class_product Ps cls triple_iterate_le_of_ack_bound (cls q)) = triple_iterate_le_of_ack_bound q := by
  rw [← Nat.factorization_def _ q.2, prime_class_product,
    Nat.factorization_prod fun q' _ => (pow_pos q'.2.pos (triple_iterate_le_of_ack_bound q')).ne', Finsupp.finsetSum_apply,
    Finset.sum_eq_single q]
  · simp [Nat.factorization_pow, q.2.factorization]
  · intro q' _ eva_108
    have h : (q' : ℕ) ≠ q := fun h => eva_108 (Subtype.ext h)
    simp [Nat.factorization_pow, q'.2.factorization, h]
  · exact fun h => (h (Finset.mem_filter.2 ⟨hq, rfl⟩)).elim

theorem prime_support_and_log_sum {v : ℤ} (wed_100 : v ≠ 0) (cls : Nat.Primes → φ) {triple_iterate_le_of_ack_bound : Nat.Primes → ℕ}
    (hk : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → triple_iterate_le_of_ack_bound q ≤ 2 * padicValInt q v) :
    (∀ q, q ∈ prime_divisors v ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    ∑ q ∈ prime_divisors v, (padicValInt q v : ℝ) * Real.log (q : ℕ) = derivation_finset_prod v ∧
    (∀ f, 0 < prime_class_product (prime_divisors v) cls triple_iterate_le_of_ack_bound f ∧
      Real.log (prime_class_product (prime_divisors v) cls triple_iterate_le_of_ack_bound f) ≤ 2 * derivation_finset_prod v) ∧
    ∀ q ∈ prime_divisors v,
      padicValNat q (prime_class_product (prime_divisors v) cls triple_iterate_le_of_ack_bound (cls q)) = triple_iterate_le_of_ack_bound q :=
  ⟨mem_prime_support_iff_dvd wed_100, sum_padic_val_mul_log wed_100,
    fun f => ⟨class_prime_product_pos _ cls triple_iterate_le_of_ack_bound f, log_class_product_le wed_100 cls hk f⟩,
    fun _ hq => valuation_class_product _ cls triple_iterate_le_of_ack_bound hq⟩

theorem root_relation_subgroup : number_field_integrality_condition_38 := fun _ _ _ cls _ wed_100 hk =>
  ⟨_, _, prime_support_and_log_sum wed_100 cls hk⟩

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness
