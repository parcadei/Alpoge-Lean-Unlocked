module
public import P.PolynomialValueSize_M23403
public import P.RootCountIsMultiplicative_M05877

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

namespace prime_square_totient_product_formula

theorem coprime_mod_iff (x n : ℕ) : (x % n).Coprime n ↔ x.Coprime n := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]

theorem card_periodic_inter_eq_mul {a b : ℕ} (h : a.Coprime b) (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R]
    (hP : ∀ x, P x ↔ P (x % a)) (hR : ∀ x, R x ↔ R (x % b)) :
    {x ∈ Finset.range (a * b) | P x ∧ R x}.card =
      {x ∈ Finset.range a | P x}.card * {x ∈ Finset.range b | R x}.card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun x => (x % a, x % b))
    (fun p => (Nat.chineseRemainder h p.1 p.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    obtain ⟨h_lt_943, hPx, h_loc_15028⟩ := hx
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at h_lt_943)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h_lt_943)
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨⟨Nat.mod_lt _ ha, (hP x).mp hPx⟩, ⟨Nat.mod_lt _ hb, (hR x).mp h_loc_15028⟩⟩
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    obtain ⟨⟨h_lt_321, h1⟩, ⟨h_lt_933, h2⟩⟩ := hp
    have ha : a ≠ 0 := by rintro rfl; simp at h_lt_321
    have hb : b ≠ 0 := by rintro rfl; simp at h_lt_933
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨Nat.chineseRemainder_lt_mul h p.1 p.2 ha hb, (hP _).mpr ?_, (hR _).mpr ?_⟩
    · rw [hc.1, Nat.mod_eq_of_lt h_lt_321]
      exact h1
    · rw [hc.2, Nat.mod_eq_of_lt h_lt_933]
      exact h2
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    have hc := (Nat.chineseRemainder h (x % a) (x % b)).2
    have orbit_height : (Nat.chineseRemainder h (x % a) (x % b) : ℕ) ≡ x [MOD a * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp
        ⟨hc.1.trans (Nat.mod_modEq x a), hc.2.trans (Nat.mod_modEq x b)⟩
    have ha : a ≠ 0 := by rintro rfl; simp at hx
    have hb : b ≠ 0 := by rintro rfl; simp at hx
    exact orbit_height.eq_of_lt_of_lt (Nat.chineseRemainder_lt_mul h _ _ ha hb) hx.1
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    ext
    · exact Eq.trans hc.1 (Nat.mod_eq_of_lt hp.1.1)
    · exact Eq.trans hc.2 (Nat.mod_eq_of_lt hp.2.1)

theorem square_dvd_eval_mod_iff (f : ℤ[X]) {n m : ℕ} (hnm : n ^ 2 ∣ m) (x : ℕ) :
    (n : ℤ) ^ 2 ∣ f.eval (x : ℤ) ↔ (n : ℤ) ^ 2 ∣ f.eval ((x % m : ℕ) : ℤ) := by
  have key := root_count_multiplicative.dvd_eval_iff_dvd_eval_mod_2 f (n ^ 2)
  have hcast : ((n ^ 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 := by push_cast; rfl
  rw [← hcast, key x, key (x % m), Nat.mod_mod_of_dvd x hnm]

theorem primorial_succ_of_prime {z : ℕ} (hp : (z + 1).Prime) : primorial (z + 1) = primorial z * (z + 1) := by
  unfold primorial
  rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_left hp,
    Finset.prod_insert (by simp), mul_comm]

theorem primorial_succ_of_not_prime {z : ℕ} (hp : ¬ (z + 1).Prime) : primorial (z + 1) = primorial z := by
  unfold primorial
  rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_right hp]

theorem prime_polynomial_bound_succ_of_prime {z : ℕ} (hp : (z + 1).Prime) : primorial_sq (z + 1) = primorial_sq z * (z + 1) ^ 2 := by
  unfold primorial_sq
  rw [primorial_succ_of_prime hp, mul_pow]

theorem coprime_succ_prime_sq {z : ℕ} (hp : (z + 1).Prime) : (primorial_sq z).Coprime ((z + 1) ^ 2) := by
  unfold primorial_sq
  refine Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_).symm
  rw [hp.dvd_primorial_iff]
  omega

theorem card_sieve_succ_of_prime (f : ℤ[X]) {z : ℕ} (hp : (z + 1).Prime) :
    (bounded_adjoint_lattice_of_intertwining f (z + 1)).card = (bounded_adjoint_lattice_of_intertwining f z).card * integer_polynomial_level_bound f (z + 1) := by
  have hcop := coprime_succ_prime_sq hp
  set l := z + 1 with hl
  unfold bounded_adjoint_lattice_of_intertwining integer_polynomial_level_bound
  rw [prime_polynomial_bound_succ_of_prime hp, ← card_periodic_inter_eq_mul hcop
    (fun x => x.Coprime (primorial_sq z) ∧
      ∀ l' ∈ Finset.range (z + 1), l'.Prime → ¬ (l' : ℤ) ^ 2 ∣ f.eval ((x : ℕ) : ℤ))
    (fun x => x.Coprime l ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((x : ℕ) : ℤ))]
  · refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff two_pos, hl, Finset.range_add_one (n := z + 1),
      Finset.forall_mem_insert]
    constructor
    · rintro ⟨⟨hQx, h_le_2154⟩, hlast, h_mem_588⟩
      exact ⟨⟨hQx, h_mem_588⟩, h_le_2154, hlast hp⟩
    · rintro ⟨⟨hQx, h_mem_588⟩, h_le_2154, hlast⟩
      exact ⟨⟨hQx, h_le_2154⟩, fun _ => hlast, h_mem_588⟩
  · intro x
    refine and_congr (coprime_mod_iff x _).symm (forall₂_congr fun l' hl' => imp_congr_right fun h_arg_10802 => ?_)
    refine not_congr (square_dvd_eval_mod_iff f ?_ x)
    unfold primorial_sq
    refine pow_dvd_pow_of_dvd ((h_arg_10802.dvd_primorial_iff).mpr ?_) 2
    simpa [Nat.lt_succ_iff] using hl'
  · intro x
    refine and_congr ?_ (not_congr (square_dvd_eval_mod_iff f dvd_rfl x))
    rw [← Nat.coprime_pow_right_iff two_pos x l, ← Nat.coprime_pow_right_iff two_pos (x % l ^ 2) l,
      coprime_mod_iff]

theorem adjoint_lattice_succ_eq (f : ℤ[X]) {z : ℕ} (hp : ¬ (z + 1).Prime) :
    bounded_adjoint_lattice_of_intertwining f (z + 1) = bounded_adjoint_lattice_of_intertwining f z := by
  unfold bounded_adjoint_lattice_of_intertwining
  rw [primorial_sq, primorial_succ_of_not_prime hp, ← primorial_sq]
  refine Finset.filter_congr fun x _ => and_congr_right fun _ => ?_
  rw [Finset.range_add_one (n := z + 1), Finset.forall_mem_insert]
  exact ⟨fun h => h.2, fun h => ⟨fun h' => absurd h' hp, h⟩⟩

end prime_square_totient_product_formula

open prime_square_totient_product_formula in
theorem prime_value_condition_holds : prime_square_totient_product_formula := by
  intro f z
  induction z with
  | zero =>
    have hadm : bounded_adjoint_lattice_of_intertwining f 0 = {0} := by
      ext x
      simp [bounded_adjoint_lattice_of_intertwining, primorial_sq, primorial_zero, Nat.not_prime_zero]
    simp [polynomial_value_size, hadm, primorial_sq, primorial_zero, Finset.filter_singleton, Nat.not_prime_zero]
  | succ z ih =>
    by_cases hp : (z + 1).Prime
    · rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_left hp, Finset.prod_insert (by simp), ← ih]
      unfold polynomial_value_size
      rw [card_sieve_succ_of_prime f hp, prime_polynomial_bound_succ_of_prime hp, Nat.totient_mul (coprime_succ_prime_sq hp)]
      push_cast
      rw [mul_div_mul_comm, mul_comm]
    · rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_right hp, ← ih]
      unfold polynomial_value_size
      rw [adjoint_lattice_succ_eq f hp, primorial_sq, primorial_succ_of_not_prime hp, ← primorial_sq]

end w_arith.FinitePolynomialEstimates
