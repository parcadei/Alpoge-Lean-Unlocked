module
public import P.PrimeResidueCondition_M73343
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace w_arith.FiniteIndexFilters

namespace fib_prime_mod

open Polynomial

variable (p : ℕ) [Fact p.Prime]

noncomputable abbrev residue_polynomial : (ZMod p)[X] := X ^ 2 - X - 1

abbrev prime_root_extension_1 : Type := AdjoinRoot (residue_polynomial p)

lemma natdegree_modular_polynomial_eq_two : (residue_polynomial p).natDegree = 2 := by
  unfold residue_polynomial
  compute_degree!

lemma degree_quadratic_mod_prime : (residue_polynomial p).degree = 2 := by
  unfold residue_polynomial
  compute_degree!

lemma adjoin_root_sq_eq_add_one : (AdjoinRoot.root (residue_polynomial p)) ^ 2 = AdjoinRoot.root (residue_polynomial p) + 1 := by
  have h := AdjoinRoot.eval₂_root (residue_polynomial p)
  simp only [residue_polynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at h
  linear_combination h

lemma root_pow_eq_fib_combination (n : ℕ) : (AdjoinRoot.root (residue_polynomial p)) ^ (n + 1) =
    (Nat.fib (n + 1) : prime_root_extension_1 p) * AdjoinRoot.root (residue_polynomial p) + Nat.fib n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two, Nat.cast_add]
    linear_combination (Nat.fib (n + 1) : prime_root_extension_1 p) * adjoin_root_sq_eq_add_one p

lemma root_linear_combination_eq_zero_iff (a b : ZMod p)
    (h : AdjoinRoot.of (residue_polynomial p) a * AdjoinRoot.root (residue_polynomial p) +
      AdjoinRoot.of (residue_polynomial p) b = 0) : a = 0 ∧ b = 0 := by
  have uniform_intermediate_valuation_condition_1 : AdjoinRoot.mk (residue_polynomial p) (C a * X + C b) = 0 := by
    simpa [AdjoinRoot.mk_X, AdjoinRoot.mk_C] using h
  rw [AdjoinRoot.mk_eq_zero] at uniform_intermediate_valuation_condition_1
  have hq : C a * X + C b = 0 := by
    refine eq_zero_of_dvd_of_degree_lt uniform_intermediate_valuation_condition_1 ?_
    rw [degree_quadratic_mod_prime]
    exact lt_of_le_of_lt degree_linear_le (by decide)
  have h0 := congrArg (coeff · 0) hq
  have h1 := congrArg (coeff · 1) hq
  simp at h0 h1
  exact ⟨h1, h0⟩

instance : Nontrivial (prime_root_extension_1 p) :=
  AdjoinRoot.nontrivial _ (by rw [degree_quadratic_mod_prime]; decide)

instance : CharP (prime_root_extension_1 p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (prime_root_extension_1 p)).injective p

lemma twice_root_pow_prime (hp2 : p ≠ 2) :
    2 * (AdjoinRoot.root (residue_polynomial p)) ^ p =
      1 + 5 ^ (p / 2) * (2 * AdjoinRoot.root (residue_polynomial p) - 1) := by
  have hp : p.Prime := Fact.out
  have hpk : p = 2 * (p / 2) + 1 := by
    have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega
  have hs : (2 * AdjoinRoot.root (residue_polynomial p) - 1) ^ 2 = 5 := by
    linear_combination 4 * adjoin_root_sq_eq_add_one p
  have commuting_matrix_polynomial_relation : (2 * AdjoinRoot.root (residue_polynomial p) - 1) ^ p =
      5 ^ (p / 2) * (2 * AdjoinRoot.root (residue_polynomial p) - 1) := by
    rw [(congrArg _ hpk : _ ^ p = _ ^ (2 * (p / 2) + 1)), pow_succ, pow_mul, hs]
  have h2 : (2 : prime_root_extension_1 p) ^ p = 2 := by
    have h := congrArg (AdjoinRoot.of (residue_polynomial p)) (ZMod.pow_card (2 : ZMod p))
    rwa [map_pow, map_ofNat] at h
  have h_loc_15541 := add_pow_char (1 : prime_root_extension_1 p) (2 * AdjoinRoot.root (residue_polynomial p) - 1) p
  rw [one_pow, commuting_matrix_polynomial_relation, show (1 : prime_root_extension_1 p) + (2 * AdjoinRoot.root (residue_polynomial p) - 1) =
    2 * AdjoinRoot.root (residue_polynomial p) by ring, mul_pow, h2] at h_loc_15541
  exact h_loc_15541

end fib_prime_mod

open fib_prime_mod in
theorem fib_prime_congruence : fib_prime_mod := by
  intro p hp hp2
  have := Fact.mk hp
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have h_loc_3449 := root_pow_eq_fib_combination p q
  rw [← hq] at h_loc_3449
  have coefficient_linear_map_3 := root_linear_combination_eq_zero_iff p (2 * Nat.fib p - 2 * 5 ^ (p / 2))
    (2 * Nat.fib q - 1 + 5 ^ (p / 2)) (by
      simp only [map_sub, map_mul, map_add, map_natCast, map_pow, map_ofNat, map_one]
      linear_combination twice_root_pow_prime p hp2 - 2 * h_loc_3449)
  have h_loc_9568 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  have hA : (Nat.fib p : ZMod p) = 5 ^ (p / 2) :=
    mul_left_cancel₀ h_loc_9568 (by linear_combination coefficient_linear_map_3.1)
  refine ⟨hA, ?_⟩
  have hlo_133 : Nat.fib (p + 1) = Nat.fib q + Nat.fib p := by
    rw [hq, Nat.fib_add_two]
  rw [hlo_133, Nat.cast_add]
  linear_combination 2 * hA + coefficient_linear_map_3.2

end w_arith.FiniteIndexFilters
