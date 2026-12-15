module
public import P.UniformTestBounds_M41613

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.MonotoneChainCompleteness

namespace exists_simple_residue_equation

variable {σ : Type}

def iterated_polynomial_size (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_le_degree_of_nonneg (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  classical
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

theorem binary_degree_add_single (d : σ →₀ ℕ) (i : σ) :
    ((d + Finsupp.single i 1).sum fun _ e => e) = (d.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem add_single_mem_support_of_pderiv_1 {P : MvPolynomial σ ℤ} {i : σ} {d : σ →₀ ℕ}
    (hd : d ∈ (pderiv i P).support) : d + Finsupp.single i 1 ∈ P.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  exact mem_support_iff.mpr (left_ne_zero_of_mul hd)

theorem total_degree_pderiv_add_one_le_2 {P : MvPolynomial σ ℤ} {i : σ} (eva_108 : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have hs : (pderiv i P).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp eva_108)
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup _ hs fun s : σ →₀ ℕ => s.sum fun _ e => e
  have h := le_totalDegree (add_single_mem_support_of_pderiv_1 hd)
  rw [binary_degree_add_single] at h
  have h2 : (pderiv i P).totalDegree = d.sum fun _ e => e := he
  omega

theorem polynomial_size_pderiv_le (P : MvPolynomial σ ℤ) (i : σ) :
    iterated_polynomial_size (pderiv i P) ≤ iterated_polynomial_size P * P.totalDegree := by
  classical
  calc iterated_polynomial_size (pderiv i P)
      ≤ ∑ d ∈ (pderiv i P).support, (P.coeff (d + Finsupp.single i 1)).natAbs * P.totalDegree := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [coeff_pderiv, Int.natAbs_mul]
        refine Nat.mul_le_mul le_rfl ?_
        have h1 := coeff_le_degree_of_nonneg (d + Finsupp.single i 1) i
        have h2 := le_totalDegree (add_single_mem_support_of_pderiv_1 hd)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
        rw [← Nat.cast_add_one, Int.natAbs_natCast]
        omega
    _ = (∑ m ∈ (pderiv i P).support.image (· + Finsupp.single i 1), (P.coeff m).natAbs) *
          P.totalDegree := by
        rw [Finset.sum_mul, Finset.sum_image fun a _ b _ h => add_right_cancel h]
    _ ≤ iterated_polynomial_size P * P.totalDegree := by
        refine Nat.mul_le_mul (Finset.sum_le_sum_of_subset fun m hm => ?_) le_rfl
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        exact add_single_mem_support_of_pderiv_1 hd

theorem pderiv_ne_zero_of_support {P : MvPolynomial σ ℤ} {i : σ} {m : σ →₀ ℕ} (hm : m ∈ P.support) (hi : m i ≠ 0) :
    pderiv i P ≠ 0 := by
  intro h
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  have hc : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by rw [h]; rfl
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  rcases mul_eq_zero.mp hc with h' | h'
  · exact (mem_support_iff.mp hm) h'
  · omega

theorem vars_pderiv_subset [DecidableEq σ] (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).vars ⊆ P.vars := by
  intro j hj
  obtain ⟨d, hd, h_loc_2026⟩ := (mem_vars_iff_mem_support j).mp hj
  refine (mem_vars_iff_mem_support j).mpr ⟨_, add_single_mem_support_of_pderiv_1 hd, ?_⟩
  rw [Finsupp.mem_support_iff] at h_loc_2026 ⊢
  simp only [Finsupp.add_apply]
  omega

theorem exists_nonzero_exponent_of_degree_ne_zero {P : MvPolynomial σ ℤ} (h : P.totalDegree ≠ 0) :
    ∃ m ∈ P.support, ∃ i, m i ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_and, ne_eq, not_not] at hc
  apply h
  show P.support.sup (fun s : σ →₀ ℕ => s.sum fun _ e => e) = 0
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
  have hm0 : m = 0 := Finsupp.ext fun j => by simpa using hc m hm j
  simp [hm0]

theorem factorial_le_two_pow_sq_1 (h : ℕ) : h.factorial ≤ 2 ^ (h * h) := by
  refine (Nat.factorial_le_pow h).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le h

variable {K : Type} [Field K]

theorem aeval_mem_of_integral_coeffs {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : rationals_and_tuple_mem_valuation_subring O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem valuation_mul_lt_one_of_lt_one_of_mem {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem integer_valuation_not_lt_one [CharZero K] {O : ValuationSubring K} (hO : ∀ q : ℚ, (q : K) ∈ O) {a : ℤ} (ha : a ≠ 0) :
    ¬ O.valuation (a : K) < 1 := by
  intro hlt
  have hinv : ((a : K))⁻¹ ∈ O := by simpa using hO (a⁻¹ : ℚ)
  have h := valuation_mul_lt_one_of_lt_one_of_mem hlt hinv
  rw [mul_inv_cancel₀ (Int.cast_ne_zero.mpr ha), map_one] at h
  exact lt_irrefl _ h

theorem polynomial_size_factorial_induction [CharZero K] {O : ValuationSubring K} {n : ℕ} {z : Fin n → K} (hz : rationals_and_tuple_mem_valuation_subring O z) (N : ℕ)
    (S : Finset (Fin n)) (d : ℕ) :
    ∀ q : MvPolynomial (Fin n) ℤ, q.totalDegree = d → q ≠ 0 → iterated_polynomial_size q * q.totalDegree.factorial ≤ N →
      q.vars ⊆ S → O.valuation (aeval z q) < 1 → ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n),
        iterated_polynomial_size p * p.totalDegree.factorial ≤ N ∧ p.totalDegree ≤ q.totalDegree ∧ i ∈ S ∧
          O.valuation (aeval z p) < 1 ∧ O.valuation (aeval z (pderiv i p)) = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
  intro q hd hq hN hS wed_100
  by_cases h0 : q.totalDegree = 0
  · exfalso
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have ha : q.coeff 0 ≠ 0 := fun h => hq (by rw [h0, h, C_0])
    rw [h0, aeval_C, eq_intCast] at wed_100
    exact integer_valuation_not_lt_one hz.1 ha wed_100
  obtain ⟨m, hm, i, hi⟩ := exists_nonzero_exponent_of_degree_ne_zero h0
  have hiS : i ∈ S := hS ((mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hi⟩)
  have eva_108 := pderiv_ne_zero_of_support hm hi
  by_cases hu : O.valuation (aeval z (pderiv i q)) = 1
  · exact ⟨q, i, hN, le_rfl, hiS, wed_100, hu⟩
  have hlt : O.valuation (aeval z (pderiv i q)) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (aeval_mem_of_integral_coeffs hz _)) hu
  have exists_weighted_homogeneous_monic_relation := total_degree_pderiv_add_one_le_2 eva_108
  obtain ⟨k, hk⟩ : ∃ k, q.totalDegree = k + 1 := ⟨q.totalDegree - 1, by omega⟩
  have hN' : iterated_polynomial_size (pderiv i q) * (pderiv i q).totalDegree.factorial ≤ N := by
    refine le_trans ?_ hN
    calc iterated_polynomial_size (pderiv i q) * (pderiv i q).totalDegree.factorial
        ≤ (iterated_polynomial_size q * q.totalDegree) * k.factorial :=
          Nat.mul_le_mul (polynomial_size_pderiv_le q i) (Nat.factorial_le (by omega))
      _ = iterated_polynomial_size q * q.totalDegree.factorial := by rw [hk, Nat.factorial_succ, Nat.mul_assoc]
  obtain ⟨p, j, hp1, hp2, hp3, h_le_3848, five_le_prime_1⟩ :=
    ih _ (by omega) (pderiv i q) rfl eva_108 hN' ((vars_pderiv_subset q i).trans hS) hlt
  exact ⟨p, j, hp1, hp2.trans exists_weighted_homogeneous_monic_relation.le, hp3, h_le_3848, five_le_prime_1⟩

end exists_simple_residue_equation

open exists_simple_residue_equation in
theorem exists_simple_residue_equation_1 : exists_simple_residue_equation := by
  intro K _ _ O n h z c hz hc hb wed_100
  obtain ⟨p, i, hp1, hp2, hp3, h_le_3848, five_le_prime_1⟩ :=
    polynomial_size_factorial_induction hz (2 ^ h * h.factorial) c.vars c.totalDegree c rfl hc
      (Nat.mul_le_mul hb.2 (Nat.factorial_le hb.1)) subset_rfl wed_100
  refine ⟨p, i, ⟨(hp2.trans hb.1).trans (Nat.le_add_left h (h * h)), ?_⟩, hp3, h_le_3848, five_le_prime_1⟩
  calc ∑ a ∈ p.support, (p.coeff a).natAbs = iterated_polynomial_size p := rfl
    _ ≤ iterated_polynomial_size p * p.totalDegree.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ ≤ 2 ^ h * h.factorial := hp1
    _ ≤ 2 ^ h * 2 ^ (h * h) := Nat.mul_le_mul le_rfl (factorial_le_two_pow_sq_1 h)
    _ = 2 ^ (h * h + h) := by rw [← pow_add, add_comm]

end w_arith.polynomial_submodule_integrality_condition
