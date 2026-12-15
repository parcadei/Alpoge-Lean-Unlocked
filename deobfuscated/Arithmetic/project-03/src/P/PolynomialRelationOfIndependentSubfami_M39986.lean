module
public import P.WittExponentialCoefficients_M61187
public import P.ExistsUniformTraceBound_M44118

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {c : ℕ → ℕ} {S : Type} [CommRing S]

theorem weighted_sum_dvd_triples_le (h0 : c 0 = 1) {N : ℕ} (hN : N ≠ 0) : ∑ i ∈ Finset.range N, (c i : S) * 0 ^ i = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp [h0]
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero hN)) h

theorem prime_pow_ne_zero_1 (n : ℕ) : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem witt_coordinate_eval_zero_1 (h0 : c 0 = 1) (n : ℕ) (ν : S) : witt_coordinate_eval_1 c n (0 : WittVector p S) ν = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  rw [WittVector.zero_coeff, zero_mul]
  exact weighted_sum_dvd_triples_le h0 (prime_pow_ne_zero_1 n)

theorem witt_coordinate_eval_zero (h0 : c 0 = 1) (n : ℕ) (ξ : WittVector p S) : witt_coordinate_eval_1 c n ξ 0 = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (prime_pow_ne_zero_1 k), mul_zero]
  exact weighted_sum_dvd_triples_le h0 (prime_pow_ne_zero_1 n)

theorem witt_eval_stable_of_nilpotent (h0 : c 0 = 1) {n n' : ℕ} (hn : n ≤ n') (ξ : WittVector p S) {ν : S} (hν : ν ^ p ^ n = 0) :
    witt_coordinate_eval_1 c n' ξ ν = witt_coordinate_eval_1 c n ξ ν := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hz : ∀ i, p ^ n ≤ i → ν ^ i = 0 := fun i hi => pow_eq_zero_of_le hi hν
  unfold witt_coordinate_eval_1
  symm
  refine Finset.prod_subset_one_on_sdiff (Finset.range_mono hn) (fun k hk => ?_) (fun k _ => ?_)
  · have hk' : n ≤ k := by simpa using (Finset.mem_sdiff.1 hk).2
    rw [hz _ (Nat.pow_le_pow_right hp hk'), mul_zero]
    exact weighted_sum_dvd_triples_le h0 (prime_pow_ne_zero_1 n')
  · refine Finset.sum_subset (Finset.range_mono (Nat.pow_le_pow_right hp hn)) fun i _ hi => ?_
    have hi' : p ^ n ≤ i := by simpa using hi
    rw [mul_pow, ← pow_mul, hz _ (hi'.trans (Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero (prime_pow_ne_zero_1 k))))]
    simp

theorem witt_eval_mul_neg (hc : WittExponentialCoefficients p c) (hp : (p : S) = 0) {n : ℕ} {ν : S} (hν : ν ^ p ^ n = 0) (ξ : WittVector p S) :
    witt_coordinate_eval_1 c n ξ ν * witt_coordinate_eval_1 c n (-ξ) ν = 1 := by
  rw [← hc.add S hp n ν hν, add_neg_cancel, witt_coordinate_eval_zero_1 hc.zero]

theorem coordinate_eval_eq_sum (h0 : c 0 = 1) {n j : ℕ} (hj : j < n) {ξ : WittVector p S} (hξ : ∀ k ≠ j, ξ.coeff k = 0)
    (ν : S) : witt_coordinate_eval_1 c n ξ ν = ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff j * ν ^ p ^ j) ^ i := by
  unfold witt_coordinate_eval_1
  rw [Finset.prod_eq_single j]
  · intro k _ hk
    rw [hξ k hk, zero_mul]
    exact weighted_sum_dvd_triples_le h0 (prime_pow_ne_zero_1 n)
  · intro h
    exact absurd (Finset.mem_range.2 hj) h

variable {K : Type} [CommRing K] [Algebra K S]

theorem polynomial_relation_of_independent_subfamily (h0 : c 0 = 1) (n : ℕ) (ξ : WittVector p K) (ν : S) :
    ∃ g : Polynomial K, g.coeff 0 = 1 ∧
      witt_coordinate_eval_1 c n (WittVector.map (algebraMap K S) ξ) ν = Polynomial.aeval ν g := by
  refine ⟨witt_coordinate_eval_1 c n (WittVector.map Polynomial.C ξ) Polynomial.X, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    have := map_witt_coordinate_eval_1 c n (Polynomial.evalRingHom (0 : K)) (WittVector.map Polynomial.C ξ) Polynomial.X
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X] at this
    rw [this, witt_coordinate_eval_zero h0]
  · have := map_witt_coordinate_eval_1 c n (Polynomial.aeval ν : Polynomial K →ₐ[K] S).toRingHom
      (WittVector.map Polynomial.C ξ) Polynomial.X
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X] at this
    rw [this]
    congr 1
    ext k
    simp [WittVector.map_coeff]

theorem aeval_mem_of_integral_coeffs {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (g : Polynomial K) :
    Polynomial.aeval ν g ∈ N := by
  rw [Polynomial.aeval_eq_sum_range]
  exact N.sum_mem fun s _ => N.smul_mem _ (h s)

theorem aeval_sub_one_mem {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ (s + 1) ∈ N) {g : Polynomial K}
    (hg : g.coeff 0 = 1) : Polynomial.aeval ν g - 1 ∈ N := by
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', hg, pow_zero, one_smul, add_sub_cancel_right]
  exact N.sum_mem fun s _ => N.smul_mem _ (h s)

theorem witt_coordinate_eval_integer_mem (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (n : ℕ) (z : ℤ) :
    witt_coordinate_eval_1 c n (z : WittVector p S) ν ∈ N := by
  obtain ⟨g, -, hg⟩ := polynomial_relation_of_independent_subfamily h0 n (z : WittVector p K) ν
  rw [map_intCast] at hg
  exact hg ▸ aeval_mem_of_integral_coeffs h g

theorem witt_coordinate_eval_sub_one_mem (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ (s + 1) ∈ N) (n : ℕ) (z : ℤ) :
    witt_coordinate_eval_1 c n (z : WittVector p S) ν - 1 ∈ N := by
  obtain ⟨g, hg0, hg⟩ := polynomial_relation_of_independent_subfamily h0 n (z : WittVector p K) ν
  rw [map_intCast] at hg
  exact hg ▸ aeval_sub_one_mem h hg0

theorem witt_coordinate_eval_prime_pow (K : Type) [CommRing K] [CharP K p] [Algebra K S] (h0 : c 0 = 1) {n j : ℕ} (hj : j < n) (ν : S) :
    witt_coordinate_eval_1 c n ((((p : ℤ) ^ j : ℤ)) : WittVector p S) ν = ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ν ^ p ^ j) ^ i := by
  have hz : ((((p : ℤ) ^ j : ℤ)) : WittVector p S) = WittVector.map (algebraMap K S) ((p : WittVector p K) ^ j) := by
    simp
  rw [hz, coordinate_eval_eq_sum h0 hj]
  · simp only [WittVector.map_coeff, WittVector.coeff_p_pow, map_one, one_mul]
  · intro k hk
    rw [WittVector.map_coeff, WittVector.coeff_p_pow_eq_zero p K hk, map_zero]

theorem witt_frobenius_iterate_coefficient (hp : (p : S) = 0) (ξ : WittVector p S) (i k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  rcases subsingleton_or_nontrivial S with h | h
  · exact Subsingleton.elim _ _
  · have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
    exact WittVector.iterate_frobenius_coeff ξ i k

theorem iterate_frobenius_int_cast (z : ℤ) (i : ℕ) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[i] (z : WittVector p S) = z :=
  Function.iterate_fixed (map_intCast _ z) i

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents
