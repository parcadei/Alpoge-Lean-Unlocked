module
public import Q.ArithmeticAction_M31110

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : Mri_100 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

namespace MultivariateRelations_1

def filtered_prime_power_condition (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] (i : ℕ) (x : S) : WittVector p S :=
  (⇑(WittVector.verschiebung (p := p) (R := S)))^[i] (WittVector.teichmuller p x)

theorem filtered_prime_power_coeff (i : ℕ) (x : S) (j : ℕ) : (filtered_prime_power_condition p i x).coeff j = if j = i then x else 0 := by
  unfold filtered_prime_power_condition
  rcases lt_trichotomy j i with h | h | h
  · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, if_neg h.ne]
  · subst h
    have := WittVector.iterate_verschiebung_coeff (WittVector.teichmuller p x) j 0
    rw [zero_add] at this
    rw [this, if_pos rfl, WittVector.teichmuller_coeff_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, j = (k + 1) + i := ⟨j - i - 1, by omega⟩
    rw [WittVector.iterate_verschiebung_coeff, if_neg (by omega)]
    exact WittVector.teichmuller_coeff_pos (p := p) x (k + 1) (Nat.succ_pos k)

theorem witt_partial_sum_coeff (a : WittVector p S) (k j : ℕ) :
    (∑ i ∈ Finset.range k, filtered_prime_power_condition p i (a.coeff i)).coeff j = if j < k then a.coeff j else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have hd : ∀ n, (∑ i ∈ Finset.range k, filtered_prime_power_condition p i (a.coeff i)).coeff n = 0 ∨
        (filtered_prime_power_condition p k (a.coeff k)).coeff n = 0 := by
      intro n
      rw [ih, filtered_prime_power_coeff]
      by_cases hn : n < k
      · right; rw [if_neg (by omega)]
      · left; rw [if_neg hn]
    rw [Finset.sum_range_succ, WittVector.coeff_add_of_disjoint (h := hd), ih, filtered_prime_power_coeff]
    rcases lt_trichotomy j k with h | h | h
    · rw [if_pos h, if_neg (by omega), if_pos (by omega), add_zero]
    · subst h; rw [if_neg (by omega), if_pos rfl, if_pos (by omega), zero_add]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]

theorem truncate_eq_truncate_sum (a : WittVector p S) (m : ℕ) : WittVector.truncate (m + 1) a =
    WittVector.truncate (m + 1) (∑ i ∈ Finset.range (m + 1), filtered_prime_power_condition p i (a.coeff i)) := by
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, witt_partial_sum_coeff, if_pos i.isLt]

theorem frobenius_apply_char_prime [CharP S p] (l : ℕ) (u : S) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[l] (WittVector.teichmuller p u) =
      WittVector.teichmuller p (u ^ p ^ l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, WittVector.frobenius_eq_map_frobenius,
      WittVector.map_teichmuller, frobenius_def, ← pow_mul, pow_succ]

theorem filtered_prime_power_mul [CharP S p] (i l : ℕ) (u w : S) :
    filtered_prime_power_condition p i u * filtered_prime_power_condition p l w = filtered_prime_power_condition p (i + l) (u ^ p ^ l * w ^ p ^ i) := by
  unfold filtered_prime_power_condition
  rw [WittVector.iterate_verschiebung_mul, frobenius_apply_char_prime, frobenius_apply_char_prime, map_mul]

theorem witt_component_complexity_bound {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + i) * (p : ℤ) ^ i)) : wit_102 Φ γ m (filtered_prime_power_condition p i x) := by
  intro j _
  rw [filtered_prime_power_coeff]
  split_ifs with h
  · subst h; exact hx
  · exact zero_mem _

theorem complexity_of_truncate_eq (ha : wit_102 Φ γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : wit_102 Φ γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]; exact ha j hj

def Z (n : ℕ) (x : WittVector p S) : Prop := ∀ j < n, x.coeff j = 0

theorem Z.mul [CharP S p] {i l : ℕ} {x y : WittVector p S} (hx : Z i x) (hy : Z l y) :
    Z (i + l) (x * y) := by
  intro j hj
  have ex := WittVector.eq_iterate_verschiebung hx
  have specialize_coefficients := WittVector.eq_iterate_verschiebung hy
  rw [ex, specialize_coefficients, WittVector.iterate_verschiebung_mul]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

theorem witt_pow_sub_one_vanishing [CharP S p] (h : a.coeff 0 = 1) (k : ℕ) : Z (k + 1) (a ^ p ^ k - 1) := by
  have hc : ∀ r : ℕ, WittVector.constantCoeff (a ^ r) = 1 := fun r => by
    rw [map_pow, show WittVector.constantCoeff a = 1 from h, one_pow]
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    show WittVector.constantCoeff (a ^ p ^ 0 - 1) = 0
    rw [map_sub, hc, map_one, sub_self]
  | succ k ih =>
    have hg : Z 1 (∑ r ∈ Finset.range p, (a ^ p ^ k) ^ r) := by
      intro j hj
      obtain rfl : j = 0 := by omega
      show WittVector.constantCoeff _ = 0
      rw [map_sum]
      simp_rw [← pow_mul, hc]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, CharP.cast_eq_zero]
    have := Z.mul ih hg
    rw [mul_geom_sum, ← pow_mul, ← pow_succ] at this
    exact this

end MultivariateRelations_1

theorem witt_coefficient_condition.toR (hm : Monotone Φ.F) (ha : witt_coefficient_condition Φ γ m a) : wit_102 Φ γ m a := fun j hj =>
  hm (by
    rw [add_mul]
    have : (0 : ℤ) ≤ (j : ℤ) * (p : ℤ) ^ j := by positivity
    linarith) (ha j hj)
theorem wit_102.toI (hm : Monotone Φ.F) (ha : wit_102 Φ γ m a) : witt_coefficient_condition Φ (γ + m) m a := fun j hj =>
  hm (mul_le_mul_of_nonneg_right (by
    have : (j : ℤ) ≤ m := by exact_mod_cast hj
    linarith) (by positivity)) (ha j hj)
theorem wit_102.add (hm : Monotone Φ.F) (ha : wit_102 Φ γ m a) (hb : wit_102 Φ γ m b) : wit_102 Φ γ m (a + b) := by
  intro j hj
  have key : ∀ {c : WittVector p S}, wit_102 Φ γ m c → witt_coefficient_condition Φ (γ + j) j c := fun hc i hi =>
    hm (mul_le_mul_of_nonneg_right (by
      have : (i : ℤ) ≤ j := by exact_mod_cast hi
      linarith) (by positivity)) (hc i (hi.trans hj))
  exact (witt_coefficient_condition.add (key ha) (key hb)) j le_rfl
theorem wit_102.pol_100 (hm : Monotone Φ.F) {ι : Type*} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, wit_102 Φ γ m (c i)) : wit_102 Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => intro j _; rw [Finset.sum_empty, WittVector.zero_coeff]; exact zero_mem _
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact wit_102.add hm (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem wit_102.mul [CharP S p] (hm : Monotone Φ.F) (ha : wit_102 Φ γ m a) (hb : wit_102 Φ δ m b) :
    wit_102 Φ (γ + δ) m (a * b) := by
  refine MultivariateRelations_1.complexity_of_truncate_eq (a := (∑ i ∈ Finset.range (m + 1), MultivariateRelations_1.filtered_prime_power_condition p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), MultivariateRelations_1.filtered_prime_power_condition p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine wit_102.pol_100 hm fun i hi => wit_102.pol_100 hm fun l hl => ?_
    rw [MultivariateRelations_1.filtered_prime_power_mul]
    apply MultivariateRelations_1.witt_component_complexity_bound
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast; ring
  · rw [map_mul, map_mul, ← MultivariateRelations_1.truncate_eq_truncate_sum, ← MultivariateRelations_1.truncate_eq_truncate_sum]
theorem wit_102.pow [CharP S p] (hm : Monotone Φ.F) (ha : wit_102 Φ 0 m a) (r : ℕ) : wit_102 Φ 0 m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact witt_coefficient_condition.toR hm witt_coefficient_condition.tendsto_of_flat_valuation_transfer
  | succ r ih => rw [pow_succ]; simpa using wit_102.mul hm ih ha
theorem wit_102.arithmeticAction_1 [CharP S p] (hm : Monotone Φ.F) {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, wit_102 Φ γ m (z i)) (i : Fin n) :
    wit_102 Φ γ m (arithmeticAction_1 B z i) := by
  simp only [MultivariatePolynomial_2.arithmeticAction_1, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact wit_102.pol_100 hm fun j _ => by simpa using wit_102.mul hm ((witt_coefficient_condition.algebraic_relation_of_cofinite_specializations hk (B i j)).toR hm) (hz j)
theorem truncate_prime_power_eq_one [CharP S p] (h : a.coeff 0 = 1) :
    WittVector.truncate (m + 1) (a ^ p ^ m) = 1 := by
  have hz := MultivariateRelations_1.witt_pow_sub_one_vanishing h m
  have : WittVector.truncate (m + 1) (a ^ p ^ m - 1) = 0 :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, hz i i.isLt, TruncatedWittVector.coeff_zero]
  rwa [map_sub, map_one, sub_eq_zero] at this

end MultivariatePolynomial_2
