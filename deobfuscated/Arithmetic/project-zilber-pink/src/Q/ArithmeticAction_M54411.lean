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
  · rw [if_neg h.ne]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ h
  · rw [if_pos h, h]
    have e := WittVector.iterate_verschiebung_coeff (WittVector.teichmuller p x) i 0
    rwa [zero_add, WittVector.teichmuller_coeff_zero] at e
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [if_neg (by omega), show i + k + 1 = k + 1 + i by omega,
      WittVector.iterate_verschiebung_coeff, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]
theorem witt_partial_sum_coeff (a : WittVector p S) (k j : ℕ) :
    (∑ i ∈ Finset.range k, filtered_prime_power_condition p i (a.coeff i)).coeff j = if j < k then a.coeff j else 0 := by
  rw [WittVector.sum_coeff_eq_coeff_sum]
  · simp [filtered_prime_power_coeff, Finset.mem_range]
  · refine fun n => ⟨?_⟩
    rintro ⟨r, -, hr⟩ ⟨s, -, hs⟩
    rw [filtered_prime_power_coeff] at hr hs
    split_ifs at hr hs <;> simp_all
theorem truncate_eq_truncate_sum (a : WittVector p S) (m : ℕ) : WittVector.truncate (m + 1) a =
    WittVector.truncate (m + 1) (∑ i ∈ Finset.range (m + 1), filtered_prime_power_condition p i (a.coeff i)) :=
  truncate_eq_iff_coeff_eq.2 fun j hj => by rw [witt_partial_sum_coeff, if_pos (by omega)]
theorem frobenius_apply_char_prime [CharP S p] (l : ℕ) (u : S) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[l] (WittVector.teichmuller p u) =
      WittVector.teichmuller p (u ^ p ^ l) := by
  refine WittVector.ext fun k => ?_
  rcases k with _ | k <;> simp [WittVector.iterate_frobenius_coeff,
    WittVector.teichmuller_coeff_pos, (Fact.out : p.Prime).ne_zero, -map_pow]
theorem filtered_prime_power_mul [CharP S p] (i l : ℕ) (u w : S) :
    filtered_prime_power_condition p i u * filtered_prime_power_condition p l w = filtered_prime_power_condition p (i + l) (u ^ p ^ l * w ^ p ^ i) := by
  unfold filtered_prime_power_condition
  rw [WittVector.iterate_verschiebung_mul, frobenius_apply_char_prime, frobenius_apply_char_prime, ← map_mul]
theorem witt_component_complexity_bound {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + i) * (p : ℤ) ^ i)) : wit_102 Φ γ m (filtered_prime_power_condition p i x) := by
  intro j _
  rw [filtered_prime_power_coeff]
  split_ifs with h
  · rw [h]; exact hx
  · exact zero_mem _
theorem complexity_of_truncate_eq (ha : wit_102 Φ γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : wit_102 Φ γ m b := by
  intro j hj
  rw [← truncate_eq_iff_coeff_eq.1 h j hj]
  exact ha j hj
def Z (n : ℕ) (x : WittVector p S) : Prop := ∀ j < n, x.coeff j = 0

private theorem Z.weighted_homogeneous_pair_rule {n : ℕ} {x : WittVector p S} (hx : Z n x) (y : WittVector p S) :
    Z n (x * y) := by
  intro j hj
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.iterate_verschiebung_mul_left]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

theorem Z.mul [CharP S p] {i l : ℕ} {x y : WittVector p S} (hx : Z i x) (hy : Z l y) :
    Z (i + l) (x * y) := by
  intro j hj
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.eq_iterate_verschiebung hy,
    WittVector.iterate_verschiebung_mul]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj
theorem witt_pow_sub_one_vanishing [CharP S p] (h : a.coeff 0 = 1) (k : ℕ) : Z (k + 1) (a ^ p ^ k - 1) := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [← WittVector.constantCoeff_apply, map_sub, map_pow, map_one,
      WittVector.constantCoeff_apply, h, one_pow, sub_self]
  | succ k ih =>
    rw [pow_succ p k, pow_mul]
    generalize a ^ p ^ k = b at ih ⊢
    have hp : Z 1 (p : WittVector p S) := fun j hj => by
      obtain rfl : j = 0 := by omega
      exact WittVector.coeff_p_zero p S
    have e : b ^ p - 1 = (b - 1) * ∑ i ∈ Finset.range p, (b ^ i - 1) + (b - 1) * p := by
      rw [Finset.sum_sub_distrib, ← mul_geom_sum b p]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    rw [e]
    refine (OrderedFamilyIso.witt_coeff_add_of_lower_zero (j := k + 1 + 1) ?_ (ih.mul hp)).1
    exact fun j hj => ih.mul (Finset.sum_induction (fun i => b ^ i - 1) (Z (k + 1))
      (fun _ _ x y => (OrderedFamilyIso.witt_coeff_add_of_lower_zero x y).1) (fun _ _ => by simp)
      fun i _ => by simpa only [mul_geom_sum] using ih.weighted_homogeneous_pair_rule (∑ j ∈ Finset.range i, b ^ j))
      j (by omega)
end MultivariateRelations_1

theorem witt_coefficient_condition.toR (hm : Monotone Φ.F) (ha : witt_coefficient_condition Φ γ m a) : wit_102 Φ γ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (ha j hj)
theorem wit_102.toI (hm : Monotone Φ.F) (ha : wit_102 Φ γ m a) : witt_coefficient_condition Φ (γ + m) m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (ha j hj)

private theorem wit_102.mat_100 (hm : Monotone Φ.F) (ha : wit_102 Φ γ m a) {j : ℕ} (hj : j ≤ m) :
    witt_coefficient_condition Φ (γ + j) j a :=
  fun i hi => hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (ha i (hi.trans hj))

theorem wit_102.add (hm : Monotone Φ.F) (ha : wit_102 Φ γ m a) (hb : wit_102 Φ γ m b) : wit_102 Φ γ m (a + b) :=
  fun j hj => (witt_coefficient_condition.add (wit_102.mat_100 hm ha hj) (wit_102.mat_100 hm hb hj)) j le_rfl
theorem wit_102.pol_100 (hm : Monotone Φ.F) {ι : Type*} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, wit_102 Φ γ m (c i)) : wit_102 Φ γ m (∑ i ∈ t, c i) :=
  fun j hj => (witt_coefficient_condition.pol_100 fun i hi => wit_102.mat_100 hm (h i hi) hj) j le_rfl
theorem wit_102.mul [CharP S p] (hm : Monotone Φ.F) (ha : wit_102 Φ γ m a) (hb : wit_102 Φ δ m b) :
    wit_102 Φ (γ + δ) m (a * b) := by
  refine MultivariateRelations_1.complexity_of_truncate_eq (a := (∑ i ∈ Finset.range (m + 1), MultivariateRelations_1.filtered_prime_power_condition p i (a.coeff i)) *
    ∑ l ∈ Finset.range (m + 1), MultivariateRelations_1.filtered_prime_power_condition p l (b.coeff l)) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine wit_102.pol_100 hm fun i hi => wit_102.pol_100 hm fun l hl => ?_
    have hi' := Finset.mem_range.1 hi
    have hl' := Finset.mem_range.1 hl
    rw [MultivariateRelations_1.filtered_prime_power_mul]
    refine MultivariateRelations_1.witt_component_complexity_bound ?_
    have hx := Φ.pow (ha i (by omega)) (p ^ l)
    have hy := Φ.pow (hb l (by omega)) (p ^ i)
    convert Φ.mul hx hy using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← MultivariateRelations_1.truncate_eq_truncate_sum a m, ← MultivariateRelations_1.truncate_eq_truncate_sum b m]
theorem wit_102.pow [CharP S p] (hm : Monotone Φ.F) (ha : wit_102 Φ 0 m a) (r : ℕ) : wit_102 Φ 0 m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact witt_coefficient_condition.tendsto_of_flat_valuation_transfer.toR hm
  | succ r ih =>
    rw [pow_succ]
    have e := wit_102.mul hm ih ha
    rwa [add_zero] at e
theorem wit_102.arithmeticAction_1 [CharP S p] (hm : Monotone Φ.F) {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, wit_102 Φ γ m (z i)) (i : Fin n) :
    wit_102 Φ γ m (arithmeticAction_1 B z i) := by
  show wit_102 Φ γ m (∑ j, (B.map (algebraic_relation_of_cofinite_specializations p k S)) i j * z j)
  refine wit_102.pol_100 hm fun j _ => ?_
  have e := wit_102.mul hm ((witt_coefficient_condition.algebraic_relation_of_cofinite_specializations hk (B i j)).toR hm) (hz j)
  rwa [zero_add] at e
theorem truncate_prime_power_eq_one [CharP S p] (h : a.coeff 0 = 1) :
    WittVector.truncate (m + 1) (a ^ p ^ m) = 1 := by
  have hz := MultivariateRelations_1.witt_pow_sub_one_vanishing h m
  have e : WittVector.truncate (m + 1) (a ^ p ^ m - 1) = WittVector.truncate (m + 1) 0 :=
    truncate_eq_iff_coeff_eq.2 fun j hj => by rw [WittVector.zero_coeff]; exact hz j (by omega)
  rwa [map_sub, map_one, map_zero, sub_eq_zero] at e
end MultivariatePolynomial_2
