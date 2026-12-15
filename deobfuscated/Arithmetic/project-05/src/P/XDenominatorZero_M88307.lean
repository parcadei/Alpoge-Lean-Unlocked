module
public import P.XDenominator_M12001

namespace Corollaries_1

open AbcStatement_1

private theorem x_denominator_zero {A B : ℤ} : x_denominator (0 : weierstrass_model A B) = 0 := rfl

private theorem prime_dvd_denominator_mul (h_loc_24474 : prime_dvd_x_denominator_neg_add) {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0)
    {P : weierstrass_model A B} {p r : ℕ} (hp : p.Prime) (hr : p ∣ x_denominator (r • P)) (j : ℕ) :
    p ∣ x_denominator ((j * r) • P) := by
  induction j with
  | zero => simp [x_denominator_zero]
  | succ j ih =>
    rw [Nat.succ_mul, add_smul]
    exact (h_loc_24474 A B hD p hp _ _ ih hr).2

private theorem prime_dvd_denominator_sub (h_loc_24474 : prime_dvd_x_denominator_neg_add) {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0)
    {P : weierstrass_model A B} {p a b : ℕ} (hp : p.Prime) (hab : b ≤ a) (ha : p ∣ x_denominator (a • P))
    (hb : p ∣ x_denominator (b • P)) : p ∣ x_denominator ((a - b) • P) := by
  have hneg := (h_loc_24474 A B hD p hp _ _ hb hb).1
  have h := (h_loc_24474 A B hD p hp _ _ ha hneg).2
  have he : a • P + -(b • P) = (a - b) • P := by
    conv_lhs => rw [← Nat.sub_add_cancel hab, add_smul]
    exact add_neg_cancel_right _ _
  rwa [he] at h

private theorem prime_dvd_denominator_iff_rank_dvd (h_loc_24474 : prime_dvd_x_denominator_neg_add) {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0)
    {P : weierstrass_model A B} {p r : ℕ} (hp : p.Prime) (hr0 : 0 < r) (hr : p ∣ x_denominator (r • P))
    (stable_subspace_of_commuting_span : ∀ k, 0 < k → k < r → ¬ p ∣ x_denominator (k • P)) :
    ∀ k, 0 < k → p ∣ x_denominator (k • P) → r ∣ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hpk
    rcases lt_trichotomy k r with hlt | heq | hgt
    · exact absurd hpk (stable_subspace_of_commuting_span k hk hlt)
    · exact heq ▸ dvd_refl r
    · have hsub := prime_dvd_denominator_sub h_loc_24474 hD hp hgt.le hpk hr
      have hr' := ih (k - r) (by omega) (by omega) hsub
      have := Nat.dvd_add hr' (dvd_refl r)
      rwa [Nat.sub_add_cancel hgt.le] at this

private theorem prime_sq_dvd_x_denominator (h_loc_16225 : exists_square_den_and_integral_scaled_y) {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (Q : weierstrass_model A B) (hpQ : p ∣ x_denominator Q) : p ^ 2 ∣ x_denominator Q := by
  cases Q with
  | zero => exact dvd_zero _
  | some x y h =>
    have heq : y ^ 2 = x ^ 3 + A * x + B := by
      have h1 := h.1
      rw [WeierstrassCurve.Affine.equation_iff] at h1
      simpa [curve_of_invariants] using h1
    obtain ⟨b, hb, -⟩ := h_loc_16225 A B x y heq
    change p ∣ x.den at hpQ
    change p ^ 2 ∣ x.den
    rw [hb] at hpQ ⊢
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpQ) 2

private theorem prod_prime_sq_dvd (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (X : ℕ)
    (h : ∀ p ∈ s, p ^ 2 ∣ X) : ∏ p ∈ s, p ^ 2 ∣ X := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have commuting_matrix_polynomial_relation : ∀ p ∈ s, p.Prime := fun p hp' => hs p (Finset.mem_insert_of_mem hp')
    have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ s, p ^ 2) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow 2 2 ?_
      rw [Nat.coprime_primes (hs a (Finset.mem_insert_self a s)) (commuting_matrix_polynomial_relation q hq)]
      rintro rfl
      exact ha hq
    exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s))
      (ih commuting_matrix_polynomial_relation fun p hp' => h p (Finset.mem_insert_of_mem hp'))

public theorem weierstrass_prime_polynomial_condition_1 : polynomial_prime_bound_condition := by
  intro h_loc_24474 h_loc_16225 A B hD P _ n hn valuation_transfer_of_weights
  have height_bound_prod : naturalRadical_1 (x_denominator (n • P)) ^ 2 =
      ∏ p ∈ (x_denominator (n • P)).primeFactors, p ^ 2 := by
    unfold naturalRadical_1
    exact (Finset.prod_pow _ _ _).symm
  rw [height_bound_prod]
  refine prod_prime_sq_dvd _ (fun p hp => (Nat.mem_primeFactors.mp hp).1) _ ?_
  intro p hp
  obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
  have hex : ∃ m, 0 < m ∧ p ∣ x_denominator (m • P) := by
    obtain ⟨m, hm0, -, hm⟩ := valuation_transfer_of_weights p hpp hpn
    exact ⟨m, hm0, hm⟩
  classical
  let r := Nat.find hex
  have hr : 0 < r ∧ p ∣ x_denominator (r • P) := Nat.find_spec hex
  have stable_subspace_of_commuting_span : ∀ k, 0 < k → k < r → ¬ p ∣ x_denominator (k • P) :=
    fun k hk h_le_3296 hpk => Nat.find_min hex h_le_3296 ⟨hk, hpk⟩
  have height_ratio_le := prime_dvd_denominator_iff_rank_dvd h_loc_24474 hD hpp hr.1 hr.2 stable_subspace_of_commuting_span
  have hrn : r ∣ n := height_ratio_le n (by omega) hpn
  have h_lt_771 : r < n := by
    obtain ⟨m, hm0, hmn, hm⟩ := valuation_transfer_of_weights p hpp hpn
    exact lt_of_le_of_lt (Nat.le_of_dvd hm0 (height_ratio_le m hm0 hm)) hmn
  obtain ⟨t, ht⟩ := hrn
  have height_pair_one : 2 ≤ t := by
    rcases Nat.lt_or_ge t 2 with h | h
    · interval_cases t <;> simp_all
    · exact h
  set l := t.minFac with hl
  have mul_map_div_of_fixed : l.Prime := Nat.minFac_prime (by omega)
  have hlt : l ∣ t := Nat.minFac_dvd t
  have hln : l ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨mul_map_div_of_fixed, ht ▸ dvd_mul_of_dvd_right hlt r, by omega⟩
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hln)
  apply prime_sq_dvd_x_denominator h_loc_16225 hpp
  obtain ⟨u, hu⟩ := hlt
  have hnl : n / l = u * r := by
    rw [ht, hu, mul_comm l u, ← mul_assoc, Nat.mul_div_cancel _ mul_map_div_of_fixed.pos, mul_comm]
  rw [hnl]
  exact prime_dvd_denominator_mul h_loc_24474 hD hpp hr.2 u

end Corollaries_1
