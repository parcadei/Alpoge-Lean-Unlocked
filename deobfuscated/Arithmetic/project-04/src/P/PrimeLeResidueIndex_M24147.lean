module
public import P.Count_M54810

@[expose] public section

namespace ModularMatrixArithmetic

theorem prime_le_residue_index (p : ℕ) (c₀ : ZMod p) (l : ℕ) : p ≤ polynomial_list_entry p c₀ l :=
  Nat.le_add_right _ _

theorem residue_index_lt_twice_prime {p : ℕ} [NeZero p] (c₀ : ZMod p) (l : ℕ) : polynomial_list_entry p c₀ l < 2 * p := by
  have := ZMod.val_lt (c₀ * (l : ZMod p)⁻¹)
  unfold polynomial_list_entry
  omega

theorem cast_residue_quotient_mul {p : ℕ} [Fact p.Prime] (c₀ : ZMod p) {l : ℕ} (hl : (l : ZMod p) ≠ 0) :
    ((polynomial_list_entry p c₀ l * l : ℕ) : ZMod p) = c₀ := by
  have hcop : l.Coprime p := by
    refine (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_))
    rwa [← ZMod.natCast_eq_zero_iff]
  unfold polynomial_list_entry
  push_cast
  rw [ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (l : ZMod p),
    ZMod.coe_mul_inv_eq_one l hcop, mul_one]

theorem coprime_indexed_polynomial_mul_prime {p : ℕ} (hp : p.Prime) {c₀ : ZMod p} (hc₀ : c₀ ≠ 0) {l : ℕ}
    (hl : l.Prime) (mat_106 : p < l) : p.Coprime (polynomial_list_entry p c₀ l * l) := by
  have := Fact.mk hp
  have hlo_200 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact mat_106.ne ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  rw [hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff, cast_residue_quotient_mul c₀ hlo_200]
  exact hc₀

theorem indexed_polynomial_mul_inj_on_primes {p : ℕ} [NeZero p] (c₀ : ZMod p) :
    Set.InjOn (fun l => polynomial_list_entry p c₀ l * l) {l | l.Prime ∧ 2 * p ≤ l} := by
  intro l hl l' hl' h
  simp only at h
  have hdvd : l ∣ polynomial_list_entry p c₀ l' * l' := h ▸ dvd_mul_left l _
  rcases hl.1.dvd_mul.1 hdvd with hc | hc
  · have hpos : 0 < polynomial_list_entry p c₀ l' :=
      lt_of_lt_of_le (NeZero.pos p) (prime_le_residue_index p c₀ l')
    have := Nat.le_of_dvd hpos hc
    have := residue_index_lt_twice_prime c₀ l'
    have := hl.2
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hl.1 hl'.1).1 hc

end ModularMatrixArithmetic
