module

public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3 WeierstrassCurve

private theorem weierstrass_invariant_mod_eq {n A B A' B' : ℤ} (hA : A ≡ A' [ZMOD n])
    (hB : B ≡ B' [ZMOD n]) : weierstrass_invariant A B ≡ weierstrass_invariant A' B' [ZMOD n] :=
  ((hA.pow 3).mul_left 4).add ((hB.pow 2).mul_left 27)

private theorem padic_val_eq_of_mod_eq {p : ℕ} [Fact p.Prime] {a b : ℤ} {M : ℕ} (ha : a ≠ 0)
    (h : a ≡ b [ZMOD (p : ℤ) ^ M]) (hM : padicValInt p a < M) :
    b ≠ 0 ∧ padicValInt p b = padicValInt p a := by
  set k := padicValInt p a
  have hdiff : (p : ℤ) ^ (k + 1) ∣ b - a := (pow_dvd_pow _ hM).trans h.dvd
  have ha' : ¬ (p : ℤ) ^ (k + 1) ∣ a := fun hka => by
    rcases (padicValInt_dvd_iff _ _).1 hka with h0 | hle
    exacts [ha h0, by omega]
  have hb : (p : ℤ) ^ k ∣ b := by
    rw [show b = a + (b - a) by ring]
    exact (padicValInt_dvd a).add ((pow_dvd_pow _ k.le_succ).trans hdiff)
  have hb' : ¬ (p : ℤ) ^ (k + 1) ∣ b := fun residue_matrix_finset_property => ha' <| by
    rw [show a = b - (b - a) by ring]
    exact residue_matrix_finset_property.sub hdiff
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
    rintro rfl
    exact hb' (dvd_zero _)
  rw [padicValInt_dvd_iff] at hb hb'
  exact ⟨analytic_polynomial_condition_of_special_linear, by omega⟩

private theorem valuation_int_cast {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (a : ℤ_[p]).valuation = padicValInt p a := by
  have h := Padic.valuation_intCast (p := p) a
  rw [← PadicInt.coe_intCast, PadicInt.valuation_coe] at h
  exact_mod_cast h

private theorem le_valuation_of_pow_dvd_1 {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0) {n : ℕ}
    (h : (p : ℤ_[p]) ^ n ∣ x) : n ≤ x.valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)

private theorem valuation_sixteen_mul_le_add_four {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) {D : ℤ}
    (hD : D ≠ 0) : padicValInt p (16 * D) ≤ padicValInt p D + 4 := by
  rw [padicValInt.mul (by norm_num) hD]
  have h : ¬ (p : ℤ) ^ 5 ∣ 16 := by
    rcases hp with rfl | rfl <;> norm_num
  rw [padicValInt_dvd_iff] at h
  omega

private theorem small_prime_power_divisibility_cases {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    {c : ℤ_[p]} (h : 48 * (p : ℤ_[p]) ^ 4 ∣ c) :
    (p : ℤ_[p]) ^ 7 ∣ c ∨ (p ≠ 2 ∧ (p : ℤ_[p]) ^ 3 ∣ c) := by
  rcases hp with rfl | rfl
  · exact Or.inl ((Dvd.intro 6 (by push_cast; ring)).trans h)
  · exact Or.inr ⟨by norm_num, (Dvd.intro 144 (by push_cast; ring)).trans h⟩

private theorem modular_pair_local_congr (h_le_3861 : curve_prime_reduction_condition_1) (h_loc_6248 : curve_prime_divisibility_condition_1)
    (hSB : weierstrass_prime_property_1) {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) {A B A' B' : ℤ}
    (hD : weierstrass_invariant A B ≠ 0) (hD' : weierstrass_invariant A' B' ≠ 0)
    (hk : modular_pair_count p A' B' = modular_pair_count p A B)
    (hA : A ≡ A' [ZMOD (p : ℤ) ^ (6 * (modular_pair_count p A B + 2))])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ (6 * (modular_pair_count p A B + 2))]) :
    oggValues_1 ((curve_of_invariants A B).baseChange ℚ_[p]) ⊆
      oggValues_1 ((curve_of_invariants A' B').baseChange ℚ_[p]) := by
  rintro f ⟨W, κ, hW, hκ, hf⟩
  obtain ⟨hΔ, hc₄, h_arg_14504⟩ := h_le_3861 p A B W hD hW
  have h_lt_382 : padicValInt p (16 * weierstrass_invariant A B) ≤ modular_pair_count p A B + 4 :=
    valuation_sixteen_mul_le_add_four hp hD
  obtain ⟨T, h_le_1057, h_loc_13634, h_mem_1604⟩ : ∃ T, 7 ≤ T ∧ (∀ n, κ = .h_arg_5960 n → n + 5 ≤ T) ∧
      (T = 7 ∨ T ≤ modular_pair_count p A B + 3) := by
    cases κ with
    | h_arg_5960 n =>
      by_cases hn : n ≤ 2
      · exact ⟨7, le_rfl, fun m hm => (by cases hm; omega), Or.inl rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨hdvd, h7, h3⟩ := hSB p W (m + 1) (by omega) hκ.1
      have hle : m + 1 + 6 ≤ W.Δ.valuation := le_valuation_of_pow_dvd_1 hΔ hdvd
      have wed_100 : W.Δ.valuation ≤ padicValInt p (16 * weierstrass_invariant A B) := by
        by_contra hlt
        rcases small_prime_power_divisibility_cases hp (hc₄ (by omega)) with h | ⟨h2, h⟩
        exacts [h7 h, h3 h2 h]
      exact ⟨m + 1 + 5, by omega, fun j hj => (by cases hj; omega), Or.inr (by omega)⟩
    | _ => exact ⟨7, le_rfl, fun _ h => (by cases h), Or.inl rfl⟩
  obtain ⟨W', hW', h₁, h₂, h₃, h₄, h₆, h_arg_9875⟩ :=
    h_arg_14504 A' B' _ T hA hB (by omega) (by omega)
  have hd : (weierstrass_invariant A B : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.2 hD
  have hd' : (weierstrass_invariant A' B' : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.2 hD'
  have h_loc_21985 : W'.Δ ≠ 0 := fun h0 => mul_ne_zero hΔ hd' (by rw [← h_arg_9875, h0, zero_mul])
  have com_102 : W'.Δ.valuation = W.Δ.valuation := by
    have h := congrArg PadicInt.valuation h_arg_9875
    rw [PadicInt.valuation_mul h_loc_21985 hd, PadicInt.valuation_mul hΔ hd', valuation_int_cast,
      valuation_int_cast] at h
    have hk' : padicValInt p (weierstrass_invariant A' B') = padicValInt p (weierstrass_invariant A B) := hk
    omega
  exact ⟨W', κ, hW', h_loc_6248 p W W' κ T h_le_1057 h_loc_13634 h₁ h₂ h₃ h₄ h₆ h_loc_21985 com_102 hΔ hκ, com_102 ▸ hf⟩

theorem small_prime_ideal_estimate : local_discriminant_condition_1 := by
  intro h_le_3861 h_loc_6248 hSB p hp A B A' B' hD hA hB
  have hprime : p.Prime := by
    rcases hp with rfl | rfl <;> norm_num
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hD', hk⟩ := padic_val_eq_of_mod_eq hD (weierstrass_invariant_mod_eq hA hB)
    (show modular_pair_count p A B < _ by omega)
  simp only [local_discriminant_exponent, hprime, ↓reduceDIte, conductorExponent_1]
  congr 1
  refine (modular_pair_local_congr h_le_3861 h_loc_6248 hSB hp hD hD' hk hA hB).antisymm
    (modular_pair_local_congr h_le_3861 h_loc_6248 hSB hp hD' hD hk.symm ?_ ?_)
  · rw [show modular_pair_count p A' B' = modular_pair_count p A B from hk]
    exact hA.symm
  · rw [show modular_pair_count p A' B' = modular_pair_count p A B from hk]
    exact hB.symm

end Corollaries_1.ConductorCount_1
