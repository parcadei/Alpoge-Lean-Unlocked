module

public import P.CyclotomicGaloisCharacter_M40157
public import P.GaloisPrimeWeightCondition_M48539

@[expose] public section

namespace com_125.InvariantPolynomialCorrespondence

open NumberField

namespace NumberFieldDirichlet

theorem cyclotomic_arith_frob (N : ℕ) [NeZero N] {p : ℕ} (h_loc_6042 : ¬ p ∣ N)
    (c : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) {P : Ideal (𝓞 (CyclotomicField N ℚ))}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField N ℚ)))
    (hc : IsArithFrobAt ℤ c P) :
    ((IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ) c : (ZMod N)ˣ) : ZMod N) =
      p := by
  obtain ⟨hPp, h_loc_10913⟩ := hP
  have hζ := (IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)).toInteger_isPrimitiveRoot
  have h_loc_14332 : P.under ℤ = Ideal.span {(p : ℤ)} := h_loc_10913.over.symm
  have hN : ((N : ℕ) : 𝓞 (CyclotomicField N ℚ)) ∉ P := by
    intro h
    have h' : ((N : ℕ) : ℤ) ∈ P.under ℤ := by
      show _ ∈ Ideal.comap _ P
      rw [Ideal.mem_comap]
      simpa using h
    rw [h_loc_14332, Ideal.mem_span_singleton] at h'
    exact h_loc_6042 (Int.natCast_dvd_natCast.mp h')
  have h1 := hc.apply_of_pow_eq_one hζ.pow_eq_one hN
  rw [h_loc_14332, Int.card_ideal_quot, MulSemiringAction.toAlgHom_apply,
    IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq N _ c hζ.pow_eq_one,
    (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at h1
  exact h1

end NumberFieldDirichlet

theorem sum_cyclotomic_character_prime_weight (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p.Prime) (h_loc_6042 : ¬ p ∣ N) (hd : ¬ (p : ℤ) ∣ discr (CyclotomicField N ℚ)) :
    ∑ c, cyclotomic_galois_character N χ c * (galois_prime_weight (CyclotomicField N ℚ) c p : ℂ) = χ p := by
  classical
  have key : ∀ c, cyclotomic_galois_character N χ c * (galois_prime_weight (CyclotomicField N ℚ) c p : ℂ) =
      χ p * (galois_prime_weight (CyclotomicField N ℚ) c p : ℂ) := by
    intro c
    by_cases h : galois_prime_weight (CyclotomicField N ℚ) c p = 0
    · simp [h]
    · have h0 : Nat.card {P : Ideal (𝓞 (CyclotomicField N ℚ)) //
          P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField N ℚ)) ∧
          IsArithFrobAt ℤ c P} ≠ 0 := by
        intro h0
        apply h
        simp only [galois_prime_weight, hp, hd, not_false_eq_true, and_self, ↓reduceIte, h0,
          Nat.cast_zero, zero_div]
      obtain ⟨⟨P, hP, hc⟩⟩ := (Nat.card_ne_zero.mp h0).1
      rw [cyclotomic_galois_character, NumberFieldDirichlet.cyclotomic_arith_frob N h_loc_6042 c hP hc]
  rw [Finset.sum_congr rfl fun c _ => key c, ← Finset.mul_sum, ← Complex.ofReal_sum,
    sum_galois_prime_weight (CyclotomicField N ℚ) hp hd, Complex.ofReal_one, mul_one]

end com_125.InvariantPolynomialCorrespondence
