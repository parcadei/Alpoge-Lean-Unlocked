module

public import P.GaloisInfinitePlace_M35235

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisIntegers

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open scoped Pointwise

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_prime_weight_eq_one_of_pos {p : ℕ} (h : 0 < galois_prime_weight L 1 p) : galois_prime_weight L 1 p = 1 := by
  classical
  unfold galois_prime_weight at h ⊢
  split_ifs at h ⊢ with hp
  · have hN : 0 < Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} := by
      by_contra hN
      have h0 : Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) ∧
          IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} = 0 := by omega
      rw [h0] at h
      simp at h
    obtain ⟨⟨P₀, hP₀, hF₀⟩⟩ := (Nat.card_pos_iff.mp hN).1
    have szp_100 : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L), IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P := by
      intro P hP
      have : P₀.IsPrime := hP₀.1
      have : P₀.LiesOver (Ideal.span {(p : ℤ)}) := hP₀.2
      have : P.IsPrime := hP.1
      have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
      obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) P₀ P
        (L ≃ₐ[ℚ] L)
      have key := hF₀.conj σ
      rw [mul_one, mul_inv_cancel, hσ] at key
      exact key
    have heq : Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} =
        Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun P => ⟨fun hP => hP.1, fun hP => ⟨hP, szp_100 P hP⟩⟩)
    rw [heq] at hN ⊢
    exact div_self (by exact_mod_cast hN.ne')
  · exact absurd h (lt_irrefl 0)

end ExtendedRiemannHypothesis_1.GaloisIntegers
