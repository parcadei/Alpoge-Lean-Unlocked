module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.KerMaximalAndLiesOver_M07723
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

noncomputable section

open scoped NumberField

namespace ExtendedRiemannHypothesis_1.IntegralIdealChoice

open com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_padic_valuation_of_window (P : Nat.Primes) (hP : Num_100 L P) : ∃ p : PadicComplexValuation L, p.1.P = P := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hmax : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp P.2).irreducible
  obtain ⟨𝔓, h_arg_1, h_arg_12757⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) (Ideal.span {((P : ℕ) : ℤ)})
  have hmem : ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    have h1 : ((P : ℕ) : ℤ) ∈ 𝔓.under ℤ := by
      rw [← Ideal.over_def 𝔓 (Ideal.span {((P : ℕ) : ℤ)})]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.under, Ideal.mem_comap] at h1
    simpa using h1
  obtain ⟨ι, -⟩ := exists_residue_hom_ker_eq_prime (L := L) (P : ℕ) 𝔓 hmem
  exact ⟨⟨⟨P, ι⟩, hP⟩, rfl⟩

end ExtendedRiemannHypothesis_1.IntegralIdealChoice
