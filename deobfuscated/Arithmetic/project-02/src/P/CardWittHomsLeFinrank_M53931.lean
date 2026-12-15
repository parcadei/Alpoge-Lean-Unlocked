import P.DistLeOfRareResidueError_M67198

noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem card_witt_homs_le_finrank (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* witt_vector_ring P)) : s.card ≤ finrank ℚ 𝔽 := by
  have e : (𝓞 𝔽 →+* witt_vector_ring P) ≃ (𝓞 𝔽 →ₐ[ℤ] witt_vector_ring P) := RingHom.equivIntAlgHom _ _
  have : Finite (𝓞 𝔽 →+* witt_vector_ring P) := Finite.of_equiv _ e.symm
  calc s.card ≤ Nat.card (𝓞 𝔽 →+* witt_vector_ring P) :=
        (Nat.card_eq_finsetCard s).symm.trans_le (Finite.card_subtype_le _)
    _ = Nat.card (𝓞 𝔽 →ₐ[ℤ] witt_vector_ring P) := Nat.card_congr e
    _ ≤ finrank ℤ (𝓞 𝔽) := card_algHom_le_finrank ℤ (𝓞 𝔽) (witt_vector_ring P)
    _ = finrank ℚ 𝔽 := RingOfIntegers.rank 𝔽

end w_arith.AllDegreesForm_1
