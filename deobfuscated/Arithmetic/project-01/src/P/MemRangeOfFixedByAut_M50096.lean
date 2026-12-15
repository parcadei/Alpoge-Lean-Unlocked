import P.TranscendenceBasisComparison_M83975

namespace ComplexArithmetic.K

open MvPolynomial
variable {A ι κ : Type} [CommRing A]

theorem exists_action_comp_embedding {L : Type} [Field L] [Countable L] (f g : L →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = g x := by
  exact exists_complex_automorphism_of_embeddings f g

theorem mem_range_of_fixed_by_aut_1 {Ω : Type} [Field Ω] [IsAlgClosed Ω] (q : ℕ) [ExpChar Ω q] (K : Subfield Ω)
    {x : Ω} (h : ∀ σ : Ω ≃+* Ω, (∀ a ∈ K, σ a = a) → σ x = x) : ∃ n, x ^ q ^ n ∈ K := by
  have := Subfield.expChar K q
  obtain ⟨n, a, ha⟩ := exists_frobenius_power_in_range (k := K) q (a := x) fun σ hσ => h σ fun a ha => hσ ⟨a, ha⟩
  exact ⟨n, ha ▸ a.2⟩

end ComplexArithmetic.K
