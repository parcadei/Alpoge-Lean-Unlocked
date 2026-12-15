import P.IntegralValuationPresentation_M93984
import P.AffineLieMorphism_M32107

set_option autoImplicit false

namespace ProjectiveVarieties_1.B
theorem valuation_extension_of_arithmetic_atlas : ArithmeticAtlasHypotheses → intermediate_field_family_finiteness := by
  intro _ K Ω R _ _ _ _ _ _ _ _ _ T 𝓕 cont_diff_at_smul_fderiv_apply f _ h u
  obtain ⟨M, _, hM⟩ := cont_diff_at_smul_fderiv_apply Ω T (Nat.card (R ≃ₐ[Ω] R)) f
  exact adjoint_mem_and_neg_eigenvalue.lie_102 (fun W m => adjoint_mem_and_neg_eigenvalue.ex (h W m).2.1 (h W m).2.2) (I := fun σ => ∃ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) ∧ SmoothHypersurfaces_1.preserves_valuation_subring O σ)
    (fun W m W' m' σ α β ⟨O, a, b⟩ l l' => u W m W' m' O σ α β a b (fun c => ⟨l.1 c, l'.1 c⟩) l.2 l'.2) M fun y d v => hM y d fun O a σ b => v σ ⟨O, a, b⟩
end ProjectiveVarieties_1.B
