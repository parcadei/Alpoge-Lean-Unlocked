import P.SharpConductorHypotheses_M17918
import P.AffineLieMorphism_M32107
import P.ExistsNonzeroMinorAndLargerVanish_M68150
set_option autoImplicit false

namespace ProjectiveVarieties_1.C
open ProjectiveVarieties_1.B

theorem valuation_subfield_of_sharp_conductor : SharpConductorHypotheses → intermediate_field_family_card_bound := by
  intro _ K Ω R _ _ _ _ _ _ _ _ _ T 𝓕 c 𝓛 hL hc h u
  obtain ⟨_, hc⟩ := polynomial_derivative_bound.fin hc
  have ex := fun W m => adjoint_mem_and_neg_eigenvalue.ex (h W m).2.1 (h W m).2.2
  exact polynomial_derivative_bound.lie_102 (V := fun σ α => ∀ a, α (algebraMap Ω R a) = algebraMap Ω R (σ a)) (fun σ τ α β p q a => (congrArg β (p a)).trans (q _))
    (fun W m => (ex W m).1.elim fun κ p => p.elim fun B b => ⟨κ, B, b, fun σ α l => adjoint_mem_and_neg_eigenvalue.co B b l⟩) (fun W m => (ex W m).2) (fun W W' σ α β l l' => adjoint_mem_and_neg_eigenvalue.transfer_definable_iff_from_distinguished_model (W := W) (W' := W') l l')
    (I := fun σ => ∃ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) ∧ SmoothHypersurfaces_1.preserves_valuation_subring O σ)
    (fun W m W' m' σ α β ⟨O, a, b⟩ l l' => u W m W' m' O σ α β a b (fun c => ⟨l.1 c, l'.1 c⟩) l.2 l'.2) hc fun L d v => hL L d fun y n O a σ b => v y n σ ⟨O, a, b⟩
end ProjectiveVarieties_1.C
