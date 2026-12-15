import P.GaloisEquivariantOrbitData_M98976
import P.TenVariableDegreeInduction_M89297
import P.ExistsBihomogeneousCoordinates_M66894
import P.WittCoordinateLift_M82723

namespace ComplexArithmetic

open int_106
variable {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [Field Ω'] {e : Alg_100 →+* Ω}
variable [IsAlgClosed Ω]

theorem exists_ring_aut_aeval [Algebra Alg_100 Ω] {s : Set Ω} (hs : IsTranscendenceBasis Alg_100 ((↑) : s → Ω))
    (τ : MvPolynomial s Alg_100 ≃+* MvPolynomial s Alg_100) : ∃ ψ : RingAut Ω, ∀ q,
      ψ (MvPolynomial.aeval ((↑) : s → Ω) q) = MvPolynomial.aeval ((↑) : s → Ω) (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (τ.trans hs.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem formally_etale_derivation_extension (e : Alg_100 →+* Ω) (σ : RingAut Alg_100) :
    ∃ ψ : RingAut Ω, ∀ a, ψ (e a) = e (σ a) := by
  let := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis Alg_100 Ω
  obtain ⟨ψ, h⟩ := exists_ring_aut_aeval hs (MvPolynomial.mapEquiv s σ)
  exact ⟨ψ, fun a => by simpa using! h (MvPolynomial.C a)⟩

end ComplexArithmetic
