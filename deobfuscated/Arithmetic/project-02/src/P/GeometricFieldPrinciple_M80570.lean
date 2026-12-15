import P.ModelLiftingPrinciples_M55303

noncomputable section
namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open CategoryTheory AlgebraicGeometry IntermediateField witt_homogeneous_certificate

open MvPolynomial in
theorem geometric_field_principle : uniform_bound_condition_7 := fun _ K _ _ _ k α h => by
  obtain ⟨s, hs, wed_100⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {α})
    ((algebraicIndependent_singleton_iff (⟨α, rfl⟩ : ({α} : Set K))).2 h)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ wed_100
  let τ (i : ℕ) : MvPolynomial s k ≃ₐ[k] MvPolynomial s k := .ofAlgHom (aeval fun j => .X j + i)
    (aeval fun j => .X j - i) (algHom_ext fun j => by simp) (algHom_ext fun j => by simp)
  let σ (i) := IsAlgClosure.equivOfEquiv K K ((wed_100.1.aevalEquiv.symm.trans (τ i)).trans wed_100.1.aevalEquiv).toRingEquiv
  have e (i p) : σ i (aeval (↑) p) = aeval (↑) (τ i p) := by
    rw [← wed_100.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap, ← wed_100.1.algebraMap_aevalEquiv]
    simp
  have e' (i) : σ i α = α + i := by simpa [τ] using e i (.X ⟨α, hs rfl⟩)
  exact ⟨σ, fun i l c => by simpa [e'] using c, fun i a ha =>
    show σ i (algebraMap k K ⟨a, ha⟩) = algebraMap k K ⟨a, ha⟩ by simpa [τ] using e i (C ⟨a, ha⟩)⟩

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
