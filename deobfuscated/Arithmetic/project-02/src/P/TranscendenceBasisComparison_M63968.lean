import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialBaseChange

open MvPolynomial

section Extend

variable {R Ω ι : Type*} [Field R] [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]

theorem transcendence_basis_comparison_2 {v : ι → Ω} (wed_100 : IsTranscendenceBasis R v)
    (φ : MvPolynomial ι R ≃+* MvPolynomial ι R) :
    ∃ σ : Ω ≃+* Ω, ∀ p, σ (aeval v p) = aeval v (φ p) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v wed_100
  let e : Algebra.adjoin R (Set.range v) ≃+* Algebra.adjoin R (Set.range v) :=
    wed_100.1.aevalEquiv.symm.toRingEquiv.trans (φ.trans wed_100.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e, fun p => ?_⟩
  rw [← wed_100.1.algebraMap_aevalEquiv, ← wed_100.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp [e]

end Extend

theorem mem_range_of_galois_fixed {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω] [CharZero E]
    [IsAlgClosed Ω] (x : Ω) (hx : ∀ σ : Ω ≃ₐ[E] Ω, σ x = x) :
    x ∈ Set.range (algebraMap E Ω) := by
  classical
  let A := algebraicClosure E Ω
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed E
  by_cases halg : IsAlgebraic E x
  · obtain ⟨B, hB⟩ := exists_isTranscendenceBasis A Ω
    have hxA : x ∈ A := mem_algebraicClosure_iff.mpr halg
    have key : (⟨x, hxA⟩ : A) ∈ Set.range (algebraMap E A) := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro τ
      obtain ⟨σ, hσ⟩ :=
        transcendence_basis_comparison_2 hB (MvPolynomial.mapEquiv _ τ.toRingEquiv)
      have h_loc_12459 : ∀ a : A, σ (a : Ω) = ((τ a : A) : Ω) := by
        intro a
        simpa using hσ (C a)
      let h_loc_5533 : Ω ≃ₐ[E] Ω := AlgEquiv.ofRingEquiv (f := σ) (fun c => by
        simpa using h_loc_12459 (algebraMap E A c))
      apply Subtype.ext
      rw [← h_loc_12459]
      exact hx h_loc_5533
    obtain ⟨c, hc⟩ := key
    exact ⟨c, by simpa using congrArg Subtype.val hc⟩
  · exfalso
    have hxA : Transcendental A x := fun h => halg (h.restrictScalars E)
    have hind : AlgebraicIndepOn A id ({x} : Set Ω) :=
      algebraicIndependent_unique_type_iff.mpr hxA
    obtain ⟨T, h_loc_6446, hT⟩ := exists_isTranscendenceBasis_superset hind
    let i0 : T := ⟨x, h_loc_6446 rfl⟩
    let f : T → MvPolynomial T A := fun i => if i = i0 then X i + 1 else X i
    let g : T → MvPolynomial T A := fun i => if i = i0 then X i - 1 else X i
    let φ : MvPolynomial T A ≃ₐ[A] MvPolynomial T A :=
      AlgEquiv.ofAlgHom (aeval f) (aeval g)
        (by ext i : 1; by_cases h : i = i0 <;> simp [f, g, h])
        (by ext i : 1; by_cases h : i = i0 <;> simp [f, g, h])
    obtain ⟨σ, hσ⟩ := transcendence_basis_comparison_2 hT φ.toRingEquiv
    have h_loc_12459 : ∀ a : A, σ (a : Ω) = a := by
      intro a
      have h := hσ (algebraMap A (MvPolynomial T A) a)
      rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes] at h
      simpa using h
    let h_loc_5533 : Ω ≃ₐ[E] Ω := AlgEquiv.ofRingEquiv (f := σ) (fun c => by
      simpa using h_loc_12459 (algebraMap E A c))
    have h1 : σ x = x + 1 := by
      simpa [φ, f, i0] using hσ (X i0)
    have h2 := hx h_loc_5533
    change σ x = x at h2
    rw [h1] at h2
    simp at h2

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialBaseChange
