module
public import P.PolynomialArithmeticConstraint_M38771
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private theorem exists_complex_automorphism_aeval {F : Type*} [Field F] [Algebra F ℂ] {ι : Type*}
    {v : ι → ℂ} (wed_100 : IsTranscendenceBasis F v)
    (τ : MvPolynomial ι F ≃+* MvPolynomial ι F) :
    ∃ φ : ℂ ≃+* ℂ, ∀ p, φ (aeval v p) = aeval v (τ p) := by
  let S := Algebra.adjoin F (Set.range v)
  have : IsAlgClosure S ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v wed_100
  let e : S ≃+* S :=
    wed_100.1.aevalEquiv.symm.toRingEquiv.trans (τ.trans wed_100.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun p => ?_⟩
  rw [← wed_100.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap,
    ← wed_100.1.algebraMap_aevalEquiv]
  simp [e]

private theorem exists_automorphism_moving_algebraic {K : Type*} [Field K] [CharZero K]
    [Algebra K ℂ] {x : ℂ} (hx : IsAlgebraic K x)
    (hxK : x ∉ Set.range (algebraMap K ℂ)) :
    ∃ φ : ℂ ≃+* ℂ, (∀ a, φ (algebraMap K ℂ a) = algebraMap K ℂ a) ∧ φ x ≠ x := by
  let A := algebraicClosure K ℂ
  let y : A := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  have hsep : IsSeparable K y := Algebra.IsSeparable.isSeparable K y
  have commuting_matrix_polynomial_relation : ((minpoly K y).map (algebraMap K A)).Splits := Normal.splits inferInstance y
  have hlo_123 : y ∉ (⊥ : Subalgebra K A) := by
    rintro ⟨a, ha⟩
    exact hxK ⟨a, congrArg Subtype.val ha⟩
  obtain ⟨z, eva_108, hz⟩ := (notMem_iff_exists_ne_and_isConjRoot hsep commuting_matrix_polynomial_relation).mp hlo_123
  obtain ⟨σ, hσ⟩ := hz.symm.exists_algEquiv
  obtain ⟨ι, v, wed_100⟩ := exists_isTranscendenceBasis' A ℂ
  obtain ⟨φ, hφ⟩ := exists_complex_automorphism_aeval wed_100 (MvPolynomial.mapEquiv ι σ.toRingEquiv)
  have hA : ∀ a : A, φ a = σ a := fun a => by simpa using hφ (C a)
  refine ⟨φ, fun a => ?_, ?_⟩
  · have := hA (algebraMap K A a)
    simpa using this
  · have := hA y
    rw [hσ] at this
    exact fun h => eva_108 (Subtype.ext (h.symm.trans this))

private theorem exists_automorphism_moving_transcendental {K : Type*} [Field K] [Algebra K ℂ]
    {x : ℂ} (hx : Transcendental K x) :
    ∃ φ : ℂ ≃+* ℂ, (∀ a, φ (algebraMap K ℂ a) = algebraMap K ℂ a) ∧ φ x ≠ x := by
  have hind : AlgebraicIndepOn K id {x} := algebraicIndependent_unique_type_iff.mpr hx
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hind
  let j₀ : t := ⟨x, hst rfl⟩
  let f : t → MvPolynomial t K := fun j => if j = j₀ then X j + 1 else X j
  let g : t → MvPolynomial t K := fun j => if j = j₀ then X j - 1 else X j
  let τ : MvPolynomial t K ≃ₐ[K] MvPolynomial t K := AlgEquiv.ofAlgHom (aeval f) (aeval g)
    (by ext j : 1; by_cases h : j = j₀ <;> simp [f, g, h])
    (by ext j : 1; by_cases h : j = j₀ <;> simp [f, g, h])
  obtain ⟨φ, hφ⟩ := exists_complex_automorphism_aeval ht τ.toRingEquiv
  refine ⟨φ, fun a => ?_, ?_⟩
  · have h := hφ (algebraMap K (MvPolynomial t K) a)
    have hc : τ.toRingEquiv (algebraMap K (MvPolynomial t K) a) =
        algebraMap K (MvPolynomial t K) a := τ.commutes a
    rw [hc] at h
    simpa using h
  · have h := hφ (X j₀)
    simp [τ, f, j₀] at h
    rw [h]
    simp

theorem number_field_fixed_point_criterion : polynomial_arithmetic_constraint := by
  intro L _ _ i x hx
  let : Algebra L ℂ := i.toAlgebra
  by_contra hxL
  obtain ⟨φ, hφ, eva_108⟩ :
      ∃ φ : ℂ ≃+* ℂ, (∀ a, φ (algebraMap L ℂ a) = algebraMap L ℂ a) ∧ φ x ≠ x := by
    by_cases halg : IsAlgebraic L x
    · exact exists_automorphism_moving_algebraic halg hxL
    · exact exists_automorphism_moving_transcendental halg
  exact eva_108 (hx φ hφ)

end w_arith.AbelianHeights_1
