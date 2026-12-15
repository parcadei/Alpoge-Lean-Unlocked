module
public import P.LaurentMultipleXTaylorRealization_M73945
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.RingTheory.Localization.Cardinality

@[expose] public section

namespace Corollaries_1

open Cardinal

private abbrev binary_polynomial_space (K : Type) [Field K] : Type :=
  FractionRing (MvPolynomial ℂ K)

private abbrev polynomial_function_space (K : Type) [Field K] : Type :=
  AlgebraicClosure (binary_polynomial_space K)

private theorem cardinal_eq_continuum_over_countable (K : Type) [Field K] [Countable K] :
    #(polynomial_function_space K) = #ℂ := by
  apply le_antisymm
  · calc #(polynomial_function_space K)
        ≤ max #(binary_polynomial_space K) ℵ₀ :=
          Algebra.IsAlgebraic.cardinalMk_le_max _ _
      _ = max #(MvPolynomial ℂ K) ℵ₀ := by rw [Cardinal.mk_fractionRing]
      _ ≤ max (#K ⊔ #ℂ ⊔ ℵ₀) ℵ₀ := max_le_max MvPolynomial.cardinalMk_le_max le_rfl
      _ = #ℂ := by
          have hK : #K ≤ 𝔠 := Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
          simp [hK, Cardinal.aleph0_le_continuum]
  · let f : ℂ → polynomial_function_space K := fun z ↦
      algebraMap (binary_polynomial_space K) (polynomial_function_space K)
        (algebraMap (MvPolynomial ℂ K) (binary_polynomial_space K) (MvPolynomial.X z))
    have hf : Function.Injective f :=
      (algebraMap (binary_polynomial_space K) (polynomial_function_space K)).injective.comp
        ((IsFractionRing.injective (MvPolynomial ℂ K) (binary_polynomial_space K)).comp
          MvPolynomial.X_injective)
    exact Cardinal.mk_le_of_injective hf

theorem polynomial_field_criterion_1 : elliptic_analytic_condition := by
  intro K _ _ _
  have hM : ℵ₀ < #(polynomial_function_space K) := by
    rw [cardinal_eq_continuum_over_countable, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hM
    (Cardinal.eq.1 (cardinal_eq_continuum_over_countable K))
  exact ⟨e.toRingHom.comp (algebraMap K (polynomial_function_space K))⟩

end Corollaries_1
