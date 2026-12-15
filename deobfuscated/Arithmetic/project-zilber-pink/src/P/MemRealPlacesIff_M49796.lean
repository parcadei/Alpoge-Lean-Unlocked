import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.DescendedCharacterRestrict_M86658
import P.MemRealPlacesIffConjNeOne_M73119

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace integer_polynomial_pair_condition

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem mem_real_places_iff_1 (ψ : Gal(L/K) →* ℂˣ) (v : {v : InfinitePlace K // v.IsReal})
    (φ : L →+* ℂ) (τ : Gal(L/K)) (hφ : φ.comp (algebraMap K L) = v.1.embedding)
    (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ real_places_1 K (derivation_constant_field_3 ψ) ↔ ψ τ ≠ 1 := by
  set M := derivation_constant_field_3 ψ with hM
  set τ' : Gal(M/K) := AlgEquiv.restrictNormalHom M τ with hτ'
  set φ' : M →+* ℂ := φ.comp (algebraMap M L) with hφ'
  have h1 : φ'.comp (algebraMap K M) = v.1.embedding := by
    rw [hφ', RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq K M L, hφ]
  have h2 : ComplexEmbedding.IsConj φ' τ' := by
    unfold ComplexEmbedding.IsConj at hτ ⊢
    ext y
    have hy := congrArg (fun f : L →+* ℂ => f (algebraMap M L y)) hτ
    simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.coe_comp, Function.comp_apply] at hy ⊢
    rw [hφ']
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [hy, hτ']
    exact congrArg φ (AlgEquiv.restrictNormal_commutes τ M y).symm
  rw [mem_real_places_iff_conj_ne_one (K := K) (M := M) v φ' τ' h1 h2]
  rw [← descended_character_restrict ψ τ, ← hτ']
  exact not_congr ((galois_character_map_injective ψ).eq_iff' (map_one _)).symm

end

end integer_polynomial_pair_condition

end two_operator_vanishing_principle

end Deduction_1
