import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace integer_polynomial_pair_condition

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

abbrev derivation_constant_field_3 (ψ : Gal(L/K) →* ℂˣ) : IntermediateField K L :=
  IntermediateField.fixedField ψ.ker

def descended_galois_character (ψ : Gal(L/K) →* ℂˣ) : Gal(↥(derivation_constant_field_3 ψ)/K) →* ℂˣ :=
  (QuotientGroup.lift ψ.ker ψ le_rfl).comp
    (IsGalois.normalAutEquivQuotient ψ.ker).symm.toMonoidHom

theorem descended_character_restrict (ψ : Gal(L/K) →* ℂˣ) (σ : Gal(L/K)) :
    descended_galois_character ψ (AlgEquiv.restrictNormalHom (derivation_constant_field_3 ψ) σ) = ψ σ := by
  have h : (IsGalois.normalAutEquivQuotient ψ.ker).symm
      (AlgEquiv.restrictNormalHom (derivation_constant_field_3 ψ) σ) = (QuotientGroup.mk σ : Gal(L/K) ⧸ ψ.ker) := by
    rw [MulEquiv.symm_apply_eq, IsGalois.normalAutEquivQuotient_apply]
  simp only [descended_galois_character, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h]
  rfl

theorem galois_character_map_injective (ψ : Gal(L/K) →* ℂˣ) : Function.Injective (descended_galois_character ψ) := by
  have hl : Function.Injective (QuotientGroup.lift ψ.ker ψ le_rfl) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [QuotientGroup.eq_one_iff]
      simpa using hx
  exact hl.comp (MulEquiv.injective _)

end

end integer_polynomial_pair_condition

end two_operator_vanishing_principle

end Deduction_1
