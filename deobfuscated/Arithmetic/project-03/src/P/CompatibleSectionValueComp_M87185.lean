module
public import P.MonicOfMonicSpecializations_M24046
public import P.NumberFieldMatrixData_M53600

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

theorem compatible_section_value_comp {Ω : Type} (F : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)] (H : Ω → ℝ)
    (k : Ω → Type) [∀ o, Field (k o)] [∀ o, Algebra (F o) (k o)] :
    FiberwiseLinearLifting fun o => (algebraMap (F o) (k o)).comp (compatible_sections_subring.value_1 (F := F) (H := H) o) := by
  refine ⟨fun b hb => ?_, fun m n _ _ M b h => ?_, fun m n _ _ M c γ _ l hγ hl => ?_⟩
  · apply Subtype.ext
    funext o
    have := hb o
    rw [RingHom.comp_apply, map_eq_zero] at this
    exact this.trans (map_zero (compatible_sections_subring.value_1 (F := F) (H := H) o)).symm
  · exact compatible_sections_subring.fiberwise_linear_system_solvable M b k h
  · exact compatible_sections_subring.compatible_matrix_finite_family_bound M k c γ hγ l hl

end w_arith.scalar_extension_condition_1
