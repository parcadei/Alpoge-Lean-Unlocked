import Mathlib
import P.LogProductRatioLeMatrixBound_M18978
import P.CoefficientBoundOfAlgebraicIndependenc_M37629

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G.WeierstrassCoordinates_2

noncomputable section

def evaluation_field_condition : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x : F,
    Real.log ‖(x : ℂ)‖ ≤ (Module.finrank ℚ F : ℝ) * residue_matrix_condition_6.affineHeight_1 x

def intermediate_field_integrality_20 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ r : ℂ, r ^ 2 ∈ F →
    ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ r ∈ F' ∧ FiniteDimensional ℚ F' ∧
      Module.finrank ℚ F' ≤ 2 * Module.finrank ℚ F

def intermediate_field_matrix_condition_11 : Prop :=
  ∀ (L : PeriodPair) (β : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ), EllipticFunctionArithmetic.J.satisfies_hypersurface_equations g → 0 < g.det →
    β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ →
    β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ →
      ∃ w : ℂ, ∀ z : ℂ, β * z ∈ L.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice

def evaluation_matrix_condition : Prop :=
  ∀ x : ℝ, 1 ≤ x → Real.log (6 * x) ≤ 8 * x ^ ((1 : ℝ) / 4)

end

end EllipticFunctionArithmetic.G.WeierstrassCoordinates_2
