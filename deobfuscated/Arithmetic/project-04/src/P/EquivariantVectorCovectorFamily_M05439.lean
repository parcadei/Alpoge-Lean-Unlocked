import P.Hyperbolic_M65227
import P.ExistsGeometricBoundOfGenerators_M55803

noncomputable section

namespace w_arith.ValuedPolynomialExtensions

open MvPolynomial V.SchemeSetting_1 V.EffectiveForm_1 HeightTransfer_1

def EquivariantVectorCovectorFamily : Prop := ∃ (g : ℕ) (Y : EquivariantResidueModel 1), Y.n = 1 ∧ Data_1 (M := 1) g ![X 0 * X 1 * (X 1 - X 0)] (fun _ => 3) ![] ∧
  Y.Pol_100 g ∧ aeval Y.x (X 0 * X 1 * (X 1 - X 0) : MvPolynomial (Fin 2) ℤ) ≠ 0 ∧
  residue_model_polynomial_condition_1 Y ![X 0 * X 1 * (X 1 - X 0)] 3 ∧ ∀ (F : Type) [Field F] (t : F), Specialises_1 Y.x ![1, t]

def integral_descent_condition_4 : Prop := SearchHeights_1.adapted_derivation_basis → EquivariantVectorCovectorFamily

end w_arith.ValuedPolynomialExtensions
