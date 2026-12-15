import P.DefinableCoordinateBounds_M63038
import P.FinrankAdjoinLeCardOfGaloisLabels_M13486
set_option autoImplicit false
namespace UniformPoints_1.PolynomialValuations_1.S
open MvPolynomial
theorem polynomial_condition_of_number_field (iso : UniformPoints_1.S.square_corner_polynomial_hypothesis) : UniformPoints_1.S.principal_relation_ideal_degree_bound := by
  intro k _ _ _ L _ _ N δ X ξ ⟨T, polynomial_bound_transform, residue_coordinate_1⟩ h top c l σ _ a b w adjoin_bound_of_polynomial_relation pulled_back_operator_condition ind n
  subst residue_coordinate_1
  have H := prime_specialization_of_uniformizer (c := c + 1) (B := (c + 1 + 1) ^ Fintype.card (Fin N)) (T := T) (ξ := ξ) (fun Ω _ _ _ T' d => iso Ω (Fin N) (c + 1) T' d)
    (fun A m => (polynomial_bound_transform A m).trans (Nat.le_succ_of_le l)) h top (Nat.le_add_left 1 c) (w := w) (fun i => by
      by_cases z : aeval ξ b = 0
      · exact ⟨0, 1, by simp, by simp, by simp, by simp [w, z]⟩
      · exact ⟨a i, b, (adjoin_bound_of_polynomial_relation i).trans c.le_succ, pulled_back_operator_condition.trans c.le_succ, z, rfl⟩) ind n
  rw [Fintype.card_fin] at H
  exact H
end UniformPoints_1.PolynomialValuations_1.S
