import P.DotProductSingletonWords_M27608
import P.CommutingSpanInvolutionBound_M22096
import P.ExistsAnalyticInverseAdd_M75429

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.C.matrix_extension_property
open SiegelGeometry Matrix Complex
open SiegelGeometry.holds_for_admissible_forms (lattice_theta_summand)
open PolynomialMatrix_4.P (ConjugatePeriodLattice specialize_integer_variables)
open is_admissible_matrix (local_component_lifting adjoint_conjugate_bracket_coordinates)
variable {g r : ℕ}

theorem term {T : WittCoordinateLift (g + r)} (h : T.IsSymm) {u a b : ConjugatePeriodLattice (g + r)} {x y y' : ConjugatePeriodLattice g} {m : ConjugatePeriodLattice r}
    (hx : ∀ i, u (Fin.castAdd r i) = x i) (hm : ∀ j, u (Fin.natAdd g j) = m j) (ha : ∀ i, a (Fin.castAdd r i) = -y' i)
    (hb : ∀ i, b (Fin.castAdd r i) = y i) (h0 : ∀ j, b (Fin.natAdd g j) = 0) :
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2) = ex (m ⬝ᵥ exists_diagonalizing_matrix T *ᵥ m / 2) *
      (specialize_integer_variables ((2 * Real.pi * I) • adjoint_conjugate_bracket_coordinates T *ᵥ m) x * ex (x ⬝ᵥ local_component_lifting T *ᵥ x / 2 + x ⬝ᵥ y + y' ⬝ᵥ y / 2)) := by
  have : ∑ j, m j * ∑ i, T (Fin.natAdd g j) (Fin.castAdd r i) * x i =
      ∑ i, x i * ∑ j, T (Fin.castAdd r i) (Fin.natAdd g j) * m j := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h.apply]; ring
  simp only [specialize_integer_variables, ex, ← exp_add, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, mulVec, Fin.sum_univ_add, hx, hm, ha, hb, h0, mul_add, Finset.sum_add_distrib, this, local_component_lifting, adjoint_conjugate_bracket_coordinates, exists_diagonalizing_matrix,
    submatrix_apply, mul_zero, Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib]
  ring

theorem coe : matrix_extension_property := by
  intro g r M T k h
  rw [PolynomialMatrix_4.P.M.theta_series_factorization, ← tsum_mul_left, PolynomialMatrix_4.P.sym_of_symmetric (show (local_component_lifting T)ᵀ = local_component_lifting T from h.submatrix _), is_admissible_matrix.co, is_admissible_matrix.exists_bounded_rational_witness]
  refine tsum_congr fun n => ?_
  dsimp only [lattice_theta_summand]
  refine term h (fun i => ?_) (fun j => ?_) (fun i => ?_) (fun i => ?_) fun j => ?_
  · simp [sub_eq_add_neg]
  · rcases k with ⟨_ | p, c⟩
    · simp [aeval_preserves_congruence]
    · simp only [aeval_preserves_congruence, Sum.elim_inr, Fin.addCases_right, Option.elim]
      split_ifs <;> simp
  all_goals simp

end differentiable_function_integral_estimate.C.matrix_extension_property
