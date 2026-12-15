import Mathlib
import P.ProjCompSmulAdd_M24072
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

open scoped Kronecker

variable {g : ℕ}

private def symmetric_power_matrix (T : upper_half_plane_relation g ℝ) : upper_half_plane_relation g ℝ := -(Matrix.J (Fin g) ℝ * T)

private def transform_period_relation (T : upper_half_plane_relation g ℝ) : upper_half_plane_relation g ℝ := -(T * Matrix.J (Fin g) ℝ)

private def extend_atlas_at_index (i k : coordinate_linear_map_2 g) : MvPolynomial (coordinate_linear_map_2 g × coordinate_linear_map_2 g) ℝ :=
  -∑ m, MvPolynomial.C (Matrix.J (Fin g) ℝ i m) * MvPolynomial.X (m, k)

private def coordinate_entry_polynomial (l j : coordinate_linear_map_2 g) : MvPolynomial (coordinate_linear_map_2 g × coordinate_linear_map_2 g) ℝ :=
  -∑ m, MvPolynomial.X (l, m) * MvPolynomial.C (Matrix.J (Fin g) ℝ m j)

private def atlas_mul_coordinate_entry (a b : coordinate_linear_map_2 g × coordinate_linear_map_2 g) : MvPolynomial (coordinate_linear_map_2 g × coordinate_linear_map_2 g) ℝ :=
  extend_atlas_at_index a.1 b.1 * coordinate_entry_polynomial b.2 a.2

private theorem block_polynomial_matrix_eq_kronecker (T : upper_half_plane_relation g ℝ) :
    blo_100 atlas_mul_coordinate_entry T = symmetric_power_matrix T ⊗ₖ (transform_period_relation T)ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [blo_100, atlas_mul_coordinate_entry, extend_atlas_at_index, coordinate_entry_polynomial, of_apply, map_mul, map_neg, map_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_X, kroneckerMap_apply, transpose_apply, symmetric_power_matrix,
    transform_period_relation, Matrix.neg_apply, Matrix.mul_apply]

private def integral_coordinate_matrix_map (g : ℕ) : GermExpressionBound g →* Matrix (coordinate_linear_map_2 g × coordinate_linear_map_2 g) (coordinate_linear_map_2 g × coordinate_linear_map_2 g) ℤ where
  toFun γ := γ.1 ⊗ₖ (γ⁻¹).1ᵀ
  map_one' := by simp
  map_mul' γ δ := by
    rw [_root_.mul_inv_rev, Submonoid.coe_mul, Submonoid.coe_mul, transpose_mul, mul_kronecker_mul]

private def coordinate_polynomial_matrix (g : ℕ) : upper_half_plane_relation g ℝ →ₗ[ℝ] Matrix (coordinate_linear_map_2 g × coordinate_linear_map_2 g) (coordinate_linear_map_2 g × coordinate_linear_map_2 g) ℝ where
  toFun a := a ⊗ₖ 1 - 1 ⊗ₖ aᵀ
  map_add' a b := by
    simp only [add_kronecker, transpose_add, kronecker_add]
    abel
  map_smul' r a := by
    simp only [smul_kronecker, transpose_smul, kronecker_smul, RingHom.id_apply, smul_sub]

private theorem conjugation_matrix_mul_vec (γ : GermExpressionBound g) (b : upper_half_plane_relation g ℤ) :
    integral_coordinate_matrix_map g γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2 := by
  funext e
  simp only [integral_coordinate_matrix_map, MonoidHom.coe_mk, OneHom.coe_mk, mulVec, dotProduct, kroneckerMap_apply,
    transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem commutator_matrix_mul_vec (a b : upper_half_plane_relation g ℝ) :
    coordinate_polynomial_matrix g a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2 := by
  funext e
  simp only [coordinate_polynomial_matrix, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, Matrix.sub_apply,
    kroneckerMap_apply, transpose_apply, one_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.mem_univ, ite_true, Finset.sum_const_zero]
  simp only [mul_comm]

private theorem pos_def_symmetric_kronecker (T : upper_half_plane_relation g ℝ) (hT : upper_half_plane_condition T) :
    (symmetric_power_matrix T ⊗ₖ (transform_period_relation T)ᵀ).PosDef := by
  obtain ⟨hsq, -, hpos⟩ := hT
  have h_lt_1150 : (symmetric_power_matrix T).PosDef := hpos
  have hmul : symmetric_power_matrix T * transform_period_relation T = 1 := by
    simp only [symmetric_power_matrix, transform_period_relation, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, J_squared, neg_neg]
  rw [← Matrix.inv_eq_right_inv hmul]
  exact h_lt_1150.kronecker h_lt_1150.inv.transpose

private theorem cast_conjugation_matrix_eq_kronecker (γ : GermExpressionBound g) :
    (integral_coordinate_matrix_map g γ).map (Int.cast : ℤ → ℝ) = integral_matrix_over_ring ℝ γ ⊗ₖ (integral_matrix_over_ring ℝ γ⁻¹)ᵀ := by
  ext a b
  simp [integral_coordinate_matrix_map, integral_matrix_over_ring]

private theorem integral_matrix_mem_symplectic_group (γ : GermExpressionBound g) : integral_matrix_over_ring ℝ γ ∈ symplecticGroup (Fin g) ℝ := by
  have blo_104 : (Matrix.J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = Matrix.J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply]
  rw [SymplecticGroup.mem_iff]
  have h := congrArg (fun M => M.map (Int.cast : ℤ → ℝ)) (SymplecticGroup.mem_iff.mp γ.2)
  simpa [integral_matrix_over_ring, Matrix.map_mul_intCast, transpose_map, blo_104] using h

private theorem integral_matrix_inv_mul_1 (γ : GermExpressionBound g) : integral_matrix_over_ring ℝ γ⁻¹ * integral_matrix_over_ring ℝ γ = 1 := by
  simp only [integral_matrix_over_ring]
  rw [← Matrix.map_mul_intCast, ← Submonoid.coe_mul, inv_mul_cancel]
  simp

private theorem kronecker_congruence_identity (A C T : upper_half_plane_relation g ℝ) (hCA : C * A = 1)
    (hA : Aᵀ * Matrix.J (Fin g) ℝ * A = Matrix.J (Fin g) ℝ)
    (hC : C * Matrix.J (Fin g) ℝ * Cᵀ = Matrix.J (Fin g) ℝ) :
    (A ⊗ₖ Cᵀ)ᵀ * (symmetric_power_matrix (A * T * C) ⊗ₖ (transform_period_relation (A * T * C))ᵀ) * (A ⊗ₖ Cᵀ) =
      symmetric_power_matrix T ⊗ₖ (transform_period_relation T)ᵀ := by
  rw [← kroneckerMap_transpose, transpose_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul]
  congr 1
  · simp only [symmetric_power_matrix, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show Aᵀ * (Matrix.J (Fin g) ℝ * (A * T * C)) * A =
        Aᵀ * Matrix.J (Fin g) ℝ * A * T * (C * A) by simp only [Matrix.mul_assoc], hA, hCA,
      Matrix.mul_one]
  · rw [show C * (transform_period_relation (A * T * C))ᵀ * Cᵀ = (C * transform_period_relation (A * T * C) * Cᵀ)ᵀ by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]]
    congr 1
    simp only [transform_period_relation, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show C * (A * T * C * Matrix.J (Fin g) ℝ) * Cᵀ =
        C * A * T * (C * Matrix.J (Fin g) ℝ * Cᵀ) by simp only [Matrix.mul_assoc], hCA, hC,
      Matrix.one_mul]

private theorem block_polynomial_matrix_invariant (γ : GermExpressionBound g) (T : upper_half_plane_relation g ℝ) :
    ((integral_coordinate_matrix_map g γ).map (Int.cast : ℤ → ℝ))ᵀ * blo_100 atlas_mul_coordinate_entry (period_relation_action ℝ γ T) *
      (integral_coordinate_matrix_map g γ).map (Int.cast : ℤ → ℝ) = blo_100 atlas_mul_coordinate_entry T := by
  rw [cast_conjugation_matrix_eq_kronecker, block_polynomial_matrix_eq_kronecker, block_polynomial_matrix_eq_kronecker]
  exact kronecker_congruence_identity _ _ T (integral_matrix_inv_mul_1 γ) (SymplecticGroup.mem_iff'.mp (integral_matrix_mem_symplectic_group γ))
    (SymplecticGroup.mem_iff.mp (integral_matrix_mem_symplectic_group γ⁻¹))

private theorem directional_derivative_kronecker (F : invariant_forms_submodule g → upper_half_plane_relation g ℝ) (v w : invariant_forms_submodule g)
    (hF : ∀ a b, DifferentiableAt ℝ (fun y => F y a b) v) :
    matrix_directional_derivative ℝ (fun y => symmetric_power_matrix (F y) ⊗ₖ (transform_period_relation (F y))ᵀ) v w =
      symmetric_power_matrix (matrix_directional_derivative ℝ F v w) ⊗ₖ (transform_period_relation (F v))ᵀ + symmetric_power_matrix (F v) ⊗ₖ (transform_period_relation (matrix_directional_derivative ℝ F v w))ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [matrix_directional_derivative, of_apply, kroneckerMap_apply, transpose_apply, symmetric_power_matrix, transform_period_relation,
    Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply]
  have h1 : HasFDerivAt (fun y => -∑ m, Matrix.J (Fin g) ℝ i m * F y m k)
      (-∑ m, Matrix.J (Fin g) ℝ i m • fderiv ℝ (fun y => F y m k) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF m k).hasFDerivAt.const_mul (Matrix.J (Fin g) ℝ i m)).neg
  have h2 : HasFDerivAt (fun y => -∑ m, F y l m * Matrix.J (Fin g) ℝ m j)
      (-∑ m, Matrix.J (Fin g) ℝ m j • fderiv ℝ (fun y => F y l m) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF l m).hasFDerivAt.mul_const (Matrix.J (Fin g) ℝ m j)).neg
  rw [HasFDerivAt.fderiv (f := fun y => (-∑ m, Matrix.J (Fin g) ℝ i m * F y m k) *
    -∑ m, F y l m * Matrix.J (Fin g) ℝ m j) (h1.mul h2)]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul]
  simp only [mul_comm]
  ring

private theorem kronecker_commutator_identity (T D : upper_half_plane_relation g ℝ) (hsq : T * T = -1) (hD : D * T + T * D = 0) :
    symmetric_power_matrix D ⊗ₖ (transform_period_relation T)ᵀ + symmetric_power_matrix T ⊗ₖ (transform_period_relation D)ᵀ =
      symmetric_power_matrix T ⊗ₖ (transform_period_relation T)ᵀ * coordinate_polynomial_matrix g (-(T * D)) := by
  have h_loc_9541 : symmetric_power_matrix T * -(T * D) = symmetric_power_matrix D := by
    simp only [symmetric_power_matrix, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg]
  have h_loc_18421 : -(T * D) * transform_period_relation T = -transform_period_relation D := by
    have h_loc_10976 : D * T = -(T * D) := eq_neg_of_add_eq_zero_left hD
    simp only [transform_period_relation, neg_mul_neg, neg_neg]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D T, h_loc_10976, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc T (T * D), ← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul,
      Matrix.neg_mul, neg_neg]
  simp only [coordinate_polynomial_matrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sub, ← mul_kronecker_mul,
    Matrix.mul_one]
  rw [h_loc_9541, ← transpose_mul, h_loc_18421]
  ext a b
  simp [kroneckerMap_apply]

theorem polynomial_analytic_derivative : analytic_regularity_of_differential_condition := by
  intro _ hJ1 _ complex_real_data differential_compatibility_5 g
  refine ⟨{ ρ := integral_coordinate_matrix_map g, mal_100 := coordinate_polynomial_matrix g, Hp := atlas_mul_coordinate_entry, pos := ?_, inv := ?_, aev_100 := ?_ },
    conjugation_matrix_mul_vec, commutator_matrix_mul_vec⟩
  · intro v wed_100
    rw [block_polynomial_matrix_eq_kronecker]
    exact pos_def_symmetric_kronecker _ (hJ1 g (sym v) wed_100).2.1
  · intro γ v wed_100
    rw [((complex_real_data g).2.2 γ).2 v wed_100]
    exact block_polynomial_matrix_invariant γ (lift_paired_indices v)
  · intro v wed_100 w
    obtain ⟨hI, hpp⟩ := differential_compatibility_5 g v wed_100 w
    have hsq : lift_paired_indices v * lift_paired_indices v = -1 := (hJ1 g (sym v) wed_100).2.1.1
    have hD : matrix_directional_derivative ℝ lift_paired_indices v w * lift_paired_indices v + lift_paired_indices v * matrix_directional_derivative ℝ lift_paired_indices v w = 0 := by
      simpa [pp, LinearMap.mem_ker] using hpp
    have hdiff : ∀ a b, DifferentiableAt ℝ (fun y => lift_paired_indices y a b) v := fun a b =>
      ((complex_real_data g).2.1 a b v wed_100).differentiableAt
    simp_rw [block_polynomial_matrix_eq_kronecker]
    rw [directional_derivative_kronecker lift_paired_indices v w hdiff, hI]
    exact kronecker_commutator_identity _ _ hsq hD

end SiegelGeometry.holds_for_admissible_forms
