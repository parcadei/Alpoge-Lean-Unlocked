module
public import P.ResidueRingMatrixBound_M02025
public import P.PrimeDvdOfZeroWittCoeff_M51104
public import P.InvariantSiegelFamily_M63356
public import P.MatrixFamilyPairingComm_M50574
public import P.AdjointRelationOfTraceSqEq_M13756
public import P.InvFunApplyProjectiveLift_M51185
public import P.PadicComplexValuation_M68977
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
namespace residue_ring_matrix_bound
variable {p : ℕ} [Fact p.Prime]

theorem lifted_basis_of_is_unit_det {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (witt_vector_ring p)}
    (hM : IsUnit M.det) : IntegralDifferentialBasis M := by
  have dif_105 : IsUnit ((WittVector.constantCoeff : witt_vector_ring p →+* PrimeLocalAnalysis.padic_matrix_set_transform p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 dif_105)
  unfold IntegralDifferentialBasis
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem lifted_basis_diagonal_of_units {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → witt_vector_ring p} (hd : ∀ r, IsUnit (d r)) :
    IntegralDifferentialBasis (Matrix.diagonal d) :=
  lifted_basis_of_is_unit_det (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem is_unit_of_congr_one {v : witt_vector_ring p} (wed_100 : (p : witt_vector_ring p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := wed_100
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem weight_norm_add_le {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : norm_kronecker_eq_mul f (m + c) ≤ norm_kronecker_eq_mul f m := by
  unfold norm_kronecker_eq_mul
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem transvection_eq_update_row {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (s : witt_vector_ring p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (witt_vector_ring p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → witt_vector_ring p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases h_loc_8379 : l = y
      · subst h_loc_8379; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, h_loc_8379, Ne.symm hl, Ne.symm h_loc_8379]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def witt_unit_vector {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (witt_vector_ring p)ˣ) : ρ → witt_vector_ring p :=
  fun r => if r = x then (v : witt_vector_ring p) else if r = y then ((v⁻¹ : (witt_vector_ring p)ˣ) : witt_vector_ring p) else 1

theorem diagonal_transvection_factorization {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (v : (witt_vector_ring p)ˣ) :
    Matrix.diagonal (witt_unit_vector x y v) = Matrix.transvection x y (v : witt_vector_ring p) *
      (Matrix.transvection y x (-((v⁻¹ : (witt_vector_ring p)ˣ) : witt_vector_ring p)) * (Matrix.transvection x y (v : witt_vector_ring p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1))))) := by
  rw [show Matrix.transvection x y (-1 : witt_vector_ring p) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have wed_100 : (v : witt_vector_ring p) * ((v⁻¹ : (witt_vector_ring p)ˣ) : witt_vector_ring p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, witt_unit_vector, Matrix.diagonal_apply]
    by_cases h_le_2154 : l = x
    · rw [h_le_2154]; simp [hxy.symm]
    · by_cases h_loc_8379 : l = y
      · rw [h_loc_8379]; simp [hxy, wed_100]
      · simp [Ne.symm h_le_2154, Ne.symm h_loc_8379]
  · by_cases h_loc_23522 : r = y
    · rw [h_loc_23522]
      simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, witt_unit_vector, Matrix.diagonal_apply]
      by_cases h_le_2154 : l = x
      · rw [h_le_2154]; simp [hxy.symm]
      · by_cases h_loc_8379 : l = y
        · rw [h_loc_8379]; simp [hxy, hxy.symm]
        · simp [Ne.symm h_le_2154, Ne.symm h_loc_8379]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx, Matrix.transvection_mul_apply_of_ne _ _ _ _ h_loc_23522,
        witt_unit_vector, Matrix.diagonal_apply, Matrix.one_apply, hrx, h_loc_23522, ite_false]

end residue_ring_matrix_bound
end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
