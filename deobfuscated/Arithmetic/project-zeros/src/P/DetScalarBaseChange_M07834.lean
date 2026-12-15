module
public import P.ExistsUniformAdjointResidualBound_M22030

@[expose] public section

noncomputable section
namespace com_125.Field.DedekindMatrices

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem det_scalar_base_change (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) :
    (derivation_frame_base_change ω (a • (1 : Matrix κ κ O))).det = Algebra.norm ℤ a ^ Fintype.card κ := by
  have h : derivation_frame_base_change ω (a • (1 : Matrix κ κ O)) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix κ κ ℤ) (Algebra.leftMulMatrix ω a) := by
    ext ⟨k, d⟩ ⟨i, c⟩
    rw [Matrix.kroneckerMap_apply, Algebra.leftMulMatrix_eq_repr_mul]
    by_cases hki : k = i
    · subst hki
      simp [derivation_frame_base_change]
    · simp [derivation_frame_base_change, hki]
  rw [h, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Algebra.norm_eq_matrix_det ω]

end com_125.Field.DedekindMatrices
