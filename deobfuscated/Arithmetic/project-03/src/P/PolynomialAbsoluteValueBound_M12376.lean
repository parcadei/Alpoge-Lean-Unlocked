module
public import P.Core_M86779

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1

namespace det_derivation_eq_trace_mul_det

variable {R : Type} [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R)

def power_series_to_dual_number : R →+* DualNumber R where
  toFun r := TrivSqZeroExt.inl r + TrivSqZeroExt.inr (D r)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext <;> simp

end det_derivation_eq_trace_mul_det

theorem polynomial_absolute_value_bound_11 : det_derivation_eq_trace_mul_det := by
  intro R _ _ D ι _ _ Y Z h
  set incl := algebraMap R (DualNumber R)
  have int_109 : (det_derivation_eq_trace_mul_det.power_series_to_dual_number D).mapMatrix Z =
      (1 + (DualNumber.eps : DualNumber R) • Y.map incl) * Z.map incl := by
    rw [add_mul, one_mul, Matrix.smul_mul, ← Matrix.map_mul, ← h]
    ext i j <;> simp [incl, TrivSqZeroExt.algebraMap_eq_inl, det_derivation_eq_trace_mul_det.power_series_to_dual_number]
  have is_unit_of_matrix_base_change := (det_derivation_eq_trace_mul_det.power_series_to_dual_number D).map_det Z
  have dif_105 : (Z.map incl).det = incl Z.det := (incl.map_det Z).symm
  have htrace : (Y.map incl).trace = incl Y.trace := (AddMonoidHom.map_trace incl.toAddMonoidHom Y).symm
  rw [int_109, Matrix.det_mul, Matrix.det_one_add_smul, pow_two, DualNumber.eps_mul_eps, mul_zero, add_zero,
    dif_105, htrace] at is_unit_of_matrix_base_change
  have hsnd := congrArg TrivSqZeroExt.snd is_unit_of_matrix_base_change
  simp [incl, TrivSqZeroExt.algebraMap_eq_inl, det_derivation_eq_trace_mul_det.power_series_to_dual_number] at hsnd
  exact hsnd

end Corollaries_1.Curves_1
