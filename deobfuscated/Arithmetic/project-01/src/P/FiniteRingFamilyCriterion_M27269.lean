module
public import P.HomogeneousKernelPresentationCondition_M15964

public section

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open GradedFreeComplex

theorem finite_ring_family_criterion : projective_polynomial_system := by
  intro ι B _ _ C j
  refine ⟨fun c => ?_, fun c => ?_, fun c c' => ?_⟩
  · funext J
    simp only [graded_boundary, alternating_face_sum, Matrix.mulVec_sum, Matrix.mulVec_smul]
  · funext J
    rw [graded_boundary, graded_boundary, Matrix.mulVec_mulVec, ← Matrix.map_mul, C.diff_mul_diff,
      Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]
    rfl
  · funext J
    simp only [graded_boundary, Pi.add_apply, Matrix.mulVec_add]

end w_arith.AbelianHeights_1.curve_open_pair_data
