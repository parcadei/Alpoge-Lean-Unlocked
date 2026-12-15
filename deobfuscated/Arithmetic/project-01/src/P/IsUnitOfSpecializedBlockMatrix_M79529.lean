import P.ExistsMultipleOfEigenvalueMem_M99354
import P.ProportionalOfTorsion_M98879
import P.MatrixBoundsOfEntrywiseApprox_M68267
set_option autoImplicit false

open MvPolynomial Filter Topology SmoothHypersurfaces_1
open Matrix hiding vec

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace PolynomialReduction_3
variable {N : ℕ} {J : Type} {G : J → GeneratedDegreeBound N} {x : E N}

theorem fraction_field_evaluation (x z : E N) : trace (proj_comp_smul_add x * proj_comp_smul_add z) = matrix_family_bilinear_form z x * matrix_family_bilinear_form x z / (matrix_family_bilinear_form x x * matrix_family_bilinear_form z z) := by
  show ∑ i, ∑ j, x i * star (x j) / matrix_family_bilinear_form x x * (z j * star (z i) / matrix_family_bilinear_form z z) =
    (∑ i, star (z i) * x i) * (∑ j, star (x j) * z j) / _
  rw [Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem is_unit_of_specialized_block_matrix (h : ∀ j, eval x (G j) = 0) {w : E N} (hw : bounded_relation_complexity_comp G x w = 0) {f : GeneratedDegreeBound N} (hf : f ∈ gen G) :
    eval x f = 0 ∧ ∑ i, eval x (pderiv i f) * w i = 0 := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨j, rfl⟩ := m
    exact ⟨h j, congrFun hw j⟩
  | zero => simp
  | add f g _ _ a b =>
    refine ⟨by rw [map_add, a.1, b.1, add_zero], ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib, a.2, b.2, add_zero]
  | smul g f _ a =>
    refine ⟨by rw [smul_eq_mul, map_mul, a.1, mul_zero], ?_⟩
    simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, a.1, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum,
      a.2, mul_zero]

theorem residue_eval_of_small_pderiv {d : ℕ} (hG : ∀ j, (G j).IsHomogeneous d) (h : ∀ j, eval x (G j) = 0) : bounded_relation_complexity_comp G x x = 0 := by
  refine _root_.funext fun j => ?_
  have := congrArg (eval x) (hG j).sum_X_mul_pderiv
  rw [map_nsmul, h j, smul_zero, map_sum] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [map_mul, eval_X, mul_comm]

end PolynomialReduction_3

theorem analytic_differentiability_12 : analytic_section_differentiability_condition := fun N J G x => by
  refine ⟨⟨fun h => ⟨h.1, fun j => h.2 _ (Ideal.subset_span ⟨j, rfl⟩)⟩, fun h => ⟨h.1, fun f hf => ?_⟩⟩,
    fun h w => ⟨fun hw => _root_.funext fun j => hw _ (Ideal.subset_span ⟨j, rfl⟩), fun hw f hf => (PolynomialReduction_3.is_unit_of_specialized_block_matrix h.2 hw hf).2⟩,
    fun a ha => ?_, fun h => ⟨HomogeneousContinuity.continuous_at_frame_of_ne_zero h, exists_minor_with_bounded_coordinates_1.self_pairing_ne_zero h, fun z hz => ⟨fun e => HomogeneousContinuity.exists_branched_fibers_and_pullback hz e.symm, ?_⟩⟩,
    fun d hG h => ⟨PolynomialReduction_3.residue_eval_of_small_pderiv hG h.2, fun a ha => ⟨⟨smul_ne_zero ha h.1, fun j => ?_⟩, fun w => ?_⟩⟩⟩
  · exact (PolynomialReduction_3.is_unit_of_specialized_block_matrix (w := 0) h.2 (_root_.funext fun j => by simp [bounded_relation_complexity_comp]) hf).1
  · by_cases h : x = 0
    · rw [h, smul_zero]
    · exact HomogeneousContinuity.projection_smul_eq h ha
  · have e : matrix_family_bilinear_form z x = star (matrix_family_bilinear_form x z) := by simp [matrix_family_bilinear_form, dotProduct, mul_comm]
    rw [PolynomialReduction_3.fraction_field_evaluation, e]
    simp [exists_minor_with_bounded_coordinates_1.self_pairing_ne_zero h, exists_minor_with_bounded_coordinates_1.self_pairing_ne_zero hz]
  · rw [exists_minor_with_bounded_coordinates_1.eval_weighted_homogeneous_scale (hG j), h.2 j, mul_zero]
  · rw [exists_minor_with_bounded_coordinates_1.relation_complexity_smul hG, smul_eq_zero_iff_right (pow_ne_zero _ ha)]

end ProjectiveVarieties_1.centralizes_rational_vector
