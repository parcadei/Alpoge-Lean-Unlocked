module
public import P.LinearFractionNatDegreeLeOne_M46889
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.BoundaryClosedFlags

def ternary_index_matrix (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := generator_matrix (R := ℝ) r v * fin_100 r v

def exists_fraction_of_adjoin_eq (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) : Matrix (Fin (i + 1)) (Fin (i + 1)) ℝ :=
  fun k l => (ternary_index_matrix r v)⁻¹ (Fin.castLE h k) (Fin.castLE h l)

theorem matrix_block_triangular_dual (r : ℕ) (v : Fin 3) : Matrix.BlockTriangular (ternary_index_matrix r v) OrderDual.toDual :=
  fun _ _ hij => translation_matrix_of_lt r v (OrderDual.toDual_lt_toDual.1 hij)

theorem is_unit_projective_matrix_det (r : ℕ) (v : Fin 3) : IsUnit (ternary_index_matrix r v).det := by
  rw [Matrix.det_of_isLowerTriangular _ (matrix_block_triangular_dual r v)]
  refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun l _ => ?_)
  rw [show ternary_index_matrix r v l l = sd r v l from translation_matrix_diag r v l]
  exact (lt_of_lt_of_le (by positivity) (third_pow_le_sd r v l)).ne'

theorem fraction_eq_zero_of_lt (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) {k l : Fin (i + 1)} (exists_compatible_local_transform : k < l) :
    exists_fraction_of_adjoin_eq r v h k l = 0 := by
  have h_ne_zero_522 := matrix_block_triangular_dual r v
  haveI := (ternary_index_matrix r v).invertibleOfIsUnitDet (is_unit_projective_matrix_det r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular h_ne_zero_522
  exact hinv (OrderDual.toDual_lt_toDual.2 ((Fin.castLE_lt_castLE_iff h).2 exists_compatible_local_transform))

theorem diagonal_entry_eq_inv (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (l : Fin (i + 1)) :
    exists_fraction_of_adjoin_eq r v h l l = 1 / sd r v (Fin.castLE h l) := by
  have h_ne_zero_522 := matrix_block_triangular_dual r v
  haveI := (ternary_index_matrix r v).invertibleOfIsUnitDet (is_unit_projective_matrix_det r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular h_ne_zero_522
  set j := Fin.castLE h l
  have hmul : (ternary_index_matrix r v)⁻¹ * ternary_index_matrix r v = 1 := Matrix.nonsing_inv_mul _ (is_unit_projective_matrix_det r v)
  have h1 := congrFun (congrFun hmul j) j
  rw [Matrix.mul_apply, Finset.sum_eq_single j, Matrix.one_apply_eq] at h1
  · have h2 : ternary_index_matrix r v j j = sd r v j := translation_matrix_diag r v j
    rw [h2] at h1
    exact eq_one_div_of_mul_eq_one_left h1
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · rw [show ternary_index_matrix r v b j = 0 from translation_matrix_of_lt r v hlt, mul_zero]
    · rw [hinv (OrderDual.toDual_lt_toDual.2 hgt), zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem inverse_matrix_mul_vec_cast (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (y : Fin (r + 1) → ℝ)
    (k : Fin (i + 1)) :
    (exists_fraction_of_adjoin_eq r v h *ᵥ fun l => bilinear_map_mem_of_compatible v y (Fin.castLE h l)) k = ((fin_100 r v)⁻¹ *ᵥ y) (Fin.castLE h k) := by
  have h_ne_zero_522 := matrix_block_triangular_dual r v
  haveI := (ternary_index_matrix r v).invertibleOfIsUnitDet (is_unit_projective_matrix_det r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular h_ne_zero_522
  have h_measurable_7 : fin_100 r v * (fin_100 r v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (coefficient_matrix_det_is_unit r v)
  have e : ternary_index_matrix r v *ᵥ ((fin_100 r v)⁻¹ *ᵥ y) = bilinear_map_mem_of_compatible v y := by
    rw [Matrix.mulVec_mulVec, ternary_index_matrix, mul_assoc, h_measurable_7, mul_one]
    rfl
  have e2 : (ternary_index_matrix r v)⁻¹ *ᵥ bilinear_map_mem_of_compatible v y = (fin_100 r v)⁻¹ *ᵥ y := by
    rw [← e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (is_unit_projective_matrix_det r v), Matrix.one_mulVec]
  rw [← e2]
  simp only [Matrix.mulVec, dotProduct, exists_fraction_of_adjoin_eq]
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro j hj
    have hlt : Fin.castLE h k < j := by
      by_contra hc
      push_neg at hc
      have hj' : (j : ℕ) < i + 1 := by
        have := Fin.le_def.1 hc
        simp only [Fin.coe_castLE] at this
        omega
      exact hj ⟨⟨j, hj'⟩, Fin.ext rfl⟩
    rw [hinv (OrderDual.toDual_lt_toDual.2 hlt), zero_mul]
  · intro m
    rfl

theorem cast_bilinear_coordinate {r : ℕ} (v : Fin 3) (Z : Fin (r + 1) → ℤ) (l : Fin (r + 1)) :
    ((bilinear_map_mem_of_compatible v Z l : ℤ) : ℝ) = bilinear_map_mem_of_compatible v (fun j => (Z j : ℝ)) l := by
  simp only [bilinear_map_mem_of_compatible, Matrix.mulVec, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rcases hnd : faithful_killing_representation v with _ | t <;> simp [generator_matrix, hnd, translation_matrix]

end ExtendedRiemannHypothesis_1.Filter.BoundaryClosedFlags
