import P.FinitePlaceMatrixBound_M47764
import P.ValuationLeOneOfIsIntegral_M16173

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix

namespace finite_place_number_field_matrix_condition

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

omit [NumberField F] in
theorem det_border_matrix (d : F) (B : Matrix (Fin n) (Fin n) F) :
    (border_matrix d B).det = d * B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [border_matrix, Fin.succAbove_zero, of_apply, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul]
  congr 1

theorem finite_place_matrix_mul_le_one (w : FinitePlace F) {A B : Matrix (Fin n) (Fin n) F}
    (hA : ∀ i k, w (A i k) ≤ 1) (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) :
    w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine uniform_denominator.valuation_sum_mul_pow_le_one w _ _ fun j _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one

theorem finite_place_bound_empty (w : FinitePlace F) (B : Matrix (Fin 0) (Fin 0) F) :
    finite_place_matrix_bound w B = 1 := by
  rw [finite_place_matrix_bound, AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
  intro a _ k
  exact k.elim0

end finite_place_number_field_matrix_condition

open finite_place_number_field_matrix_condition in
theorem number_field_matrix_condition_holds_1 : finite_place_number_field_matrix_condition := by
  intro hP hU hB hE F _ _ n
  induction n with
  | zero =>
    intro w B _ _
    simp [finite_place_bound_empty, Matrix.det_isEmpty]
  | succ n ih =>
    intro w B dif_105 hint
    obtain ⟨U, V, d, B', hU', hV', heq, hB'⟩ := hE F n w B hint
    have hidx : finite_place_matrix_bound w B = finite_place_matrix_bound w (U * B * V) := by
      rw [(hU F _ w V (U * B) hV').2, (hU F _ w U B hU').1]
    have h_loc_13170 : (U * B * V).det = U.det * B.det * V.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
    have h_loc_10578 : U.det ≠ 0 := fun h => by simpa [h] using hU'.2
    have hV0 : V.det ≠ 0 := fun h => by simpa [h] using hV'.2
    have h_loc_2140 : d * B'.det = U.det * B.det * V.det := by
      rw [← det_border_matrix, ← heq, h_loc_13170]
    have height_bound_prod : d * B'.det ≠ 0 := by
      rw [h_loc_2140]; exact mul_ne_zero (mul_ne_zero h_loc_10578 dif_105) hV0
    have hd : d ≠ 0 := left_ne_zero_of_mul height_bound_prod
    have h_le_288 : B'.det ≠ 0 := right_ne_zero_of_mul height_bound_prod
    have hint' : ∀ i k, w ((U * B * V) i k) ≤ 1 :=
      finite_place_matrix_mul_le_one w (finite_place_matrix_mul_le_one w hU'.1 hint) hV'.1
    have h_loc_24226 : w d ≤ 1 := by
      have := hint' 0 0
      rwa [heq] at this
    have h_loc_22872 : w B.det = w d * w B'.det := by
      rw [← map_mul, h_loc_2140, map_mul, map_mul, hU'.2, hV'.2, one_mul, mul_one]
    rw [hidx, heq, hB, Nat.cast_mul, hP F w d hd h_loc_24226, ih w B' h_le_288 hB', h_loc_22872, mul_inv]
