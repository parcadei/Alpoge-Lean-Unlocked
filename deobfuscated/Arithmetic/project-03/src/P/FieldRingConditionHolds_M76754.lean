module
public import P.LocalDivisorSpaces_M06901

public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}

private theorem minor_linear_combination_2 (P : GeneratingPointData B ν g y) (E E' : Fin g → ν) (j : Fin g)
    (v : Fin g → K) :
    algebraMap B K (P.minor E) * ∑ k, P.polynomial_list_entry E' j k * v k =
      ∑ i, algebraMap B K (P.minor (Function.update E' j (E i))) *
        ∑ k, P.polynomial_list_entry E i k * v k := by
  calc algebraMap B K (P.minor E) * ∑ k, P.polynomial_list_entry E' j k * v k
      = ∑ k, P.polynomial_list_entry E' j k * (algebraMap B K (P.minor E) • v) k := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, (∑ k, P.polynomial_list_entry E i k * v k) * ∑ k, P.polynomial_list_entry E' j k * P.index_eq (E i) k := by
        rw [P.matrix_relation_of_mem_span]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [P.minor_update_expansion, mul_comm]

private theorem indexed_polynomial_eq_volume_mul_adjugate (P : GeneratingPointData B ν g y) (E : Fin g → ν) (i k : Fin g) :
    P.polynomial_list_entry E i k = P.volume * (Matrix.of fun i j => P.index_eq (E i) j).adjugate k i := by
  rw [Matrix.adjugate_apply]
  rfl

theorem field_ring_condition_holds_2 : minor_update_and_determinant_identities := by
  intro B K ι ν _ _ _ g y P hinj
  refine ⟨fun E E' j f => ?_, fun E E' j e => hinj ?_, fun E i j => hinj ?_, fun E E' => hinj ?_⟩
  · have hf : ∀ E i, P.field E i f = ∑ k, P.polynomial_list_entry E i k * P.deriv k f := fun E i => by
      rw [P.derivative_eq_det_update_row, P.sum_mul_eq_volume_det_update_row]
    simpa only [hf] using minor_linear_combination_2 P E E' j fun k => P.deriv k f
  · simpa only [map_mul, map_sum, P.minor_update_expansion] using
      minor_linear_combination_2 P E E' j (P.index_eq e)
  · split_ifs with h
    · rw [h, Function.update_eq_self]
    · rw [map_zero, P.matrix_strict_bound]
      refine mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq h ?_)
      ext k
      simp [Function.update_of_ne h, Function.update_self]
  · rcases g with _ | n
    · simp [Subsingleton.elim E E']
    set A := Matrix.of fun i j => P.index_eq (E i) j
    set A' := Matrix.of fun i j => P.index_eq (E' i) j
    have hM : (algebraMap B K).mapMatrix (Matrix.of fun b i => P.minor (Function.update E' b (E i)))
        = (P.volume • A'.adjugate.transpose) * A.transpose := by
      ext b i
      simp [Matrix.mul_apply, ← P.minor_update_expansion, indexed_polynomial_eq_volume_mul_adjugate, A, A',
        mul_assoc]
    simp only [map_mul, map_pow, RingHom.map_det, hM, Matrix.det_mul, Matrix.det_smul,
      Matrix.det_transpose, Matrix.det_adjugate, Fintype.card_fin, P.matrix_strict_bound]
    simp only [A, A', Nat.add_sub_cancel]
    ring

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
