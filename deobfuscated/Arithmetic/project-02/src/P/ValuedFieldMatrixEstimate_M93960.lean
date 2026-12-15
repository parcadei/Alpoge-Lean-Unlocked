import P.ExistsRightInverseMinorBound_M05259
import P.ExistsExponentialCountingParameters_M28784

namespace w_arith.PolynomialLinearAlgebra_1.Cone

theorem valued_field_matrix_estimate : valued_differential_condition := by
  intro k K _ _ _ n z a D O hz
  classical
  set v := O.valuation with wed_100
  have hle : ∀ i, v (z i) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (hz i).1
  let u : Fin n → K := fun i => if a i = 0 ∧ v (z i) < 1 then 1 + z i else z i
  have h_loc_14607 : ∀ j i, D j (u i) = D j (z i) := by
    intro j i
    simp only [u]
    split_ifs <;> simp
  have hvu : ∀ i, v (u i) = if 0 < a i then v (z i) else 1 := by
    intro i
    by_cases ha : a i = 0
    · simp only [u, ha, true_and, lt_irrefl, ite_false]
      split_ifs with h
      · exact Valuation.map_one_add_of_lt v h
      · exact le_antisymm (hle i) (not_lt.1 h)
    · simp [u, ha, Nat.pos_of_ne_zero ha]
  refine ⟨u, ?_, ?_⟩
  · intro h_monic_17 i
    rw [hvu]
    split_ifs with ha
    · by_contra eva_108
      have hlt : v (z i) < 1 := lt_of_le_of_ne (hle i) eva_108
      have h1 : v (∏ j, z j ^ a j) ≤ v (z i) ^ a i := by
        rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_pow]
        exact mul_le_of_le_one_right' (Finset.prod_le_one fun j _ => by
          rw [map_pow]; exact pow_le_one' (hle j) _)
      exact absurd (lt_of_le_of_lt h1 (pow_lt_one' hlt ha.ne')) (not_lt.2 h_monic_17)
    · rfl
  · have dif_105 : derivation_height D u = (∏ i, (u i)⁻¹) * DenseRationalPlaceSystem.exists_section_derivative_matrix D z := by
      unfold derivation_height DenseRationalPlaceSystem.exists_section_derivative_matrix
      rw [← Matrix.det_transpose (Matrix.of fun i j => D j (z i)), ← Matrix.det_mul_row]
      congr 1
      ext j i
      simp [h_loc_14607, div_eq_inv_mul]
    have h_loc_3489 : v (DenseRationalPlaceSystem.exists_mul_representative a z) = ∏ i, v (u i) := by
      simp only [DenseRationalPlaceSystem.exists_mul_representative, map_prod, hvu, Finset.prod_ite, Finset.prod_const_one, mul_one]
    rw [dif_105, map_mul, map_div₀, h_loc_3489, map_prod, div_eq_mul_inv, mul_comm]
    simp [map_inv₀, Finset.prod_inv_distrib]

end w_arith.PolynomialLinearAlgebra_1.Cone
