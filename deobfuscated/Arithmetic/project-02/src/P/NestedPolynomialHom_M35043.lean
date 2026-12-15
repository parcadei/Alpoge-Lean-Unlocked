import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem nested_polynomial_hom : normalized_moments_of_invariant_spans := by
  intro cl hK k F _ _ _ _ X E T M u t hu exists_weighted_homogeneous_monic_relation
  have hM := cl.intermediate_field_polynomial_condition_holds_6
  have hA := cl.to_add_valuation_1
  have hP1 : ∀ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le P.exists_bounded_homogeneous_reduction = 1 := fun P => P.rec_101 cl.algebraic_extension_condition_3
  have hP0 : ∀ P : Place_1 k F, P.exists_bounded_homogeneous_reduction ≠ 0 := fun P => P.homogeneous_reduction_ne_zero cl.algebraic_extension_condition_3
  set PadicComplexRealization : CartierDivisor k F := ∑ Q ∈ T, Finsupp.single Q (M Q : ℤ) with h_loc_14898
  have h_loc_10023 : ∀ Q, PadicComplexRealization Q = if Q ∈ T then (M Q : ℤ) else 0 := by
    intro Q
    rw [h_loc_14898, Finsupp.finset_sum_apply]
    simp [Finsupp.single_apply]
  have h_loc_20271 : PadicComplexRealization.finrank_adjoin_le_card_of_galois_labels = ∑ Q ∈ T, (M Q : ℤ) := by
    show divisor_degree_2 (k := k) (F := F) PadicComplexRealization = _
    rw [h_loc_14898, map_sum]
    exact Finset.sum_congr rfl fun Q _ => weight_single_1 Q _
  have hle_121 : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 < (E - PadicComplexRealization).finrank_adjoin_le_card_of_galois_labels := by
    rw [total_degree_aeval_le_of_affine_1, h_loc_20271]
    exact_mod_cast exists_weighted_homogeneous_monic_relation
  have exists_map_of_projective_relations := ((hK k F X).2 (E - PadicComplexRealization)).2.2.2.2.2.2 hle_121
  let c : Place_1 k F → ℤ → k := fun P i => t P i.toNat
  let poly : Place_1 k F → F := fun P =>
    ∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.exists_bounded_homogeneous_reduction ^ i
  choose semiring_polynomial h_arg_13551 h_arg_11009 using fun P => exists_map_of_projective_relations P (poly P / u P)
  have exists_mvpolynomial_of_bivariate : ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions 1 (poly P) := by
    intro P
    show P.finrank_le_sum_local_contributions 1 (∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.exists_bounded_homogeneous_reduction ^ i)
    refine P.local_bound_sum hA _ _ _ fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
    have hz : P.finrank_le_sum_local_contributions i (P.exists_bounded_homogeneous_reduction ^ i) := Or.inr (by rw [P.valuation_exponent_zpow_1 hM (hP0 P), hP1 P, mul_one])
    have h2 := P.place_bound_const_mul hM (P.constant_regular_at_place cl.field_algebra_condition (c P i)) hz
    rw [zero_add] at h2
    exact P.place_order_antitone hi1 h2
  have h_mem_99 : ∀ P ∈ T, semiring_polynomial P ∈ galois_double_theta_translate k E := by
    intro P hP
    rw [cl.algebraic_extension_condition_1]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      have hh : Q.finrank_le_sum_local_contributions (-E Q) (poly Q / u Q) := by
        rw [div_eq_mul_inv]
        have hinv : Q.finrank_le_sum_local_contributions (-(E Q + 1)) (u Q)⁻¹ := Or.inr (by rw [Q.valuation_exponent_inv_3 hM (hu Q hP).1, (hu Q hP).2])
        have := Q.place_bound_const_mul hM (exists_mvpolynomial_of_bivariate Q) hinv
        exact Q.place_order_antitone (by omega) this
      have h1 : Q.finrank_le_sum_local_contributions (-E Q) (semiring_polynomial Q - poly Q / u Q) :=
        Q.place_order_antitone (by rw [Finsupp.sub_apply, h_loc_10023]; split_ifs <;> omega) (h_arg_13551 Q)
      have := hA k F Q (-E Q) _ _ h1 hh
      simpa using this
    · exact Q.place_order_antitone (by rw [Finsupp.sub_apply, h_loc_10023]; split_ifs <;> omega) (h_arg_11009 P Q hQ)
  refine ⟨∑ P ∈ T, semiring_polynomial P, Submodule.sum_mem _ h_mem_99, fun P hP N hN => ?_⟩
  obtain ⟨hu0, huo⟩ := hu P hP
  have h_le_3861 : (E - PadicComplexRealization) P = E P - M P := by rw [Finsupp.sub_apply, h_loc_10023, if_pos hP]
  have hu' : P.finrank_le_sum_local_contributions (E P + 1) (u P) := Or.inr huo.ge
  have h_mem_588 : P.finrank_le_sum_local_contributions (M P + 1) ((∑ Q ∈ T, semiring_polynomial Q) * u P - poly P) := by
    have hsplit : (∑ Q ∈ T, semiring_polynomial Q) * u P - poly P =
        (semiring_polynomial P - poly P / u P) * u P + (∑ Q ∈ T.erase P, semiring_polynomial Q) * u P := by
      rw [← Finset.add_sum_erase T semiring_polynomial hP, sub_mul, div_mul_cancel₀ _ hu0]
      ring
    rw [hsplit]
    refine hA k F P _ _ _ ?_ ?_
    · have := P.place_bound_const_mul hM (h_arg_13551 P) hu'
      rw [h_le_3861] at this
      exact P.place_order_antitone (by omega) this
    · have hs : P.finrank_le_sum_local_contributions (-(E - PadicComplexRealization) P) (∑ Q ∈ T.erase P, semiring_polynomial Q) :=
        P.local_bound_sum hA _ _ _ fun Q hQ => h_arg_11009 Q P (Finset.ne_of_mem_erase hQ).symm
      have := P.place_bound_const_mul hM hs hu'
      rw [h_le_3861] at this
      exact P.place_order_antitone (by omega) this
  have hg : P.finrank_le_sum_local_contributions 0 (((∑ Q ∈ T, semiring_polynomial Q) * u P - poly P) * P.exists_bounded_homogeneous_reduction ^ (-((M P : ℤ) + 1))) := by
    have hz : P.finrank_le_sum_local_contributions (-((M P : ℤ) + 1)) (P.exists_bounded_homogeneous_reduction ^ (-((M P : ℤ) + 1))) :=
      Or.inr (by rw [P.valuation_exponent_zpow_1 hM (hP0 P), hP1 P, mul_one])
    have := P.place_bound_const_mul hM h_mem_588 hz
    simpa using this
  have heq : (∑ Q ∈ T, semiring_polynomial Q) * u P =
      (∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.exists_bounded_homogeneous_reduction ^ i) +
      P.exists_bounded_homogeneous_reduction ^ ((M P : ℤ) + 1) * (((∑ Q ∈ T, semiring_polynomial Q) * u P - poly P) * P.exists_bounded_homogeneous_reduction ^ (-((M P : ℤ) + 1))) := by
    rw [mul_left_comm, ← zpow_add₀ (hP0 P), add_neg_cancel, zpow_zero, mul_one]
    show _ = poly P + _
    ring
  obtain ⟨-, hc⟩ := cl.finite_field_data_2 k F P P.exists_bounded_homogeneous_reduction _ _ 1 ((M P : ℤ) + 1) (c P) (hP1 P) hg (by omega) heq
  have hN' := Finset.mem_Icc.1 hN
  rw [hc N (Finset.mem_Ico.2 ⟨by exact_mod_cast hN'.1, by omega⟩)]
  simp [c]

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
