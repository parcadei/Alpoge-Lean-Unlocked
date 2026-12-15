import P.LieWordBoundOfInjectiveSumElim_M54676

namespace w_arith.IntermediateFieldIndependence_2.Height.FinsuppSubmodule_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
theorem weight_single_1 (P : Place_1 k F) (n : ℤ) : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P n) = n := by
  simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum_single_index]

theorem local_order_mul_nonneg (hC : Bou_101) {E : CartierDivisor k F} {f g : F} {P : Place_1 k F} (hf : f ∈ galois_double_theta_translate k E)
    (hg : P.valuation_pow_degree_le_of_total_degree_le g = E P) : P.finrank_le_sum_local_contributions 0 (f * g) := by
  have h1 := (hC.algebraic_extension_condition_1 k F E f).mp hf P
  have h2 : P.finrank_le_sum_local_contributions (E P) g := Or.inr hg.ge
  have := P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h1 h2
  rwa [neg_add_cancel] at this

theorem exists_exact_ideal_order (hC : Bou_101) (E : CartierDivisor k F) (hg : prime_matrix_condition_of_siegel_geometry k F = 0) (hE : E.finrank_adjoin_le_card_of_galois_labels = 0) :
    ∃ s ∈ galois_double_theta_translate k E, s ≠ 0 ∧ ∀ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le s = -E P := by
  have h1 := hC.field_algebra_condition_16 k F E (by rw [hg, hE]; norm_num)
  rw [hg, hE] at h1
  have eva_108 : galois_double_theta_translate k E ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    norm_num at h1
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eva_108
  refine ⟨s, hs, hs0, fun P => ?_⟩
  have hP := hC.field_algebra_compatibility k F (E - Finsupp.single P 1) (by rw [CartierDivisor.total_degree_aeval_le_of_affine_1, hE, weight_single_1]; norm_num)
  have hsP : s ∉ galois_double_theta_translate k (E - Finsupp.single P 1) := by rw [hP]; simpa using hs0
  rw [hC.algebraic_extension_condition_1] at hs hsP
  push Not at hsP
  obtain ⟨Q, hQ⟩ := hsP
  by_cases hQP : Q = P
  · subst hQP
    have a := (Q.filtration_iff_le_valuation hs0).mp (hs Q)
    have b : ¬ (-(E Q - 1) ≤ Q.valuation_pow_degree_le_of_total_degree_le s) := fun h => hQ ((Q.filtration_iff_le_valuation hs0).mpr (by simpa using h))
    omega
  · exact absurd (by simpa [Finsupp.single_apply, Ne.symm hQP] using hs Q) hQ

theorem exists_prescribed_valuation (hC : Bou_101) (E B : CartierDivisor k F) (hB : ∀ P ∈ B.support, B P = 1)
    (exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) ≤ (E - B).finrank_adjoin_le_card_of_galois_labels + 1) (P : Place_1 k F) (hP : P ∈ B.support) :
    ∃ f ∈ galois_double_theta_translate k E, f ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le f = -E P ∧ ∀ Q ∈ B.support, Q ≠ P → Q.finrank_le_sum_local_contributions (-(E Q) + 1) f := by
  have hnb := hC.finsupp_condition k F (E - B + Finsupp.single P 1) P (by rw [CartierDivisor.support_partial_degree_add, weight_single_1]; exact exists_weighted_homogeneous_monic_relation)
  rw [add_sub_cancel_right] at hnb
  have hle : galois_double_theta_translate k (E - B) ≤ galois_double_theta_translate k (E - B + Finsupp.single P 1) :=
    theta_translate_mono hC.algebraic_extension_condition_1 (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one))
  have hlt : galois_double_theta_translate k (E - B) < galois_double_theta_translate k (E - B + Finsupp.single P 1) :=
    lt_of_le_of_ne hle fun h => by rw [h] at hnb; omega
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt hlt
  have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
  have h_le_5717 := hB P hP
  have hB0 : ∀ Q, 0 ≤ B Q := fun Q => by
    by_cases hQ : Q ∈ B.support
    · rw [hB Q hQ]; norm_num
    · rw [Finsupp.notMem_support_iff.mp hQ]
  rw [hC.algebraic_extension_condition_1] at hf hf'
  push Not at hf'
  obtain ⟨entry_condition, h_ne_zero_368⟩ := hf'
  have h_loc_1338 : entry_condition = P := by
    by_contra eva_108
    exact h_ne_zero_368 (by simpa [Finsupp.single_apply, Ne.symm eva_108] using hf entry_condition)
  subst h_loc_1338
  have a := (entry_condition.filtration_iff_le_valuation eq_zero_of_rat_mul_integral).mp (hf entry_condition)
  have b : ¬ (-(E entry_condition - B entry_condition) ≤ entry_condition.valuation_pow_degree_le_of_total_degree_le f) := fun h => h_ne_zero_368 ((entry_condition.filtration_iff_le_valuation eq_zero_of_rat_mul_integral).mpr (by simpa using h))
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same, h_le_5717] at a b
  refine ⟨f, ?_, eq_zero_of_rat_mul_integral, by omega, fun Q hQ hQP => ?_⟩
  · rw [hC.algebraic_extension_condition_1]
    intro Q
    refine Q.place_order_antitone ?_ (hf Q)
    by_cases hQP : Q = entry_condition
    · subst hQP; simp [h_le_5717]
    · simp [Ne.symm hQP, hB0 Q]
  · have h := hf Q
    simp [Ne.symm hQP, hB Q hQ] at h
    exact Q.place_order_antitone (by omega) h

theorem place_val_zero (hC : Bou_101) (P : Place_1 k F) : P.val (0 : F) = 0 := by
  simpa using P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (0 : k)

theorem local_order_prescription (hC : Bou_101) (E B : CartierDivisor k F) (hB : ∀ P ∈ B.support, B P = 1)
    (exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) ≤ (E - B).finrank_adjoin_le_card_of_galois_labels + 1) (g : Place_1 k F → F)
    (hg : ∀ P ∈ B.support, g P ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (g P) = E P) (c : Place_1 k F → k) :
    ∃ f ∈ galois_double_theta_translate k E, ∀ P ∈ B.support, P.finrank_le_sum_local_contributions 0 (f * g P) ∧ P.val (f * g P) = c P := by
  have hb : ∀ P ∈ B.support, ∃ f ∈ galois_double_theta_translate k E, f ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le f = -E P ∧
      ∀ Q ∈ B.support, Q ≠ P → Q.finrank_le_sum_local_contributions (-(E Q) + 1) f := fun P hP => exists_prescribed_valuation hC E B hB exists_weighted_homogeneous_monic_relation P hP
  choose! e he using hb
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  have hA := hC.to_add_valuation_1
  have hunit : ∀ P ∈ B.support, P.valuation_pow_degree_le_of_total_degree_le (e P * g P) = 0 := fun P hP => by
    rw [hM k F P _ _ (he P hP).2.1 (hg P hP).1, (he P hP).2.2.1, (hg P hP).2]; ring
  have house_zero_2 : ∀ P ∈ B.support, ∀ Q ∈ B.support, Q ≠ P → Q.finrank_le_sum_local_contributions 1 (e P * g Q) := fun P hP Q hQ hQP => by
    have := Q.place_bound_const_mul hM ((he P hP).2.2.2 Q hQ hQP) (Or.inr (hg Q hQ).2.ge : Q.finrank_le_sum_local_contributions (E Q) (g Q))
    exact Q.place_order_antitone (by omega) this
  set a : Place_1 k F → k := fun P => P.val (e P * g P) with h_arg_1638
  have ha : ∀ P ∈ B.support, a P ≠ 0 := fun P hP => by
    have h0 : e P * g P ≠ 0 := mul_ne_zero (he P hP).2.1 (hg P hP).1
    exact (P.value_ne_zero_iff_order_eq_zero hC h0 (Or.inr (hunit P hP).ge)).mpr (hunit P hP)
  refine ⟨∑ P ∈ B.support, (c P * (a P)⁻¹) • e P,
    Submodule.sum_mem _ fun P hP => Submodule.smul_mem _ _ (he P hP).1, fun Q hQ => ?_⟩
  have key : Q.finrank_le_sum_local_contributions 1 ((∑ P ∈ B.support, (c P * (a P)⁻¹) • e P) * g Q - algebraMap k F (c Q)) := by
    have hsplit : (∑ P ∈ B.support, (c P * (a P)⁻¹) • e P) * g Q - algebraMap k F (c Q) =
        (∑ P ∈ B.support.erase Q, algebraMap k F (c P * (a P)⁻¹) * (e P * g Q)) +
          algebraMap k F (c Q * (a Q)⁻¹) * (e Q * g Q - algebraMap k F (a Q)) := by
      rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ hQ]
      have hc : algebraMap k F (c Q) = algebraMap k F (c Q * (a Q)⁻¹) * algebraMap k F (a Q) := by
        rw [← map_mul, inv_mul_cancel_right₀ (ha Q hQ)]
      rw [hc]
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [hsplit]
    refine hA k F Q 1 _ _ (Q.local_bound_sum hA _ 1 _ fun P hP => ?_) ?_
    · obtain ⟨hPQ, hP'⟩ := Finset.mem_erase.mp hP
      simpa using Q.place_bound_const_mul hM (Q.constant_regular_at_place hC.field_algebra_condition (c P * (a P)⁻¹)) (house_zero_2 P hP' Q hQ (Ne.symm hPQ))
    · simpa using Q.place_bound_const_mul hM (Q.constant_regular_at_place hC.field_algebra_condition (c Q * (a Q)⁻¹))
        (Q.vanishing_order_sub_value hC (Or.inr (hunit Q hQ).ge))
  refine ⟨?_, Q.transfer_of_surjective_reindexing hM hA hC.field_algebra_condition hC.field_extension_condition_31 key⟩
  have h2 := hA k F Q 0 _ _ (Q.place_order_antitone (by norm_num) key) (Q.constant_regular_at_place hC.field_algebra_condition (c Q))
  rwa [sub_add_cancel] at h2

end w_arith.IntermediateFieldIndependence_2.Height.FinsuppSubmodule_2
