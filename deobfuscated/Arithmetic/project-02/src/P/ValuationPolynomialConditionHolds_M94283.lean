import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem valuation_polynomial_condition_holds : resultant_valuation_bound := by
  intro cl k F _ _ _ _ X
  have hM := cl.intermediate_field_polynomial_condition_holds_6
  have hA := cl.to_add_valuation_1
  have hloc : ∀ (P : Place_1 k F) n f, f ∈ exists_column_choice_for_det_product P n ↔ P.finrank_le_sum_local_contributions n f := by
    intro P n f
    refine ⟨fun hf => ?_, fun hf => Submodule.subset_span hf⟩
    induction hf using Submodule.span_induction with
    | mem f hf => exact hf
    | zero => exact P.local_contribution_bound_zero n
    | add f g _ _ hf hg => exact hA k F P n f g hf hg
    | smul c f _ hf =>
      rw [Algebra.smul_def]
      simpa using P.place_bound_const_mul hM (P.constant_regular_at_place cl.field_algebra_condition c) hf
  refine ⟨hloc, fun E => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext f
    rw [cl.algebraic_extension_condition_1, Submodule.mem_iInf]
    exact forall_congr' fun P => (hloc P _ f).symm
  · intro E' f hf f' hf'
    rw [cl.algebraic_extension_condition_1] at hf hf' ⊢
    intro P
    rw [Finsupp.add_apply, neg_add]
    exact P.place_bound_const_mul hM (hf P) (hf' P)
  · intro f
    by_cases hf : f = 0
    · simp [hf, Place_1.finrank_le_sum_local_contributions]
    · refine ((cl.algebraic_relation k F f hf).union E.support.finite_toSet).subset ?_
      intro P hP
      simp only [Set.mem_setOf_eq] at hP
      by_contra eva_108
      simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
        not_not] at eva_108
      obtain ⟨h1, h2⟩ := eva_108
      exact hP (Or.inr (by omega))
  · intro hg
    have rr := cl.chart_compatibility k F X E
    have hpos : 0 < finrank k (galois_double_theta_translate k E) := by omega
    have eva_108 : galois_double_theta_translate k E ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨f, hf, eq_zero_of_rat_mul_integral⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eva_108
    exact ⟨f, hf, eq_zero_of_rat_mul_integral⟩
  · intro hg P
    have nb := cl.finsupp_condition k F E P hg
    have : FiniteDimensional k (galois_double_theta_translate k (E - Finsupp.single P 1)) := cl.field_algebra_condition_18 k F _
    have hnot : ¬ galois_double_theta_translate k E ≤ galois_double_theta_translate k (E - Finsupp.single P 1) := fun hle => by
      have := Submodule.finrank_mono hle
      omega
    obtain ⟨f, hf, hf'⟩ := SetLike.not_le_iff_exists.1 hnot
    have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
    refine ⟨f, hf, eq_zero_of_rat_mul_integral, ?_⟩
    rw [cl.algebraic_extension_condition_1] at hf hf'
    obtain ⟨Q, hQ⟩ := not_forall.1 hf'
    have hQP : Q = P := by
      by_contra eva_108
      apply hQ
      simpa [Finsupp.single_apply, Ne.symm eva_108] using hf Q
    subst hQP
    have h1 := (Q.filtration_iff_le_valuation eq_zero_of_rat_mul_integral).1 (hf Q)
    have h2 : ¬ (-((E - Finsupp.single Q 1 : CartierDivisor k F) Q) ≤ Q.valuation_pow_degree_le_of_total_degree_le f) := fun h => hQ (Or.inr h)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
    omega
  · intro f hf eq_zero_of_rat_mul_integral T
    have height_ratio_le := cl.algebra_condition_12 k F f eq_zero_of_rat_mul_integral
    rw [cl.algebraic_extension_condition_1] at hf
    have hnn : ∀ P, 0 ≤ (hol_100 k f + E) P := fun P => by
      rw [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent cl.algebraic_relation eq_zero_of_rat_mul_integral]
      have := (P.filtration_iff_le_valuation eq_zero_of_rat_mul_integral).1 (hf P)
      omega
    have hsum : ∑ P ∈ T, (P.valuation_pow_degree_le_of_total_degree_le f + E P) = ∑ P ∈ T, (hol_100 k f + E) P := Finset.sum_congr rfl fun P _ => by
      rw [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent cl.algebraic_relation eq_zero_of_rat_mul_integral]
    have exists_weighted_homogeneous_monic_relation : E.finrank_adjoin_le_card_of_galois_labels = (hol_100 k f + E).finrank_adjoin_le_card_of_galois_labels := by rw [support_partial_degree_add, height_ratio_le, zero_add]
    rw [hsum, exists_weighted_homogeneous_monic_relation]
    calc ∑ P ∈ T, (hol_100 k f + E) P = ∑ P ∈ T.filter (· ∈ (hol_100 k f + E).support), (hol_100 k f + E) P := by
          rw [Finset.sum_filter_of_ne]
          intro P _ h
          exact Finsupp.mem_support_iff.2 h
      _ ≤ ∑ P ∈ (hol_100 k f + E).support, (hol_100 k f + E) P :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => (Finset.mem_filter.1 hP).2) (fun P _ _ => hnn P)
      _ = (hol_100 k f + E).finrank_adjoin_le_card_of_galois_labels := rfl
  · intro hg P h
    have hb : X.R 1 (-E) = ⊥ := cl.field_algebra_compatibility k F (1 • X.K + -E) (by
      rw [support_partial_degree_add, galois_rank_mul, one_mul, neg_label_value, cl.algebraic_extension_condition_2 k F X]
      omega)
    have h_loc_16134 := (cl.dual_intermediate_field_bound k F X E {P} fun _ => h).2 (by
      intro q hq
      rw [hb, Submodule.mem_bot] at hq
      subst hq
      simp [Frame.exists_residue_specialization, Place_1.exists_nonzero_coeff_expansion, Place_1.valuation_eq_exp_neg_order])
    obtain ⟨f, h1, h2⟩ := h_loc_16134
    exact ⟨f, h1 P (Finset.mem_singleton_self P), fun P' hP' => h2 P' (by simpa using hP')⟩

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
