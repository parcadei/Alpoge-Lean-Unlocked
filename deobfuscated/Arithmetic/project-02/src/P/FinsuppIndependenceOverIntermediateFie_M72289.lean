import P.CommonFormallyEtaleHypersurfaceChart_M76733
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FieldPointFunctor

open Module IntermediateField
open scoped Classical

theorem finsupp_independence_over_intermediate_field : field_independence_condition_1 := by
  intro exists_map_of_projective_relations k F E _ _ _ _ _ _ _ j t ht
  have hC := exists_map_of_projective_relations.has_100
  letI : Algebra F E := (j : F →+* E).toAlgebra
  have : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq (fun c => (j.commutes c).symm)
  have filtered_interpolant : FiniteDimensional F E := by
    let L : IntermediateField k E := j.fieldRange
    have hL : L ≠ ⊥ := by
      intro hbot
      obtain ⟨x1, hx1, -⟩ := IsCurveFunctionField.group_scheme_of_fiber_conditions (k := k) (F := F)
      have hm : j x1 ∈ L := ⟨x1, rfl⟩
      rw [hbot] at hm
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hm
      have h1 : j x1 = j (algebraMap k F c) := by rw [j.commutes, hc]
      have h2 : x1 = algebraMap k F c := (RingHom.injective (j : F →+* E)) h1
      exact hx1 (h2 ▸ isAlgebraic_algebraMap c)
    obtain ⟨-, hfin⟩ := hC.integer_intermediate_condition k E L hL
    let e : F ≃ₐ[k] L := AlgEquiv.ofInjectiveField j
    letI : Algebra F L := ((e : F ≃+* L) : F →+* L).toAlgebra
    have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq (fun f => rfl)
    have : Module.Finite F L := Module.Finite.of_surjective (Algebra.linearMap F L) e.surjective
    exact Module.Finite.trans L E
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  have hA := hC.to_add_valuation_1
  have hK0 := hC.field_algebra_condition
  have int_109 := hC.algebraic_relation
  have hV := hC.field_extension_condition_31
  have exc_101 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have h_loc_22520 : ∀ c : k, t ≠ algebraMap k E c := fun c h => ht (h ▸ isAlgebraic_algebraMap c)
  have := hC.algebraic_field_condition_1 k F
  obtain ⟨P0, hP0⟩ := Infinite.exists_notMem_finset
    (((int_109 k E t exc_101).toFinset).image (fun Q : Place_1 k E => Q.rank_preserving_evaluation_bound F))
  have hreg : ∀ Q : Place_1 k E, Q.rank_preserving_evaluation_bound F = P0 → Q.finrank_le_sum_local_contributions 0 t := by
    intro Q hQ
    have h1 : Q.valuation_pow_degree_le_of_total_degree_le t = 0 := by
      by_contra h2
      exact hP0 (Finset.mem_image.2 ⟨Q, (Set.Finite.mem_toFinset _).2 h2, hQ⟩)
    exact Or.inr h1.symm.le
  obtain ⟨S0, hS0, hsum⟩ := hC.finite_coefficient_condition k F E P0
  have eva_108 : ∑ Q ∈ S0, Q.exists_integral_tuple_nonvanishing F ≠ 0 := by rw [hsum]; exact Module.finrank_pos.ne'
  obtain ⟨entry_condition, h_ne_zero_368⟩ := Finset.nonempty_of_sum_ne_zero eva_108
  have h_loc_23075 : entry_condition.rank_preserving_evaluation_bound F = P0 := (hS0 entry_condition).2 h_ne_zero_368
  set c := entry_condition.val t with h_arg_12545
  set t' := t - algebraMap k E c with h_arg_7996
  have h_ne_zero_978 : t' ≠ 0 := fun h => h_loc_22520 c (sub_eq_zero.1 h)
  have h_loc_24965 : ∀ c' : k, t' ≠ algebraMap k E c' := by
    intro c' h
    apply h_loc_22520 (c' + c)
    rw [map_add, ← h, sub_add_cancel]
  have h_loc_5190 : ∀ Q : Place_1 k E, Q.rank_preserving_evaluation_bound F = P0 → Q.finrank_le_sum_local_contributions 0 t' :=
    fun Q hQ => Q.local_bound_sub hM hA (hreg Q hQ) (Q.constant_regular_at_place hK0 c)
  have h_loc_471 : entry_condition.finrank_le_sum_local_contributions 1 t' := entry_condition.sub_residue_mem_next hV (hreg entry_condition h_loc_23075)
  set x := Algebra.norm F t' with h_arg_1444
  have hx0 : x ≠ 0 := Algebra.norm_ne_zero_iff.2 h_ne_zero_978
  choose S hS h_loc_11950 using fun P : Place_1 k F => hC.valuation_norm_eq_sum k F E P t' h_ne_zero_978
  have hpos : 1 ≤ P0.valuation_pow_degree_le_of_total_degree_le x := by
    rw [h_loc_11950 P0]
    have hnn : ∀ Q ∈ S P0, 0 ≤ Q.valuation_pow_degree_le_of_total_degree_le t' :=
      fun Q hQ => (Q.filtration_iff_le_valuation h_ne_zero_978).1 (h_loc_5190 Q ((hS P0 Q).2 hQ))
    have h_mem_606 : entry_condition ∈ S P0 := (hS P0 entry_condition).1 h_loc_23075
    calc (1 : ℤ) ≤ entry_condition.valuation_pow_degree_le_of_total_degree_le t' := (entry_condition.filtration_iff_le_valuation h_ne_zero_978).1 h_loc_471
      _ ≤ ∑ Q ∈ S P0, Q.valuation_pow_degree_le_of_total_degree_le t' := Finset.single_le_sum hnn h_mem_606
  have h_loc_756 : ∀ c' : k, x ≠ algebraMap k F c' := by
    intro c' h
    by_cases hc' : c' = 0
    · exact hx0 (by rw [h, hc', map_zero])
    · have h1 := hK0 k F P0 c' hc'
      rw [← h] at h1
      omega
  obtain ⟨D, hD⟩ := hC.continuous_polynomial_eq k F x h_loc_756
  refine ⟨⟨x, D, hD⟩, ?_⟩
  show finrank k⟮x⟯ F ≤ finrank k⟮t⟯ E
  obtain ⟨-, hpx⟩ := hC.divisor_degree_1 k F x h_loc_756
  obtain ⟨-, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := hC.divisor_degree_1 k E t' h_loc_24965
  have hadj : (k⟮t'⟯ : IntermediateField k E) = k⟮t⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ c)
    · rw [adjoin_simple_le_iff]
      have h1 := add_mem (mem_adjoin_simple_self k t') (IntermediateField.algebraMap_mem k⟮t'⟯ c)
      rwa [h_arg_7996, sub_add_cancel] at h1
  have key : (hol_100 k x).divisor_degree_1 ≤ (hol_100 k t').divisor_degree_1 := by
    simp only [CartierDivisor.divisor_degree_1, Finsupp.sum]
    have rational_function_derivation_identity : ∑ P ∈ (hol_100 k x).support, max 0 (-(hol_100 k x P)) ≤
        ∑ P ∈ (hol_100 k x).support, ∑ Q ∈ S P, max 0 (-Q.valuation_pow_degree_le_of_total_degree_le t') := by
      apply Finset.sum_le_sum
      intro P _
      rw [holomorphic_order_eq_valuation_exponent int_109 hx0 P, h_loc_11950 P]
      apply max_le
      · exact Finset.sum_nonneg (fun Q _ => le_max_left _ _)
      · rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum (fun Q _ => le_max_right _ _)
    have hdisj : ((hol_100 k x).support : Set (Place_1 k F)).PairwiseDisjoint S := by
      intro P _ P' _ eva_108
      rw [Function.onFun, Finset.disjoint_left]
      intro Q hQ hQ'
      exact eva_108 (((hS P Q).2 hQ).symm.trans ((hS P' Q).2 hQ'))
    rw [← Finset.sum_biUnion hdisj] at rational_function_derivation_identity
    refine rational_function_derivation_identity.trans ?_
    have h_loc_2669 := Finset.sum_filter_of_ne (s := (hol_100 k x).support.biUnion S)
      (f := fun Q => max 0 (-Q.valuation_pow_degree_le_of_total_degree_le t')) (p := fun Q => Q ∈ (hol_100 k t').support) (by
        intro Q _ hQ
        rw [Finsupp.mem_support_iff, holomorphic_order_eq_valuation_exponent int_109 h_ne_zero_978 Q]
        intro h0
        rw [h0] at hQ
        simp at hQ)
    rw [← h_loc_2669]
    calc _ ≤ ∑ Q ∈ (hol_100 k t').support, max 0 (-Q.valuation_pow_degree_le_of_total_degree_le t') :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ => (Finset.mem_filter.1 hQ).2)
            (fun Q _ _ => le_max_left _ _)
      _ = ∑ Q ∈ (hol_100 k t').support, max 0 (-(hol_100 k t' Q)) :=
          Finset.sum_congr rfl (fun Q _ => by rw [holomorphic_order_eq_valuation_exponent int_109 h_ne_zero_978 Q])
  rw [← hadj]
  have h := key
  rw [hpx, exists_ad_nilpotent_eigenvector_of_row_pairings] at h
  exact_mod_cast h

end w_arith.IntermediateFieldIndependence_2.FieldPointFunctor
