import P.DisjointAverageNormDistBounds_M26994
import P.ExistsFiniteFiberOffExceptionalSet_M85140

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

open scoped Classical NNReal

theorem valuation_independence_criterion_3 : valuation_independence_of_coordinate_frame := by
  intro GradedFractionGenerators K L Ω F _ _ _ _ _ _ t ht X b S M hP s G E hs hG
  have cl := GradedFractionGenerators.has_100
  have hM := K.fill L Ω F t ht X b S M hP
  choose pt exists_ad_nilpotent_eigenvector_of_row_pairings using hM.exists_strip_exp_power
  have v1 : ∀ β ∈ S.filtration_data_of_injective_cast, M.v β.1 ((s β.1)⁻¹ • G β) = 1 := fun β hβ => by
    rw [hM.toCompatibleValuationReductions.valuation_smul, (hG β hβ).2.1, map_inv₀, inv_mul_cancel₀ (by simpa using hs _)]
  have period_function_space : ∀ β ∈ S.filtration_data_of_injective_cast, G β ≠ 0 := fun β hβ h => by simpa [h] using v1 β hβ
  obtain ⟨D, hD⟩ : ∃ D : CartierDivisor Ω F, ∀ x, D x = if M.sp x ∈ S.filtration_data_of_injective_cast then x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x)) else
      if x = pt (M.sp x) then E (M.sp x).1 (M.sp x).2 else 0 := by
    refine ⟨_, CartierDivisor.divisor_of_function_apply _ (((S.filtration_data_of_injective_cast.finite_toSet.biUnion fun β hβ => cl.algebraic_relation Ω F _ (period_function_space β hβ)).union
      ((Finset.univ.sigma fun i => (E i).support).finite_toSet.image pt)).subset fun x hx => ?_)⟩
    rw [Function.mem_support] at hx
    split_ifs at hx with c1 c2
    exacts [Or.inl (Set.mem_biUnion (Finset.mem_coe.2 c1) hx), Or.inr ⟨M.sp x, by simpa using hx, c2.symm⟩,
      (hx rfl).elim]
  have indexed_polynomial_row_prime_matrix_condition : ∀ β ∈ S.filtration_data_of_injective_cast, ∀ x, M.Over x β → D x = x.valuation_pow_degree_le_of_total_degree_le (G β) := fun β hβ x hx => by
    rcases hx with h | h <;> rw [hD, h]
    exacts [if_pos hβ, by rw [if_pos (S.adjoint_mem_iff.2 hβ), (hG β hβ).1]]
  have analytic_reduction_of_algebraic_bounds : ∀ β ∉ S.filtration_data_of_injective_cast, M.exi_113 β D = E β.1 β.2 := fun β hβ => by
    have exists_invariant_of_bounded_degree : ∀ x, M.Over x β → M.sp x = β := fun x h => h.elim id fun h => h.trans (S.not_mem_iff_fixed.1 hβ)
    have := M.divisor_fiber_sum_decomposition D β
    rw [if_neg hβ, add_zero, finsum_eq_single (fun x => ∑ᶠ _ : M.Over x β, D x) (pt β) fun x hx =>
      finsum_eq_if.trans (ite_eq_right_iff.2 fun h => by rw [hD, exists_invariant_of_bounded_degree x h, if_neg hβ, if_neg hx]),
      finsum_eq_if, if_pos (exists_ad_nilpotent_eigenvector_of_row_pairings β), hD, exists_invariant_of_bounded_degree _ (exists_ad_nilpotent_eigenvector_of_row_pairings β), if_neg hβ,
      if_pos rfl] at this
    exact this.symm
  refine ⟨D, ?_, indexed_polynomial_row_prime_matrix_condition, fun x h h' => by rw [hD, if_neg h, h', ite_self], fun a ha wed_100 => ?_⟩
  · have sub : S.filtration_data_of_injective_cast ⊆ S.filtration_data_of_injective_cast ∪ (D.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support) :=
      Finset.subset_union_left
    rw [M.degree_eq_sum_fibers D _ fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hx)), S.sum_degrees_eq_sum_sigma E
      (S.filtration_data_of_injective_cast ∪ (D.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support)) fun i P h => by simp [h],
      ← Finset.sum_sdiff sub, ← Finset.sum_sdiff sub,
      Finset.sum_congr rfl fun β h => analytic_reduction_of_algebraic_bounds β (Finset.mem_sdiff.1 h).2, add_right_inj]
    have : ∑ β ∈ S.filtration_data_of_injective_cast, (M.exi_113 β D + M.exi_113 (S.adj_100 β) D) = ∑ β ∈ S.filtration_data_of_injective_cast, (E β.1 β.2 + E (S.adj_100 β).1 (S.adj_100 β).2) :=
      Finset.sum_congr rfl fun β hβ => by
        have hβ' := S.adjoint_mem_iff.2 hβ
        have e1 := M.divisor_fiber_sum_decomposition D β
        have e2 := hM.slope β (G β) _ _ (v1 β hβ) ((hG β hβ).1 ▸ v1 _ hβ')
        rw [if_pos hβ] at e1 e2
        rw [← e1, finsum_congr fun x => finsum_congr (indexed_polynomial_row_prime_matrix_condition β hβ x), e2, ← (hG β hβ).2.2, ← (hG _ hβ').2.2, AnalyticLocalSection.disjoint_average_norm_dist_bounds,
          AnalyticLocalSection.disjoint_average_norm_dist_bounds, (hG β hβ).1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, S.sum_marked_fiber_reindex fun β => M.exi_113 β D,
      S.sum_marked_fiber_reindex fun β => E β.1 β.2] at this
    omega
  · rw [cl.algebraic_extension_condition_1] at ha
    have red : ∀ β ∈ S.filtration_data_of_injective_cast, M.v β.1 (a * G β) ≤ 1 ∧
        M.red β.1 (a * G β) = M.red β.1 (s β.1 • a) * M.disjoint_average_norm_dist_bounds s G β := fun β hβ => by
      rw [show a * G β = (s β.1 • a) * ((s β.1)⁻¹ • G β) by rw [smul_mul_smul_comm, mul_inv_cancel₀ (hs _), one_smul]]
      exact ⟨hM.toCompatibleValuationReductions.valuation_mul_le_one_1 (wed_100 _) (v1 β hβ).le, hM.reduce_prime_pow_mul _ _ _ (wed_100 _) (v1 β hβ).le⟩
    have mem : ∀ β ∈ S.filtration_data_of_injective_cast, a * G β ∈ M.Pol_101 β := fun β hβ =>
      ⟨fun x hx => by simpa using x.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (ha x) (Or.inr (indexed_polynomial_row_prime_matrix_condition β hβ x hx).le), (red β hβ).1,
        (hG β hβ).1 ▸ (red _ (S.adjoint_mem_iff.2 hβ)).1⟩
    refine ⟨fun i => (cl.algebraic_extension_condition_1 _ _ _ _).2 fun P => (eq_or_ne _ 0).imp_right fun h0 => ?_, fun β hβ => ?_⟩
    · by_cases hβ : (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast
      · have exi_122 : M.disjoint_average_norm_dist_bounds s G ⟨i, P⟩ ≠ 0 := (hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero (v1 _ hβ).le).1 (v1 _ hβ)
        have := (hM.value _ _ (mem _ hβ)).1
        rw [(red _ hβ).2, Place_1.filtration_iff_le_valuation _ (mul_ne_zero h0 exi_122), cl.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ h0 exi_122, (hG _ hβ).2.2] at this
        exact neg_le_iff_add_nonneg.2 this
      · have u1 := (hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero (wed_100 i)).2 h0
        have a0 : a ≠ 0 := fun h => by simp [h] at u1
        have e1 := hM.slope ⟨i, P⟩ a _ (s i) u1 (by rwa [S.not_mem_iff_fixed.1 hβ])
        have e2 := M.divisor_fiber_sum_decomposition (hol_100 Ω a) ⟨i, P⟩
        simp only [if_neg hβ, add_zero, holomorphic_order_eq_valuation_exponent cl.algebraic_relation a0] at e1 e2
        have spe_100 : M.exi_113 ⟨i, P⟩ (hol_100 Ω a + D) = M.exi_113 ⟨i, P⟩ (hol_100 Ω a) + M.exi_113 ⟨i, P⟩ D :=
          Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp
        rw [neg_le_iff_add_nonneg, ← e1, e2, ← analytic_reduction_of_algebraic_bounds _ hβ, ← spe_100]
        refine Finset.sum_nonneg fun x _ => ?_
        have := (x.filtration_iff_le_valuation a0).1 (ha x)
        simp only [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent cl.algebraic_relation a0]
        split_ifs <;> omega
    · rw [one_mul, ← (red β hβ).2, ← (red _ (S.adjoint_mem_iff.2 hβ)).2, (hG β hβ).1]
      exact hM.reduction_val_transport b.2.1 (mem β hβ)

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem
