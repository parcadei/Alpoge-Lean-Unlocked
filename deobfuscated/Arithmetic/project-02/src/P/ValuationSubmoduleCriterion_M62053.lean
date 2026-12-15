import P.DisjointAverageNormDistBounds_M26994
import P.ExistsFiniteFiberOffExceptionalSet_M85140

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

open Module
open scoped Classical NNReal

theorem valuation_submodule_criterion_2 : valuative_reduction_condition := by
  intro GradedFractionGenerators K admissible_polynomial_family_estimate pow_100 bounded_relation_complexity_of_section_coordinate L Ω F _ _ _ _ _ _ t ht X b S M hP s G T Z y hs hG hT hg hn hy
  have cl := GradedFractionGenerators.has_100
  have exi_122 : ∀ β ∈ S.filtration_data_of_injective_cast, M.disjoint_average_norm_dist_bounds s G β ≠ 0 := fun β hβ => by
    have : M.v β.1 ((s β.1)⁻¹ • G β) = 1 := by
      rw [hP.toCompatibleValuationReductions.valuation_smul, (hG β hβ).2, map_inv₀, inv_mul_cancel₀ (by simpa using hs _)]
    exact (hP.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero this.le).1 this
  have ex : ∀ i, ∃ E : CartierDivisor L (S.K i), (∀ P, ⟨i, P⟩ ∈ S.filtration_data_of_injective_cast → E P = P.valuation_pow_degree_le_of_total_degree_le (M.disjoint_average_norm_dist_bounds s G ⟨i, P⟩)) ∧
      (∀ P, ⟨i, P⟩ ∉ S.filtration_data_of_injective_cast → (i ∈ T ∨ ⟨i, P⟩ ∈ Z → E P = 0) ∧ P.finrank_le_sum_local_contributions (-E P) (y i)) ∧
      (i ∉ T → S.d i < E.finrank_adjoin_le_card_of_galois_labels) := fun i => by
    obtain ⟨E, hE⟩ : ∃ E : CartierDivisor L (S.K i), ∀ P, E P =
        if ⟨i, P⟩ ∈ S.filtration_data_of_injective_cast then P.valuation_pow_degree_le_of_total_degree_le (M.disjoint_average_norm_dist_bounds s G ⟨i, P⟩) else max 0 (-P.valuation_pow_degree_le_of_total_degree_le (y i)) := by
      have fin : {P : Place_1 L (S.K i) | P.valuation_pow_degree_le_of_total_degree_le (y i) ≠ 0}.Finite := by
        by_cases h : y i = 0
        · simp [h, Place_1.valuation_eq_exp_neg_order]
        · exact cl.algebraic_relation _ _ _ h
      refine ⟨_, CartierDivisor.divisor_of_function_apply _ ((fin.union (S.filtration_data_of_injective_cast.finite_toSet.preimage
        (sigma_mk_injective (β := fun i => Place_1 L (S.K i)) (i := i)).injOn)).subset fun P hP => ?_)⟩
      rw [Function.mem_support] at hP
      split_ifs at hP with c
      exacts [Or.inr c, Or.inl fun h => hP (by simp [h])]
    have z : ∀ P, ⟨i, P⟩ ∉ S.filtration_data_of_injective_cast → i ∈ T ∨ ⟨i, P⟩ ∈ Z → E P = 0 := fun P h h' => by
      rw [hE, if_neg h]
      rcases hy _ h h' with c | c
      · simp [show y i = 0 from c, Place_1.valuation_eq_exp_neg_order]
      · exact max_eq_left (neg_nonpos.2 c)
    by_cases hi : i ∈ T
    · refine ⟨E, fun P h => by rw [hE, if_pos h], fun P h => ⟨z P h, Or.inr ?_⟩, fun h => absurd hi h⟩
      rw [hE, if_neg h]
      omega
    obtain ⟨Q, hQ, hQ'⟩ := (S.unmarked_fiber_infinite cl.algebraic_field_condition_1 i).exists_notMem_finite
      (Z.finite_toSet.preimage (sigma_mk_injective (β := fun i => Place_1 L (S.K i)) (i := i)).injOn)
    refine ⟨E + Finsupp.single Q (|S.d i - E.finrank_adjoin_le_card_of_galois_labels| + 1), fun P h => ?_, fun P h => ⟨fun h' => ?_, Or.inr ?_⟩,
      fun _ => ?_⟩
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun c : P = Q => hQ (c ▸ h), hE, if_pos h, add_zero]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun c : P = Q => hQ' (c ▸ h'.resolve_left hi), z P h h', add_zero]
    · have := abs_nonneg (S.d i - E.finrank_adjoin_le_card_of_galois_labels)
      rw [Finsupp.add_apply, hE, if_neg h, Finsupp.single_apply]
      split_ifs <;> omega
    · have := le_abs_self (S.d i - E.finrank_adjoin_le_card_of_galois_labels)
      rw [CartierDivisor.support_partial_degree_add, CartierDivisor.finrank_adjoin_le_card_of_galois_labels.eq_1 (Finsupp.single _ _), Finsupp.sum_single_index rfl]
      omega
  choose E decode_assignment E2 indexed_polynomial_row using ex
  obtain ⟨D, d1, d2, d3, analytic_complexity_bound⟩ := bounded_relation_complexity_of_section_coordinate L Ω F t ht X b S M hP s G E hs fun β hβ =>
    ⟨(hG β hβ).1, (hG β hβ).2, (decode_assignment _ _ hβ).symm⟩
  have e1 := admissible_polynomial_family_estimate L S 1 E (M.disjoint_average_norm_dist_bounds s G) T (one_mul 1) (fun β hβ => ⟨exi_122 β hβ, (decode_assignment _ _ hβ).symm⟩) hT (fun i hi => by
    convert hg i hi
    rw [CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum_of_support_subset _ (s := S.filtration_data_of_injective_cast.preimage (Sigma.mk i) sigma_mk_injective.injOn)
      (fun P h => Finset.mem_preimage.2 (by_contra fun c => Finsupp.mem_support_iff.1 h ((E2 i P c).1 (Or.inl hi))))
      _ (by simp), Finset.sum_congr rfl fun P h => decode_assignment i P (Finset.mem_preimage.1 h),
      Finset.sum_preimage' (Sigma.mk i) _ _ fun β : S.monodromy_comparison_condition => β.2.valuation_pow_degree_le_of_total_degree_le (M.disjoint_average_norm_dist_bounds s G β)]
    congr 1
    ext β
    simp [Set.range_sigmaMk]) indexed_polynomial_row
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← d1, K.degree L Ω F t ht X b S M hP] at e1
  have e2 := cl.chart_compatibility Ω F X D
  have cont_diff_at_smul_fderiv_apply : ∀ (q : F) i, q * algebraMap Ω F (s i) = s i • q := fun q i => by rw [mul_comm, Algebra.smul_def]
  have fin : Module.Finite L (Submodule.span L (S.ReciprocalAffineCharts 1 E (M.disjoint_average_norm_dist_bounds s G))) := by
    have : Module.Finite L (Submodule.pi Set.univ fun i => galois_double_theta_translate L (E i)) :=
      Module.Finite.iff_fg.2 (Submodule.fg_pi fun i => Module.Finite.iff_fg.1 (cl.field_algebra_condition_18 _ _ _))
    exact Submodule.finiteDimensional_of_le (S₂ := Submodule.pi Set.univ fun i => galois_double_theta_translate L (E i))
      (Submodule.span_le.2 fun q hq i _ => hq.1 i)
  obtain ⟨a, ha, h⟩ := (pow_100 L Ω F t ht X b S M hP (fun i => algebraMap Ω F (s i)) (galois_double_theta_translate Ω D) _
    (fun h => hs S.pos.some (by simpa using congrFun h _)) (cl.field_algebra_condition_18 _ _ _) fin fun q hq wed_100 => by
      simp only [cont_diff_at_smul_fderiv_apply] at wed_100 ⊢
      exact Submodule.subset_span (analytic_complexity_bound q hq wed_100)).2 (by omega) y (Submodule.subset_span
    ⟨fun i => (cl.algebraic_extension_condition_1 _ _ _ _).2 fun P => by
      by_cases c : (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast
      · refine (eq_or_ne _ 0).imp_right fun h0 => ?_
        have := (hn _ c).1
        rw [Place_1.filtration_iff_le_valuation _ (mul_ne_zero h0 (exi_122 _ c)), cl.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ h0 (exi_122 _ c)] at this
        rwa [decode_assignment i P c, neg_le_iff_add_nonneg]
      · exact (E2 i P c).2, fun β hβ => by rw [one_mul, (hn β hβ).2]⟩)
  rw [cl.algebraic_extension_condition_1] at ha
  refine ⟨a, by simpa only [cont_diff_at_smul_fderiv_apply] using h, fun β hβ x hx => ?_, fun β hβ h' x hx => ?_⟩
  · simpa using x.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (ha x) (Or.inr (d2 β hβ x hx).le)
  · obtain rfl : M.sp x = β := hx.elim id fun h => h.trans (S.not_mem_iff_fixed.1 hβ)
    simpa [d3 x hβ ((E2 _ _ hβ).1 h')] using ha x

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem
