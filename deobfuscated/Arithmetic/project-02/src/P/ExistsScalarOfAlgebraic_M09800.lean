import P.CommonFormallyEtaleHypersurfaceChart_M76733
import P.PlaceInvariantMap_M21458

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FieldPointFunctor

open Module IntermediateField

namespace IntegralSubmodules

theorem exists_scalar_of_algebraic {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω]
    {t : F} (h : IsAlgebraic Ω t) : ∃ c, algebraMap Ω F c = t := by
  have : Algebra.IsAlgebraic Ω Ω⟮t⟯ := isAlgebraic_adjoin_simple h.isIntegral
  have ht : t ∈ (⊥ : IntermediateField Ω F) :=
    eq_bot_of_isAlgClosed_of_isAlgebraic Ω⟮t⟯ ▸ mem_adjoin_simple_self Ω t
  exact mem_bot.1 ht

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem quotient_divisor_degree_bound (cl : Bou_101) (X : Frame Ω F) {q₁ q₂ : F} (h₁ : q₁ ∈ galois_double_theta_translate Ω X.K)
    (h₂ : q₂ ∈ galois_double_theta_translate Ω X.K) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    (hol_100 Ω (q₂ / q₁)).divisor_degree_1 ≤ 2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) - 2 := by
  classical
  rw [cl.algebraic_extension_condition_1] at h₁ h₂
  have exists_weighted_homogeneous_monic_relation : (X.K + hol_100 Ω q₁).finrank_adjoin_le_card_of_galois_labels = 2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) - 2 := by
    rw [CartierDivisor.support_partial_degree_add, cl.algebraic_extension_condition_2 Ω F X, cl.algebra_condition_12 Ω F q₁ hq₁, add_zero]
  have ht : q₂ / q₁ ≠ 0 := div_ne_zero hq₂ hq₁
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ P : Place_1 Ω F, max 0 (-(hol_100 Ω (q₂ / q₁) P)) ≤ (X.K + hol_100 Ω q₁) P := fun P => by
    have a₁ := (P.filtration_iff_le_valuation hq₁).1 (h₁ P)
    have a₂ := (P.filtration_iff_le_valuation hq₂).1 (h₂ P)
    rw [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent cl.algebraic_relation hq₁, holomorphic_order_eq_valuation_exponent cl.algebraic_relation ht,
      P.ord_div cl.intermediate_field_polynomial_condition_holds_6 hq₂ hq₁]
    omega
  rw [← exists_weighted_homogeneous_monic_relation]
  unfold CartierDivisor.divisor_degree_1 CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ fun _ _ => by simp,
    Finsupp.sum_of_support_subset _ Finset.subset_union_right _ fun _ _ => rfl]
  exact Finset.sum_le_sum fun P _ => exists_ad_nilpotent_eigenvector_of_row_pairings P

end IntegralSubmodules

theorem differential_continuity_condition_42 : differential_continuity_of_boundary_growth := by
  intro exists_map_of_projective_relations _ form g hg Ω F _ _ _ _ hG
  have := hG.has_100
  have := hG.has_100.is_alg_closed
  have cl := exists_map_of_projective_relations.has_100
  obtain ⟨-, hlo_136, -⟩ := form g hg Ω F hG
  obtain ⟨x, hxU, hxc⟩ : ∃ x ∈ exists_universal_chart_overlap Ω F, ∀ c : Ω, x ≠ algebraMap Ω F c := by
    by_contra h
    push Not at h
    obtain ⟨y, hy, -⟩ := hG.has_100.group_scheme_of_fiber_conditions
    have hle : Submodule.span Ω (exists_universal_chart_overlap Ω F : Set F) ≤ LinearMap.range (Algebra.linearMap Ω F) :=
      Submodule.span_le.2 fun u hu => by
        obtain ⟨c, hc⟩ := h u hu
        exact ⟨c, hc.symm⟩
    obtain ⟨c, hc⟩ := hle (hlo_136 ▸ Submodule.mem_top : y ∈ Submodule.span Ω (exists_universal_chart_overlap Ω F : Set F))
    exact hy (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := cl.continuous_polynomial_eq Ω F x hxc
  let X : Frame Ω F := ⟨x, D, hD⟩
  have hst := IntegralSubmodules.uniform_theta_test_bounds cl X hxU
  have h_loc_5812 := cl.chart_compatibility Ω F X 0
  rw [sub_zero, show (0 : CartierDivisor Ω F).finrank_adjoin_le_card_of_galois_labels = 0 from Finsupp.sum_zero_index, hG.integral_basis_comparison] at h_loc_5812
  have hdim : 2 ≤ finrank Ω (galois_double_theta_translate Ω X.K) := by omega
  have := cl.field_algebra_condition_18 Ω F X.K
  have eva_108 : galois_double_theta_translate Ω X.K ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eva_108
  obtain ⟨q₁, h_le_565, h_arg_7444, h_loc_1594⟩ :=
    IntegralSubmodules.exists_separating_span_element hlo_136 hst (W := ⊥) wed_100 (by rwa [Submodule.mem_bot])
  have h_ne_zero_1000 : q₁ ≠ 0 := by rwa [Submodule.mem_bot] at h_loc_1594
  obtain ⟨v', hv', h_mem_2385⟩ : ∃ v ∈ galois_double_theta_translate Ω X.K, v ∉ Submodule.span Ω {q₁} := by
    by_contra h
    push Not at h
    have := (Submodule.finrank_mono h).trans (finrank_span_singleton h_ne_zero_1000).le
    omega
  obtain ⟨q₂, h_le_2456, h_arg_8327, h_arg_2876⟩ := IntegralSubmodules.exists_separating_span_element hlo_136 hst hv' h_mem_2385
  have h_ne_zero_463 : q₂ ≠ 0 := fun h => h_arg_2876 (h ▸ Submodule.zero_mem _)
  have hnc : ∀ c : Ω, q₂ / q₁ ≠ algebraMap Ω F c := fun c hc => by
    rw [div_eq_iff h_ne_zero_1000] at hc
    apply h_arg_2876
    rw [hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨q₂ / q₁, div_mem h_le_2456 h_le_565, fun halg => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := IntegralSubmodules.exists_scalar_of_algebraic halg
    exact hnc c hc.symm
  · have hb := IntegralSubmodules.quotient_divisor_degree_bound cl X h_arg_7444 h_arg_8327 h_ne_zero_1000 h_ne_zero_463
    rw [(cl.divisor_degree_1 Ω F _ hnc).2, hG.integral_basis_comparison] at hb
    omega

end w_arith.IntermediateFieldIndependence_2.FieldPointFunctor
