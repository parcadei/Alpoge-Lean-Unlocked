import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace modular_reduction_condition_holds_1

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem atlas_invariant_under_adjoint {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) {β : S.monodromy_comparison_condition} {x : F} (h : x ∈ M.Pol_101 β) :
    x ∈ M.Pol_101 (S.adj_100 β) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy => h1 y ?_, h3, by rw [S.pointwise_refl_eq_1]; exact h2⟩
  unfold AnalyticLocalSection.Over at hy ⊢
  rw [S.pointwise_refl_eq_1] at hy
  exact hy.symm

theorem adjoint_mem_marked_fiber {S : FiniteFieldFamily L} {β : S.monodromy_comparison_condition} (h : β ∈ S.filtration_data_of_injective_cast) : S.adj_100 β ∈ S.filtration_data_of_injective_cast := by
  unfold FiniteFieldFamily.filtration_data_of_injective_cast at h ⊢
  rw [Set.Finite.mem_toFinset] at h ⊢
  intro h'
  rw [S.pointwise_refl_eq_1] at h'
  exact h h'.symm

theorem fiber_indicator_eq {S : FiniteFieldFamily L} (i : S.ι) (P : Place_1 L (S.K i)) :
    S.component_divisor i P = if (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast then 1 else 0 := by
  unfold FiniteFieldFamily.component_divisor
  apply CartierDivisor.divisor_of_function_apply
  refine (Set.Finite.preimage (f := Sigma.mk i) (fun _ _ _ _ h => sigma_mk_injective h)
    S.filtration_data_of_injective_cast.finite_toSet).subset ?_
  intro P hP
  by_contra h
  apply hP
  show (if (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast then (1 : ℤ) else 0) = 0
  rw [ite_eq_right_iff]
  exact fun h' => absurd h' h

theorem component_divisor_nonneg {S : FiniteFieldFamily L} (i : S.ι) (P : Place_1 L (S.K i)) : 0 ≤ S.component_divisor i P := by
  rw [fiber_indicator_eq]
  split_ifs <;> norm_num

theorem degree_nonneg_of_effective {K : Type} [Field K] [Algebra L K] {D : CartierDivisor L K} (hD : 0 ≤ D) :
    0 ≤ D.finrank_adjoin_le_card_of_galois_labels := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using hD P

end modular_reduction_condition_holds_1

theorem modular_reduction_condition_holds_1 : normalized_moments_of_invariant_spans := by
  intro k hR continuous_matrix_eq h_loc_9608 hO L Ω F _ _ _ _ _ _ t ht X b S M hM G n a hG hn ha
  have cl := k.has_100
  have h_loc_4432 := cl.intermediate_field_polynomial_condition_holds_6
  have h_diff_76 := cl.to_add_valuation_1
  have kronecker_mul_vec_apply_1 := k.normal_level_of_local_section ht hM
  obtain ⟨-, hRb⟩ := hR L Ω F t ht X b S M hM
  have g1 := continuous_matrix_eq L Ω F t ht X b S M hM G hG
  have exists_theta_mem_mul_with_smul_identity := hO L Ω F t ht X b S M hM
  have reg : ∀ β, ∀ x ∈ M.Pol_101 β, M.v β.1 x ≤ 1 ∧ β.2.finrank_le_sum_local_contributions 0 (M.red β.1 x) := fun β x hx =>
    ((hRb β).1 x).1 ((hRb β).2.2.2 x hx).1
  have hsub : ∀ i x y, M.v i x ≤ 1 → M.v i y ≤ 1 → M.v i (x - y) ≤ 1 := fun i x y hx hy =>
    ((M.v i).map_sub x y).trans (max_le hx hy)
  have hc : ∀ i, ∃ c : Ω, ∀ P, M.v i (c • G ⟨i, P⟩) = 1 := by
    intro i
    have := cl.algebraic_field_condition_1 L (S.K i)
    obtain ⟨P0⟩ : Nonempty (Place_1 L (S.K i)) := inferInstance
    obtain ⟨c, hc⟩ := kronecker_mul_vec_apply_1.scale i (G ⟨i, P0⟩) (hG.ne _)
    refine ⟨c, fun P => ?_⟩
    rw [kronecker_mul_vec_apply_1.smul] at hc ⊢
    rwa [hG.size i P P0]
  choose c hc using hc
  have h_loc_17461 : ∀ β : S.monodromy_comparison_condition, M.v β.1 (c β.1 • G β) = 1 := fun β => hc β.1 β.2
  have hc0 : ∀ β : S.monodromy_comparison_condition, algebraMap Ω F (c β.1) ≠ 0 := fun β h0 => by
    have := h_loc_17461 β
    rw [Algebra.smul_def, h0, zero_mul, map_zero] at this
    exact zero_ne_one this
  have hW : ∀ β : S.monodromy_comparison_condition, M.red β.1 (c β.1 • G β) ≠ 0 := fun β h0 => by
    have := ((hM.ad_mul_vec_eq_zero_map β.1 _ (h_loc_17461 β).le).mp h0)
    rw [h_loc_17461 β] at this
    exact lt_irrefl _ this
  have h_loc_15804 : ∀ β : S.monodromy_comparison_condition, coordinate_divisor M G β.1 β.2 = -β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (c β.1 • G β)) := fun β => by
    rw [(g1.2.1 β).1, kronecker_mul_vec_apply_1.eq_dehomogenization_of_homogeneous_iff β (G β) (c β.1) (h_loc_17461 β)]
  have h_integrable_60 : ∀ β : S.monodromy_comparison_condition, β.2.finrank_le_sum_local_contributions (-β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (c β.1 • G β)))
      (M.red β.1 (c β.1 • G β))⁻¹ := fun β =>
    (β.2.filtration_iff_le_valuation (inv_ne_zero (hW β))).mpr (by rw [β.2.valuation_exponent_inv_3 h_loc_4432 (hW β)])
  have hca : ∀ β : S.monodromy_comparison_condition, c β.1 • a β = (a β / G β) * (c β.1 • G β) := fun β => by
    rw [Algebra.smul_def, Algebra.smul_def]
    field_simp [hG.ne β]
  have h_lt_65 : ∀ β : S.monodromy_comparison_condition, M.v β.1 (c β.1 • a β) ≤ 1 := fun β => by
    rw [hca, map_mul, h_loc_17461, mul_one]
    exact (reg β _ (ha β).1).1
  have hA : ∀ β : S.monodromy_comparison_condition, β.2.finrank_le_sum_local_contributions (β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (c β.1 • G β))) (M.red β.1 (c β.1 • a β)) :=
    fun β => by
      rw [hca, hM.reduce_prime_pow_mul _ _ _ (reg β _ (ha β).1).1 (h_loc_17461 β).le]
      simpa using β.2.place_bound_const_mul h_loc_4432 (reg β _ (ha β).1).2 ((β.2.filtration_iff_le_valuation (hW β)).mpr le_rfl)
  have hf : ∀ i, ∃ f : S.K i, ∀ P : Place_1 L (S.K i),
      P.finrank_le_sum_local_contributions (n i P + S.component_divisor i P - coordinate_divisor M G i P) (f - M.red i (c i • a ⟨i, P⟩)) := by
    intro i
    set E : CartierDivisor L (S.K i) := coordinate_divisor M G i - n i - S.component_divisor i with hE
    have hbot : galois_double_theta_translate L ((1 : ℤ) • (S.X i).K + -E) = ⊥ := by
      apply cl.field_algebra_compatibility
      rw [CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, CartierDivisor.neg_label_value, hE, CartierDivisor.total_degree_aeval_le_of_affine_1,
        CartierDivisor.total_degree_aeval_le_of_affine_1]
      have h1 : S.d i + (n i).finrank_adjoin_le_card_of_galois_labels < (coordinate_divisor M G i).finrank_adjoin_le_card_of_galois_labels := (hn i).2
      have h2 : S.d i = ((S.X i).K + S.component_divisor i).finrank_adjoin_le_card_of_galois_labels := rfl
      rw [CartierDivisor.support_partial_degree_add] at h2
      omega
    obtain ⟨f, hf1, hf2⟩ := (cl.dual_intermediate_field_bound L (S.K i) (S.X i) E ((n i).support ∪ (S.component_divisor i).support)
      fun P => M.red i (c i • a ⟨i, P⟩)).mpr (by
        intro q hq
        have tan_101 : q = 0 := by
          have h' : q ∈ galois_double_theta_translate L ((1 : ℤ) • (S.X i).K + -E) := hq
          rw [hbot] at h'
          exact (Submodule.mem_bot L).mp h'
        subst tan_101
        apply Finset.sum_eq_zero
        intro P _
        have h3 := (cl.field_algebra_condition_23 L (S.K i) (S.X i) P 0 0 0).1
        simp only [mul_zero, add_zero] at h3 ⊢
        linear_combination -h3)
    refine ⟨f, fun P => ?_⟩
    have h_loc_5202 : -(E P) = n i P + S.component_divisor i P - coordinate_divisor M G i P := by
      rw [hE]
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      ring
    by_cases hP : P ∈ (n i).support ∪ (S.component_divisor i).support
    · rw [← h_loc_5202]
      exact hf1 P hP
    · have form_nonneg_of_mem : n i P = 0 := by
        by_contra h0
        exact hP (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h0))
      have h_le_6229 : S.component_divisor i P = 0 := by
        by_contra h0
        exact hP (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h0))
      rw [← h_loc_5202]
      apply P.local_bound_sub h_loc_4432 h_diff_76 (hf2 P hP)
      rw [h_loc_5202, form_nonneg_of_mem, h_le_6229, zero_add, zero_sub, h_loc_15804 ⟨i, P⟩, neg_neg]
      exact hA ⟨i, P⟩
  choose f hf using hf
  have hlift : ∀ i, ∃ y : F, M.v i y ≤ 1 ∧ M.red i y = f i := fun i => hM.exists_at_valuation i (f i)
  choose y hyv hyr using hlift
  set h : S.ι → F := fun i => (c i)⁻¹ • y i with hh
  have height_ratio_le : ∀ β : S.monodromy_comparison_condition, ∀ x, M.v β.1 x ≤ 1 → M.v β.1 (x / (c β.1 • G β)) ≤ 1 ∧
      M.red β.1 (x / (c β.1 • G β)) = M.red β.1 x * (M.red β.1 (c β.1 • G β))⁻¹ := by
    intro β x hx
    have hi : M.v β.1 (c β.1 • G β)⁻¹ = 1 := by rw [map_inv₀, h_loc_17461, inv_one]
    refine ⟨by rw [map_div₀, h_loc_17461, div_one]; exact hx, ?_⟩
    rw [div_eq_mul_inv, hM.reduce_prime_pow_mul _ _ _ hx hi.le, kronecker_mul_vec_apply_1.inv _ _ (h_loc_17461 β)]
  have h_le_6588 : ∀ β : S.monodromy_comparison_condition, h β.1 / G β = y β.1 / (c β.1 • G β) := fun β => by
    simp only [hh, Algebra.smul_def, map_inv₀]
    have := hc0 β
    field_simp [hG.ne β]
  have h_loc_4028 : ∀ β : S.monodromy_comparison_condition, (h β.1 - a β) / G β = (y β.1 - c β.1 • a β) / (c β.1 • G β) :=
    fun β => by
      simp only [hh, Algebra.smul_def, map_inv₀]
      have := hc0 β
      field_simp [hG.ne β]
  have h_loc_18591 : ∀ β : S.monodromy_comparison_condition, M.v β.1 (h β.1 / G β) ≤ 1 := fun β => by
    rw [h_le_6588]
    exact (height_ratio_le β _ (hyv β.1)).1
  have h_loc_8769 : ∀ β : S.monodromy_comparison_condition, M.v β.1 ((h β.1 - a β) / G β) ≤ 1 := fun β => by
    rw [sub_div]
    exact hsub _ _ _ (h_loc_18591 β) (reg β _ (ha β).1).1
  have key : ∀ β : S.monodromy_comparison_condition, β.2.finrank_le_sum_local_contributions (n β.1 β.2 + S.component_divisor β.1 β.2)
      (M.red β.1 ((h β.1 - a β) / G β)) := fun β => by
    have wed_100 := hsub _ _ _ (hyv β.1) (h_lt_65 β)
    rw [h_loc_4028, (height_ratio_le β _ wed_100).2, kronecker_mul_vec_apply_1.sub _ _ _ (hyv β.1) (h_lt_65 β), hyr]
    refine β.2.place_order_antitone (le_of_eq ?_) (β.2.place_bound_const_mul h_loc_4432 (hf β.1 β.2) (h_integrable_60 β))
    rw [h_loc_15804 β]
    ring
  have eval_polynomial_substitution : ∀ (γ : S.monodromy_comparison_condition) (x z : F), M.v γ.1 x ≤ 1 → M.v γ.1 z ≤ 1 → γ.2.finrank_le_sum_local_contributions 0 (M.red γ.1 z) →
      γ.2.finrank_le_sum_local_contributions 1 (M.red γ.1 (x - z)) → γ.2.finrank_le_sum_local_contributions 0 (M.red γ.1 x) ∧ M.ev γ x = M.ev γ z := by
    intro γ x z hx hz h_loc_8439 h1
    have hr : M.red γ.1 x = M.red γ.1 (x - z) + M.red γ.1 z := by
      rw [← hM.residue_reduction_add _ _ _ (hsub _ _ _ hx hz) hz, sub_add_cancel]
    refine ⟨by rw [hr]; exact h_diff_76 _ _ γ.2 0 _ _ (γ.2.place_order_antitone (by norm_num) h1) h_loc_8439, ?_⟩
    show γ.2.val (M.red γ.1 x) = γ.2.val (M.red γ.1 z)
    apply γ.2.transfer_of_surjective_reindexing h_loc_4432 h_diff_76 cl.field_algebra_condition cl.field_extension_condition_31
    rw [hr, add_sub_assoc]
    exact h_diff_76 _ _ γ.2 1 _ _ h1 (γ.2.sub_residue_mem_next cl.field_extension_condition_31 h_loc_8439)
  have independent_tuple_derivation_criterion : ∀ (γ : S.monodromy_comparison_condition) (x z : F), M.v γ.1 x ≤ 1 → M.v γ.1 z ≤ 1 →
      γ.2.finrank_le_sum_local_contributions 0 (M.red γ.1 z) → γ.2.finrank_le_sum_local_contributions 0 (M.red γ.1 (x - z)) → γ.2.finrank_le_sum_local_contributions 0 (M.red γ.1 x) := by
    intro γ x z hx hz h_loc_8439 h0
    rw [← sub_add_cancel x z, hM.residue_reduction_add _ _ _ (hsub _ _ _ hx hz) hz]
    exact h_diff_76 _ _ γ.2 0 _ _ h0 h_loc_8439
  have h_loc_19016 : ∀ β : S.monodromy_comparison_condition, h β.1 / G β ∈ comparison_valuation_ring M β := fun β => by
    rw [(hRb β).1]
    have hz := reg β _ (ha β).1
    refine ⟨h_loc_18591 β, independent_tuple_derivation_criterion β _ _ (h_loc_18591 β) hz.1 hz.2 ?_⟩
    rw [← sub_div]
    refine β.2.place_order_antitone ?_ (key β)
    have := (hn β.1).1 β.2
    have := modular_reduction_condition_holds_1.component_divisor_nonneg β.1 β.2
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *
    omega
  have hnn : ∀ γ : S.monodromy_comparison_condition, γ ∈ S.filtration_data_of_injective_cast → 1 ≤ n γ.1 γ.2 + S.component_divisor γ.1 γ.2 := fun γ hγ => by
    have hc1 : S.component_divisor γ.1 γ.2 = 1 := by
      rw [modular_reduction_condition_holds_1.fiber_indicator_eq]
      split_ifs with h'
      · rfl
      · exact absurd hγ h'
    have := (hn γ.1).1 γ.2
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  have ind_103 : ∀ β ∈ S.filtration_data_of_injective_cast, M.ev β (h β.1 / G β) = M.ev (S.adj_100 β) (h (S.adj_100 β).1 / G β) := by
    intro β hβ
    have hz := reg β _ (ha β).1
    have e1 := (eval_polynomial_substitution β _ _ (h_loc_18591 β) hz.1 hz.2 (by
      rw [← sub_div]; exact β.2.place_order_antitone (hnn β hβ) (key β))).2
    have hγ : S.adj_100 β ∈ S.filtration_data_of_injective_cast := modular_reduction_condition_holds_1.adjoint_mem_marked_fiber hβ
    have h_loc_7845 := reg (S.adj_100 β) _ (modular_reduction_condition_holds_1.atlas_invariant_under_adjoint M (ha β).1)
    have h_loc_1616 := reg (S.adj_100 β) _ (modular_reduction_condition_holds_1.atlas_invariant_under_adjoint M (hG.adj_100 β))
    have h_loc_15856 : a (S.adj_100 β) = a β := (ha β).2
    have h_loc_10248 : h (S.adj_100 β).1 / G β = (h (S.adj_100 β).1 / G (S.adj_100 β)) * (G (S.adj_100 β) / G β) := by
      field_simp [hG.ne β, hG.ne (S.adj_100 β)]
    have h_loc_21190 : h (S.adj_100 β).1 / G β - a β / G β =
        ((h (S.adj_100 β).1 - a (S.adj_100 β)) / G (S.adj_100 β)) * (G (S.adj_100 β) / G β) := by
      rw [h_loc_15856]
      field_simp [hG.ne β, hG.ne (S.adj_100 β)]
    have hx' : M.v (S.adj_100 β).1 (h (S.adj_100 β).1 / G β) ≤ 1 := by
      rw [h_loc_10248, map_mul]
      exact mul_le_one' (h_loc_18591 _) h_loc_1616.1
    have e2 := (eval_polynomial_substitution (S.adj_100 β) _ _ hx' h_loc_7845.1 h_loc_7845.2 (by
      rw [h_loc_21190, hM.reduce_prime_pow_mul _ _ _ (h_loc_8769 _) h_loc_1616.1]
      refine (S.adj_100 β).2.place_order_antitone ?_ ((S.adj_100 β).2.place_bound_const_mul h_loc_4432 (key _) h_loc_1616.2)
      have := hnn _ hγ
      omega)).2
    have spe_100 := ((hRb β).2.2.2 _ (ha β).1).2.1
    rw [e1, e2, spe_100]
  have h_loc_693 : CountingScaleBounds M G (∅ : Set S.ι) := by
    refine ⟨fun β _ h0 => by simp at h0, fun i h0 => by simp at h0, fun i _ => ?_⟩
    have := modular_reduction_condition_holds_1.degree_nonneg_of_effective (hn i).1
    have h1 := (hn i).2
    omega
  obtain ⟨-, hon⟩ := exists_theta_mem_mul_with_smul_identity G ∅ hG h_loc_693
  obtain ⟨φ, hφ, h_loc_2569⟩ := hon h h_loc_19016 ind_103
  refine ⟨φ, hφ, fun β => ?_⟩
  have log_height_le_of_size_bound : coordinate_value_sup M G β.1 = M.v β.1 (G β) := (g1.2.1 β).2.2.1
  have hne_106 : 0 < M.v β.1 (G β) := by
    rw [pos_iff_ne_zero]
    exact (M.v β.1).ne_zero_iff.mpr (hG.ne β)
  have hlt : M.v β.1 ((φ - h β.1) / G β) < 1 := by
    rw [map_div₀, div_lt_one hne_106, ← log_height_le_of_size_bound]
    exact h_loc_2569 β.1
  have hsplit : (φ - a β) / G β = (φ - h β.1) / G β + (h β.1 - a β) / G β := by ring
  rw [hsplit, hM.residue_reduction_add _ _ _ hlt.le (h_loc_8769 β), (hM.ad_mul_vec_eq_zero_map _ _ hlt.le).mpr hlt, zero_add]
  exact key β

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
