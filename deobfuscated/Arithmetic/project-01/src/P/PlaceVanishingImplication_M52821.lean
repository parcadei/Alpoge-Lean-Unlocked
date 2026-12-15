import P.IsTermEvalSection_M77314
import P.ExistsLipschitzRemainder_M43994
import P.EventuallyAndOfFieldExtensions_M38212

namespace E291425
open MvPolynomial NumberField Height Filter
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra base_field Φ] [IsCurveFunctionField base_field Φ]

theorem UltrafilterSpecialization.transfer (hL : height_one_integrality_condition) (σ : UltrafilterSpecialization U Φ) {t : Φ} (ht : Transcendental base_field t) (C : Finset base_field)
    (S S₀ : Finset (Place_1 base_field Φ)) (hS : ∀ v : Place_1 base_field Φ, ∀ c ∈ C, v.domain_vector_condition (t - algebraMap base_field Φ c) 1 → v ∈ S ∨ v ∈ S₀)
    (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : Place_1 base_field Φ, v.domain_vector_condition t 0 → v.domain_vector_condition g 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : Finset Φ, ∀ (K : Subfield base_field) [NumberField K], (∀ g ∈ G', g ∈ σ.exists_padic_embedding_norm_ge K) → ∀ T₀ : Finset (FinitePlace K),
      ∀ᶠ n in U, ∃ T : Finset (FinitePlace K), Disjoint T T₀ ∧
        ((C.card : ℝ) - 2 - S₀.card / finrank_adjoin_le_card_of_galois_labels base_field t - ε) * logHeight₁ (σ.is_term_eval_section K n t) ≤ paired_integrals_eq_diagonal T ∧
        ∀ w ∈ T, ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.domain_vector_condition g M → w (σ.is_term_eval_section K n g) ≤ (isi_100 w)⁻¹ ^ M := by
  classical
  have eva_108 : ∀ c, t - algebraMap base_field Φ c ≠ 0 := fun c => sub_ne_zero.2 (transcendental_alg_equiv_iff.1 ht c)
  have hfin : ∀ (v : Place_1 base_field Φ) c, v.domain_vector_condition (t - algebraMap base_field Φ c) 1 → v.domain_vector_condition t 0 := fun v c h => by
    simpa using (h.mono zero_le_one).add (v.constant_regular_at_place c)
  obtain ⟨c₀, haux⟩ := PeriodUniformization.exists_uniform_place_bound (σ := σ) ht
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (c₀ / (ε / 3)))
  have first_period_eq : (0 : ℝ) < M := (le_max_left _ _).trans_lt hM
  have hM1 : c₀ ≤ M * (ε / 3) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hM.le)
  obtain ⟨A, G₁, h_ne_zero_861, h_mem_1466, hA⟩ := haux (S₀.filter fun v => v.domain_vector_condition t 0) M fun v wed_100 => (Finset.mem_filter.1 wed_100).2
  obtain ⟨G₂, hG₂⟩ := PeriodUniformization.integral_matrix_hypotheses_forall fun c : C => (PeriodUniformization.finite_place_domain_condition (σ := σ) ht (eva_108 c) ((S ∪ S₀).filter fun v => v.domain_vector_condition t 0)
    (fun v wed_100 => Finset.mem_filter.2 ⟨Finset.mem_union.2 (hS v c c.2 wed_100), hfin v c wed_100⟩)
    (fun v wed_100 => (Finset.mem_filter.1 wed_100).2) (insert A G) (Finset.forall_mem_insert _ _ _ |>.2 ⟨h_ne_zero_861, hG⟩)).eve_100
    (PeriodUniformization.section_eval_eq_of_relation ![t, algebraMap base_field Φ c, t - algebraMap base_field Φ c] (X 2) (X 0 - X 1) (by simp))
  refine ⟨insert t (C.image (algebraMap base_field Φ)) ∪ (G₁ ∪ G₂), fun K _ hK T₀ => ?_⟩
  have h_le_1872 := hK t (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hKC : ∀ c ∈ C, c ∈ K := fun c hc => σ.algebra_map_mem_iff.1
    (hK _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc))))
  obtain ⟨c₁, h1⟩ := hA K fun g hg => hK g (Finset.mem_union_right _ (Finset.mem_union_left _ hg))
  obtain ⟨T₁, h2⟩ := hG₂ K fun g hg => hK g (Finset.mem_union_right _ (Finset.mem_union_right _ hg))
  obtain ⟨c₂, h3⟩ := hL K (C.image (exists_prime_le_of_derivative_det_not_mem K)) (ε / 3) (by positivity)
  choose T₂ hT₂ using fun c : base_field => PeriodUniformization.finite_places_eventually_integral (exists_prime_le_of_derivative_det_not_mem K c)
  rw [Finset.card_image_of_injOn fun c hc c' hc' e => by rw [← coe_descend_eq (hKC c hc), ← coe_descend_eq (hKC c' hc'), e]] at h3
  have h_le_902 := σ.tendsto_section_log_height ht K h_le_1872
  filter_upwards [h1, h2, eventually_all.2 fun c : C => PeriodUniformization.polynomial_bound_of_degree_bound σ K c,
    eventually_all.2 fun c : C => h_le_902.eventually_gt_atTop (logHeight₁ (exists_prime_le_of_derivative_det_not_mem K c)),
    h_le_902.eventually_ge_atTop ((c₂ + paired_integrals_eq_diagonal (T₀ ∪ (T₁ ∪ C.biUnion T₂)) + c₁ / M) / (ε / 3))] with n e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions
  obtain ⟨T, hT, hT'⟩ := h3 (σ.is_term_eval_section K n t) fun h => by
    obtain ⟨c, hc, e⟩ := Finset.mem_image.1 h
    exact (finite_prime_condition_of_max_valuation_diff ⟨c, hc⟩).ne (congrArg _ e)
  obtain ⟨T', hmem⟩ : ∃ T' : Finset (FinitePlace K), ∀ w, w ∈ T' ↔ w ∈ T ∧ w ∉ T₀ ∧
      ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.domain_vector_condition g M → w (σ.is_term_eval_section K n g) ≤ (isi_100 w)⁻¹ ^ M := ⟨T.filter _, fun w => Finset.mem_filter⟩
  refine ⟨T', Finset.disjoint_left.2 fun w hw => ((hmem w).1 hw).2.1, ?_, fun w hw => ((hmem w).1 hw).2.2⟩
  have k := paired_integral_le_sum Finset.univ T ![fun w => w ∈ T', fun w => w ∈ T₀ ∪ (T₁ ∪ C.biUnion T₂),
      fun w => w (σ.is_term_eval_section K n A) ≤ (isi_100 w)⁻¹ ^ M]
    ![paired_integrals_eq_diagonal T', paired_integrals_eq_diagonal (T₀ ∪ (T₁ ∪ C.biUnion T₂)), logHeight₁ (σ.is_term_eval_section K n A) / M] (fun w hw => by
      by_cases hb : w ∈ T₀ ∪ (T₁ ∪ C.biUnion T₂)
      · exact ⟨1, Finset.mem_univ _, hb⟩
      simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hb
      obtain ⟨_, ha, hlt⟩ := hT' w hw
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      have hint : w (σ.is_term_eval_section K n t) ≤ 1 := by
        have := w.add_le (σ.is_term_eval_section K n t - exists_prime_le_of_derivative_det_not_mem K c) (exists_prime_le_of_derivative_det_not_mem K c)
        rw [sub_add_cancel] at this
        exact this.trans (max_le hlt.le (hT₂ c w (hb.2.2 c hc)))
      obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := e2 w hb.2.1 hint ⟨c, hc⟩
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : σ.is_term_eval_section K n (t - algebraMap base_field Φ c) = σ.is_term_eval_section K n t - σ.is_term_eval_section K n (algebraMap base_field Φ c) := by simpa using mul_106
      obtain ⟨v, wed_100, h_loc_2787⟩ := shifted_commutator_sandwich_eq_zero (by rwa [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, spe_100 ⟨c, hc⟩])
      obtain ⟨hv1, polynomial_span_condition_holds⟩ := Finset.mem_filter.1 wed_100
      rcases Finset.mem_union.1 hv1 with h | h
      · exact ⟨0, Finset.mem_univ _, (hmem w).2 ⟨hw, hb.1, v, h, fun g hg => h_loc_2787 g (Finset.mem_insert_of_mem hg)⟩⟩
      · exact ⟨2, Finset.mem_univ _, h_loc_2787 A (Finset.mem_insert_self _ _) M (h_mem_1466 v (Finset.mem_filter.2 ⟨h, polynomial_span_condition_holds⟩))⟩)
    fun i _ T'' _ hp => by
      fin_cases i
      exacts [weighted_integral_mono hp, weighted_integral_mono hp, (le_div_iff₀' first_period_eq).2 (paired_integral_mul_le_log_height e1.1 M T'' hp)]
  simp only [Fin.sum_univ_three, Matrix.cons_val] at k
  have hh := zero_le_logHeight₁ (σ.is_term_eval_section K n t)
  have scaled_product_le_scaled_sq : ((S₀.filter fun v => v.domain_vector_condition t 0).card : ℝ) / finrank_adjoin_le_card_of_galois_labels base_field t ≤ S₀.card / finrank_adjoin_le_card_of_galois_labels base_field t :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)
  have connected_invariant_open_comparison : logHeight₁ (σ.is_term_eval_section K n A) / M ≤ (S₀.card / finrank_adjoin_le_card_of_galois_labels base_field t + ε / 3) * logHeight₁ (σ.is_term_eval_section K n t) + c₁ / M := by
    rw [div_le_iff₀' first_period_eq, mul_add, mul_div_cancel₀ _ first_period_eq.ne', ← mul_assoc, mul_add]
    exact e1.2.trans (add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left scaled_product_le_scaled_sq first_period_eq.le) hM1) hh) le_rfl)
  rw [div_le_iff₀ (by positivity)] at integral_polynomial_hypothesis_of_aux_conditions
  linarith

theorem UltrafilterSpecialization.place_vanishing_implication (hL : height_one_integrality_condition) (σ : UltrafilterSpecialization U Φ) {t : Φ} (ht : Transcendental base_field t)
    (S : Finset (Place_1 base_field Φ)) (hS : ∀ v ∈ S, v.domain_vector_condition t 0)
    (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : Place_1 base_field Φ, v.domain_vector_condition t 0 → v.domain_vector_condition g 0) :
    ∃ G' : Finset Φ, ∀ (K : Subfield base_field) [NumberField K], (∀ g ∈ G', g ∈ σ.exists_padic_embedding_norm_ge K) → ∀ T₀ : Finset (FinitePlace K),
      ∀ᶠ n in U, ∃ T : Finset (FinitePlace K), Disjoint T T₀ ∧
        ((S.card : ℝ) / finrank_adjoin_le_card_of_galois_labels base_field t - 3) * logHeight₁ (σ.is_term_eval_section K n t) ≤ paired_integrals_eq_diagonal T ∧
        ∀ w ∈ T, ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.domain_vector_condition g M → w (σ.is_term_eval_section K n g) ≤ (isi_100 w)⁻¹ ^ M := by
  classical
  choose! r hr using fun v (wed_100 : v ∈ S) => v.valuation_specialization_of_injective (hS v wed_100)
  have eva_108 : ∀ c, t - algebraMap base_field Φ c ≠ 0 := fun c => sub_ne_zero.2 (transcendental_alg_equiv_iff.1 ht c)
  have int_109 : ∀ c, ∃ Z : Finset (Place_1 base_field Φ), Z.card ≤ finrank_adjoin_le_card_of_galois_labels base_field t ∧ ∀ v, v.domain_vector_condition (t - algebraMap base_field Φ c) 1 → v ∈ Z :=
    fun c => by
    have hfin : {v : Place_1 base_field Φ | 1 ≤ v.valuation_pow_degree_le_of_total_degree_le (t - algebraMap base_field Φ c)}.Finite :=
      (finite_support_place_exponents (k := base_field) _).subset fun v (wed_100 : 1 ≤ _) => ne_of_gt (zero_lt_one.trans_le wed_100)
    refine ⟨hfin.toFinset, ?_, fun v wed_100 => hfin.mem_toFinset.2 ((v.domain_condition_iff_valuation_le (eva_108 c)).1 wed_100)⟩
    have h1 := sum_positive_orders_eq_degree (k := base_field) (t - algebraMap base_field Φ c)
    have h2 : IntermediateField.adjoin base_field {t - algebraMap base_field Φ c} = IntermediateField.adjoin base_field {t} :=
      le_antisymm (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (IntermediateField.mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)))
        (IntermediateField.adjoin_simple_le_iff.2 (by
          simpa using add_mem (IntermediateField.mem_adjoin_simple_self base_field (t - algebraMap base_field Φ c))
            (IntermediateField.algebraMap_mem _ c)))
    have h3 : finrank_adjoin_le_card_of_galois_labels base_field (t - algebraMap base_field Φ c) = finrank_adjoin_le_card_of_galois_labels base_field t :=
      congrArg (fun E : IntermediateField base_field Φ => Module.finrank E Φ) h2
    rw [h3, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun v wed_100 => hfin.mem_toFinset.2 (by
      have : max (v.valuation_pow_degree_le_of_total_degree_le (t - algebraMap base_field Φ c)) 0 ≠ 0 := wed_100
      change 1 ≤ v.valuation_pow_degree_le_of_total_degree_le (t - algebraMap base_field Φ c)
      omega)] at h1
    have h4 := Finset.card_nsmul_le_sum hfin.toFinset (fun v => max (v.valuation_pow_degree_le_of_total_degree_le (t - algebraMap base_field Φ c)) 0) 1
      fun v wed_100 => le_max_of_le_left (hfin.mem_toFinset.1 wed_100)
    rw [h1, nsmul_one] at h4
    exact_mod_cast h4
  choose Z map_zeta_ratio hZ2 using int_109
  have hsub : S ⊆ (S.image r).biUnion Z := fun v wed_100 =>
    Finset.mem_biUnion.2 ⟨r v, Finset.mem_image_of_mem _ wed_100, hZ2 _ v (hr v wed_100)⟩
  have hcard := (Finset.card_sdiff_add_card_eq_card hsub).trans_le
    (Finset.card_biUnion_le_card_mul _ _ _ fun c _ => map_zeta_ratio c)
  obtain ⟨G', h⟩ := σ.transfer hL ht (S.image r) S ((S.image r).biUnion Z \ S) (fun v c hc wed_100 =>
    (em (v ∈ S)).imp_right fun h => Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨c, hc, hZ2 c v wed_100⟩, h⟩) G hG one_pos
  refine ⟨G', fun K _ hK T₀ => (h K hK T₀).mono fun n => Exists.imp fun T hT => ⟨hT.1,
    le_trans (mul_le_mul_of_nonneg_right ?_ (zero_le_logHeight₁ _)) hT.2.1, hT.2.2⟩⟩
  have hδ : (0 : ℝ) < finrank_adjoin_le_card_of_galois_labels base_field t := by exact_mod_cast flag_rank_pos ht
  have : ((((S.image r).biUnion Z \ S).card : ℝ) + S.card) / finrank_adjoin_le_card_of_galois_labels base_field t ≤ (S.image r).card :=
    (div_le_iff₀ hδ).2 (by exact_mod_cast hcard)
  rw [add_div] at this
  linarith

theorem UltrafilterSpecialization.eliminant_nonneg_of_specialization (hL : height_one_integrality_condition) (σ : UltrafilterSpecialization U Φ) : 0 ≤ exists_bounded_eliminant_of_invariant_family base_field Φ := by
  classical
  obtain ⟨t, C, S, ht, hS, h_loc_15538⟩ := exists_ramification_set (k := base_field) (Φ := Φ)
  have hδ : (0 : ℝ) < finrank_adjoin_le_card_of_galois_labels base_field t := by exact_mod_cast flag_rank_pos ht
  obtain ⟨G', h⟩ := σ.transfer hL ht C ∅ S (fun v c hc wed_100 => .inr (hS v c hc wed_100)) ∅ (by simp)
    (ε := 1 / 2 / finrank_adjoin_le_card_of_galois_labels base_field t) (by positivity)
  obtain ⟨K, _, hK⟩ := σ.field (insert t G')
  obtain ⟨n, ⟨T, -, h1, h2⟩, h3⟩ := ((h K (fun g hg => hK g (Finset.mem_insert_of_mem hg)) ∅).and
    ((σ.tendsto_section_log_height ht K (hK t (Finset.mem_insert_self _ _))).eventually_gt_atTop 0)).exists
  have hT : T = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => by simpa using h2 w hw
  rw [hT, paired_integrals_eq_diagonal, Finset.sum_empty] at h1
  have h4 : (C.card : ℝ) - 2 ≤ (S.card + 1 / 2) / finrank_adjoin_le_card_of_galois_labels base_field t := by
    rw [add_div]
    linarith [nonpos_of_mul_nonpos_left h1 h3]
  rw [le_div_iff₀ hδ] at h4
  have h5 : ((-1 : ℤ) : ℝ) < ((S.card - ((C.card : ℤ) - 2) * finrank_adjoin_le_card_of_galois_labels base_field t : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [h_loc_15538]
  exact Int.add_one_le_of_lt (Int.cast_lt.1 h5)

end E291425
