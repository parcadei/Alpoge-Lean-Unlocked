import P.TwoSidedPhaseProductIdentity_M56785
noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open Module NumberField KaehlerDifferential SmoothCurve_1
open Scheme (EquivariantDomainMap)
open scoped ENNReal NNReal
open scheme_valuation_property_2 number_field_scheme_valuation_condition
theorem number_field_scheme_valuation_condition : infinite_place_condition_7 := by
  intro hB h_loc_12504 h_loc_20694 h_loc_10636 hG finite_point_modification hU E K _ _ _ _ hK d t m ht d1 hd hm L K' _ _ _ _ _ _ _ _ _ d' ha hd' hD' hA M n s hM
    hs h_mem_1607
  obtain ⟨⟨hK', ht'⟩, -, height_linear_forms_le⟩ := hU E K hK d t m ht d1 hd hm L K' d' ha hd' hD'
  obtain ⟨hs', hint⟩ := height_linear_forms_le n s
  replace hs' := hs' hs
  have h_loc_7169 : d' (algebraMap K K' t) = 1 := by rw [hd', d1, map_one]
  obtain ⟨M', hM', hFG, -⟩ := h_loc_12504 E K hK d t m ht d1 hd hm hA
  obtain rfl : M' = M := SetLike.coe_injective (hM'.trans hM.symm)
  obtain ⟨-, β, hβ, h_loc_10407, h_loc_19268⟩ := h_loc_10636 E K M' n s hFG hs.1 h_mem_1607 fun φ hφ => (hs.2 φ).1 (hM ▸ hφ : φ ∈ dis_101 d m).1
  obtain ⟨f, hf, hsum⟩ := rank_preserving_evaluation_bound hB E L
  obtain ⟨hfin, hsum⟩ := hsum _ h_loc_10407
  rw [h_loc_19268] at hsum
  have pow_mul_pow_mem := fun σ => hG E K hK d t m ht d1 hd hm σ n s
  have growth_coordinate_locus := fun τ => hG L K' hK' d' _ m ht' h_loc_7169 hD' hm τ n fun j => algebraMap K K' (s j)
  have h_loc_17204 := fun σ => finite_point_modification m n _ hm ((pow_mul_pow_mem σ).2.2 hs)
  have hloc : ∀ (w : FinitePlace L) (c : Fin n → L), Log_1 d' (exists_ball_differentiable_scaled_chart w) m (∑ j, c j • algebraMap K K' (s j)) ↔
      ∑ j, c j • algebraMap K K' (s j) ∈ Submodule.span (exists_ball_differentiable_scaled_chart w) (.range fun i =>
        ∑ j, (β (f w)).map (algebraMap E L) i j • algebraMap K K' (s j)) := fun w c => by
    rw [h_loc_20694 E K hK d t m ht d1 hd hm L K' d' ha hd' hD' hA _ (((hB L).2 _).2 ⟨w, rfl⟩) _
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s j, hM ▸ h_mem_1607 j, rfl⟩)), ← hM]
    have h := (hβ (f w)).2
    rw [← hf w] at h
    simp only [Matrix.map_apply, scalar_tower_comparison]
    refine SetLike.ext_iff.1 (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)) _
    · rintro _ ⟨x, hx, rfl⟩
      have h1 := exists_analytic_family (K' := K') (exists_ball_differentiable_scaled_chart w) (h ▸ Submodule.subset_span hx)
      rwa [← Set.range_comp] at h1
    · rintro _ ⟨i, rfl⟩
      exact exists_analytic_family (exists_ball_differentiable_scaled_chart w) (h.le (Submodule.subset_span ⟨i, rfl⟩))
  set g : (E →+* ℂ) → ℝ := fun σ => Real.log (norm_bound m (embedding_error σ m s t)).toReal with hg
  have gc : ∀ σ, g (InfinitePlace.mk σ).embedding = g σ := fun σ => by
    rcases InfinitePlace.embedding_mk_eq σ with h | h
    · rw [h]
    · have e : embedding_error (ComplexEmbedding.conjugate σ) m s t = fun c => embedding_error σ m s t (star c) :=
        funext fun c => by rw [← (pow_mul_pow_mem σ).2.1, star_star]
      simp only [hg, h, e, (h_loc_17204 σ).2.2.2.1]
  have hgs : ∑ w : InfinitePlace L, w.mult * g (w.embedding.comp (algebraMap E L)) = finrank E L * ∑ σ, g σ := by
    have e := valued_extension_condition.absolute_value_bound_on_finset E L fun v => g v.embedding
    rw [valued_extension_condition.absolute_value_bound_on_finset.sum_infinite_places_eq_sum_embeddings_1 E] at e
    simp only [gc] at e
    rw [← e]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← gc, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
  have exists_weighted_homogeneous_monic_relation : finrank E L * relative_module_height M' m s t =
      ∑ w : InfinitePlace L, w.mult * -g (w.embedding.comp (algebraMap E L)) +
        ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E L (β (f w)).det)) := by
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hgs, hsum, relative_module_height]
    ring
  rw [exists_weighted_homogeneous_monic_relation]
  refine ⟨dual_tangent_family_matrix_estimate hs' fun γ γ' h1 h2 h3 => add_le_add (Finset.sum_le_sum fun w _ => ?_)
    (finsum_le_finsum (log_has_finite_support_of_finite_ne_one h3) (log_has_finite_support_of_finite_ne_one hfin) fun w => ?_), fun hi h hV => ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h := (h_loc_17204 (w.embedding.comp (algebraMap E L))).2.2.2.2.1 ((γ w).map w.embedding)
      (by rw [det_map_embedding]; exact (_root_.map_ne_zero _).2 (h1 w).1) fun i => by
        rw [← hint]
        exact ((growth_coordinate_locus w.embedding).1 (γ w i)).trans_le ((h1 w).2 i _ w.mk_embedding)
    rwa [det_map_embedding, InfinitePlace.norm_embedding_eq] at h
  · obtain ⟨c, hc, e⟩ := two_sided_phase_product_identity (exists_ball_differentiable_scaled_chart w) hs'.1 fun i => (hloc w _).1 ((h2 w).2 i)
    refine Real.log_le_log (FinitePlace.pos_iff.2 (h2 w).1) ?_
    rw [e, map_mul, det_map_embedding]
    exact mul_le_of_le_one_left (apply_nonneg _ _) (((hB L).1 w c).1 hc)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
    choose γ h0 h1 h2 using fun w : InfinitePlace L =>
      (h_loc_17204 (w.embedding.comp (algebraMap E L))).2.2.2.2.2 L w.embedding hi _ (div_pos hε hpos)
    have key := hV n _ γ (fun w => (β (f w)).map (algebraMap E L)) hs'
      (fun w => ⟨h0 w, fun i τ hτ => by
        have h := h1 w i
        rw [← hint] at h
        rw [← (growth_coordinate_locus τ).1]
        rcases InfinitePlace.mk_eq_iff.1 (w.mk_embedding.trans hτ.symm) with rfl | rfl
        · exact h
        · exact ((growth_coordinate_locus w.embedding).2.1 fun j => w.embedding (γ w i j)).trans_le h⟩)
      (fun w => ⟨by rw [det_map_embedding]; exact (_root_.map_ne_zero _).2 (hβ _).1, fun i =>
        (hloc w _).2 (Submodule.subset_span ⟨i, rfl⟩)⟩) (by simpa only [det_map_embedding] using hfin)
    simp only [det_map_embedding] at key
    have h3 : ∑ w : InfinitePlace L, w.mult * -g (w.embedding.comp (algebraMap E L)) ≤
        ∑ w : InfinitePlace L, w.mult * (Real.log (w (γ w).det) + ε / finrank ℚ L) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (by simpa only [InfinitePlace.norm_embedding_eq] using h2 w) (Nat.cast_nonneg _)
    simp only [mul_add, Finset.sum_add_distrib] at h3
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_div_cancel₀ _ hpos.ne'] at h3
    linarith
end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
