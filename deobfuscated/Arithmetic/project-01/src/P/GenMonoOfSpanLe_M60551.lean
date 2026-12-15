import P.InseparableResidueComparison_M45289
import P.ExistsComplementaryRankMinor_M51605

set_option autoImplicit false
noncomputable section

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1.E.MatrixSpan
variable {N n d a b : ℕ} {k J J' : Type} [Field k] [Fintype J] [Fintype J'] {G : J → is_polynomial_map N k} {G' : J' → is_polynomial_map N k}
omit [Fintype J] [Fintype J'] in
theorem gen_mono_of_span_le (e : Submodule.span k (Set.range G') ≤ Submodule.span k (Set.range G)) : gen G' ≤ gen G :=
  Ideal.span_le.2 fun _ hf => Submodule.span_subset_span k (is_polynomial_map N k) _ (e (Submodule.subset_span hf))
theorem controlled_moving_frame_of_spanning_family (o : ReductionAndAtlasHypotheses) (e : Submodule.span k (Set.range G') = Submodule.span k (Set.range G)) (hG : ∀ j, (G' j).IsHomogeneous d) (h : polynomial_map_family_bounds n d a b G) : polynomial_map_family_bounds n d a b G' := by
  have g : gen G' = gen G := le_antisymm (gen_mono_of_span_le e.le) (gen_mono_of_span_le e.ge)
  refine ⟨⟨hG, (o.smooth N _ k J J' G G' 1 (g.trans (o.move N k _ 1).1.symm)).2 h.1.2.1, ?_⟩, ?_⟩
  · rw [g]
    exact h.1.2.2
  · rw [g, e]
    exact h.2
end ProjectiveVarieties_1.E.MatrixSpan

namespace ProjectiveVarieties_1.E
open MatrixSpan
theorem finite_bound_of_valuation_extension_1 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → Irred_1 → IterateUpperBound → intermediate_field_valuation_extension_condition_3 → degree_bounds_iff_direction_ideal_and_span → witt_lift_valuation_extension_condition → cone_transform_iff_weighted_fiber_estimates := by
  intro o _ minimal_relation_of_independent_eval norm_kronecker_eq_mul h_loc_18418 h_arg_11521 h_arg_10929 s N n d a b G hG
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, -⟩ := o.analytic_germ_comparison_1 s N d ℂ G hG
  have le : Submodule.span ℂ (Set.range (exists_ratio_generators d (analytic_germ_comparison_1 G))) ≤ Submodule.span ℂ (Set.range G) := Submodule.span_le.2 (Set.range_subset_iff.2 projection_eq_of_bracket_eq_zero)
  have eq : analytic_germ_comparison_1 G ≠ 0 → Submodule.span ℂ (Set.range (exists_ratio_generators d (analytic_germ_comparison_1 G))) = Submodule.span ℂ (Set.range G) := fun h => by
    obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 h
    exact le_antisymm le (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (Submodule.smul_mem_iff _ hα).1 (transpose_mul_form_eq_form_mul α j)))
  have com_124 := (o.matrix_action_on_polynomial s N ℂ (analytic_germ_comparison_1 G)).2.2.2.2.2.2.1
  constructor
  · intro exists_iterate_stable_prime_subset e
    obtain ⟨⟨-, cont_diff_at_smul_fderiv_apply, e₀, γ, cn⟩, nm⟩ := controlled_moving_frame_of_spanning_family o (eq exists_iterate_stable_prime_subset.ne).symm hG exists_iterate_stable_prime_subset.nice
    have dyadic_quadratic_valuation_bound := minimal_relation_of_independent_eval s N n d a b ℂ _ exists_iterate_stable_prime_subset
    rw [eval_eq_zero_of_mapped_theta_vanishing, le_antisymm (gen_mono_of_span_le le) (gen_mono_of_span_le (eq exists_iterate_stable_prime_subset.ne).ge)] at dyadic_quadratic_valuation_bound
    obtain ⟨x, hx⟩ : ∃ x, power_series_evaluation_condition (gen G) (RingHom.id ℂ) x := by
      by_contra hn
      obtain ⟨α, hα⟩ := support_nonempty.2 exists_iterate_stable_prime_subset.ne
      have := (Finset.mem_filter.1 (exists_iterate_stable_prime_subset.multiadditive_extension hα)).2 0
      obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.trans_ne exists_iterate_stable_prime_subset.pos.ne')
      exact one_ne_zero (congrFun (nm.1 ℂ (RingHom.id ℂ) (fun _ => 1) fun x hx => (hn ⟨x, hx⟩).elim) i)
    obtain ⟨w, -, li, -⟩ := cn.2 ℂ _ x hx.1 hx.2
    have nN : n + 1 ≤ N := by simpa using li.fintype_card_le_finrank
    refine ⟨⟨exists_iterate_stable_prime_subset.pos, nN⟩, hG, fun Y z => ?_, (h_loc_18418 N d ℂ _ G hG _).1 cont_diff_at_smul_fderiv_apply e, (h_arg_11521 N d ℂ _ G hG _ cont_diff_at_smul_fderiv_apply).2 nm e,
      fun h => (h_arg_10929 N d ℂ _ G hG n a b e nN cont_diff_at_smul_fderiv_apply).2 (norm_kronecker_eq_mul N n d a b ℂ _ G hG dyadic_quadratic_valuation_bound e fun l => ?_)⟩
    · obtain ⟨I, hI⟩ := exists_iterate_stable_prime_subset.trans
      have := Matrix.eq_zero_of_mulVec_eq_zero hI (v := fun r => Y r.1 r.2) (funext fun q => (com_124 Y I q).symm.trans (by rw [z]; rfl))
      exact Matrix.ext fun i j => congrFun this (i, j)
    · obtain ⟨q, -, hq⟩ := h l
      rw [hq]
      exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · intro h
    obtain ⟨⟨d0, nN⟩, -, inj, -⟩ := h 0
    have ne : analytic_germ_comparison_1 G ≠ 0 := fun z => by
      have := congrFun (congrFun (inj 1 (by rw [z]; simp [transform_matrix_polynomial])) ⟨0, by omega⟩) ⟨0, by omega⟩
      simp at this
    have cont_diff_at_smul_fderiv_apply := (h_loc_18418 N d ℂ _ G hG _).2 fun e => (h e).2.2.2.1
    have hs : ∀ j, (exists_character_of_lie_compatibility (N - (n + 1)) G j).IsHomogeneous (Sum.elim (fun _ => d) (fun _ => (N - (n + 1)) * (d - 1)) j) :=
      Sum.forall.2 ⟨hG, fun u => (o.gen N ℂ _ G).2.2.1 d _ hG u.1 u.2⟩
    obtain ⟨u, e, u0, hu⟩ := o.common_zero_eq_zero N ℂ _ ℂ (exists_character_of_lie_compatibility (N - (n + 1)) G) _ (RingHom.id ℂ) hs fun K _ ψ x hx => by
      have z := (((o.gen N ℂ _ (exists_character_of_lie_compatibility (N - (n + 1)) G)).1 K _ x).1.1 hx).2
      obtain ⟨ι, κ, g, -, g2⟩ := cont_diff_at_smul_fderiv_apply K _ x (((o.gen N ℂ _ G).1 K _ x).1.2 ⟨hx.1, fun j => z (.inl j)⟩)
      exact g2 ((eval₂_mul _ _).trans (mul_eq_zero_of_right _ (z (.inr (ι, κ)))))
    have cn := (h_arg_10929 N d ℂ _ G hG n a b e nN cont_diff_at_smul_fderiv_apply).1 ((h e).2.2.2.2.2 fun l => by
      have m := Ideal.mul_mem_left _ (C u⁻¹) (hu l)
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (show u ≠ 0 from u0), map_one, one_mul] at m
      obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := ((o.gen N ℂ _ (exists_character_of_lie_compatibility (N - (n + 1)) G)).2.1 _ hs).2.2 _ m e (isHomogeneous_X_pow l e)
      exact ⟨q, fun j => ⟨(bracket_quadratic_form_le j).1.totalDegree_le.trans (Nat.sub_le _ _), fun _ => trivial⟩, definable_formula_exists_arrays⟩)
    refine ⟨d0, ne, p1, p2, ?_, controlled_moving_frame_of_spanning_family o (eq ne) (((o.exists_ratio_generators s N d).2 ℂ _ p1).1) ⟨⟨hG, cont_diff_at_smul_fderiv_apply, e, cn⟩, (h_arg_11521 N d ℂ _ G hG _ cont_diff_at_smul_fderiv_apply).1 fun e => (h e).2.2.2.2.1⟩, ?_⟩
    · rw [eq ne]
      exact (finrank_range_le_card G).trans_eq (Fintype.card_fin _)
    · refine exists_complementary_rank_minor (fun α (r : Fin N × Fin N) => (∑ l, X (l, r.2) * pderiv (l, r.1) (analytic_germ_comparison_1 G)).coeff α) fun y hy => funext fun r => ?_
      exact congrFun (congrFun (inj (.of fun i j => y (i, j)) (MvPolynomial.ext _ _ fun α => (com_124 _ (fun _ => α) r).trans (hy α))) r.1) r.2
end ProjectiveVarieties_1.E
