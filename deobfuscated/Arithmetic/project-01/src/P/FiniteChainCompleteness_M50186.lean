import P.InseparableResidueComparison_M45289
import P.PowMulMemOfSpanMulLe_M71501

set_option autoImplicit false
noncomputable section

open MvPolynomial SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1
open Filter hiding map

namespace ProjectiveVarieties_1.E
theorem finite_chain_completeness : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → cone_transform_iff_weighted_fiber_estimates → field_valuation_estimate → dedekind_prime_ideal_condition_1 → dedekind_divisibility_condition → local_expansion_over_valuation_subrings → MonotoneChainCompleteness modular_divisibility_bound_1 := by
  rintro o option_elim_comp_1 gi integral_and_residue_independent scaled_matrix_product_expansion tr fib ⟨s, N, n, d, a, b, e, T, G, y, g₀⟩
  by_cases h : ∀ e, WeightedFiberEstimate n d a b e G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ u => (hk (u k le_rfl)).elim⟩
  by_cases norm_bound_operator_action : 0 < a ∧ 0 < b
  swap
  · exact ⟨0, fun _ u => (norm_bound_operator_action u).elim⟩
  by_cases gc : coordinate_polynomial_bound (exists_uniform_residue_bound y) (N - (n + 1)) e (analytic_germ_comparison_1 G)
  swap
  · exact ⟨0, fun _ _ _ u => (gc u).elim⟩
  have exists_iterate_stable_prime_subset := (gi s N n d a b G (h 0).2.1).2 h
  obtain ⟨K, _, _, _, z, rfl, top⟩ := curve_critical_locus_bound.gen y
  have en : ∀ S : Set K, 0 ∈ S → Set.range z ⊆ S → exists_uniform_residue_bound (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' S := by
    rintro S s0 l _ (rfl | ⟨i, rfl⟩)
    · exact ⟨0, s0, map_zero _⟩
    · exact ⟨z i, l ⟨i, rfl⟩, rfl⟩
  obtain ⟨F, exists_valuation_comparison_family⟩ : ∃ F : matrix_coordinate_polynomial s N K, map (algebraMap K ℂ) F = analytic_germ_comparison_1 G := by
    choose c _ hc using fun α => en Set.univ trivial (Set.subset_univ _) (gc.1 α)
    refine ⟨∑ α ∈ (analytic_germ_comparison_1 G).support, monomial α (c α), ?_⟩
    simp only [map_sum, map_monomial, hc]
    exact (as_sum _).symm
  suffices ∀ᶠ k in atTop, ∀ E, ∃ p ≤ k, ∃ τ : Fin p → ℂ, has_bounded_period_chart_presentation E k (algebraMap K ℂ ∘ z) τ ∧ TranslatedFrame k (analytic_germ_comparison_1 G) (algebraMap K ℂ ∘ z) τ from
    this.exists.imp fun k u E _ _ _ => u E
  rw [← exists_valuation_comparison_family] at exists_iterate_stable_prime_subset gc ⊢
  have symmetric_shear_conjugation := ((o.finite_field_condition_2 s N n d a b K F).2 ℂ _).1 exists_iterate_stable_prime_subset
  obtain ⟨p, m, τ, π, g, definable_formula_forall_of_reindex, pair_eq_code_of_equality, ga, fr⟩ := fib s N n d a b K F {Set.range z} norm_bound_operator_action.1 norm_bound_operator_action.2 symmetric_shear_conjugation (Set.finite_singleton _) fun T t O _ l => by
    subst t
    exact ⟨F, 1, (integral_and_residue_independent s N _ d e K ℂ _ F symmetric_shear_conjugation.multiadditive_extension).2 O _ (en O (zero_mem O) l) gc, (o.matrix_action_on_polynomial s N _ _).1.symm⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AlgebraicClosure K →+* ℂ, ψ.comp (algebraMap K _) = algebraMap K ℂ := ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩
  have e1 : matrix_action_on_polynomial (g.val.map ψ) (map (algebraMap K ℂ) F) = map ψ (matrix_action_on_polynomial g.val (map (algebraMap K _) F)) := by
    rw [((o.matrix_action_on_polynomial s N _ _).2.2.2.2.2.1 ℂ ψ).1, MvPolynomial.map_map, hψ]
  have a1 := eventually_all.2 fun i => eventually_all.2 fun j => ((option_elim_comp_1.sized _ ℂ (algebraMap K ℂ ∘ z) _).2 (curve_critical_locus_bound.hypersurface_bound_of_jacobian (K := K) ψ
    (fun a => (RingHom.congr_fun hψ a).symm ▸ curve_critical_locus_bound.pow_mul_mem_of_span_mul_le (algebraMap K ℂ) (top.ge trivial)) (Algebra.IsAlgebraic.isAlgebraic (g.val i j)))).1
  have a2 := (eventually_all_finite (curve_critical_locus_bound.fin _)).2 (Set.forall_mem_range (p := fun c => ∀ᶠ b in atTop, NaturalScalarFamilyCondition b (algebraMap K ℂ ∘ τ) (ψ c)).2 fun α =>
    ((option_elim_comp_1.sized _ ℂ (algebraMap K ℂ ∘ τ) _).2 (curve_critical_locus_bound.hypersurface_bound_of_jacobian ψ (fun a => hψ ▸ curve_critical_locus_bound.pow_mul_mem_of_span_mul_le ψ a.2) (ga α))).1)
  filter_upwards [eventually_ge_atTop p, scaled_matrix_product_expansion _ K p m z τ π top definable_formula_forall_of_reindex pair_eq_code_of_equality fun O o => by simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O o,
    a1, a2] with k l c u v E
  exact ⟨p, l, _, (tr _ K ℂ _ E k p z _).2 ⟨τ, rfl, c E⟩, g.val.map ψ, g⁻¹.val.map ψ, by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero ψ) (map_one ψ)], u,
    fun α => by rw [e1, coeff_map]; exact v _ ⟨α, rfl⟩⟩
end ProjectiveVarieties_1.E
