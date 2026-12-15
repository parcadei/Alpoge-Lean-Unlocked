import P.InseparableResidueComparison_M45289
import P.IsTranscendenceBasisSumElim_M77585
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1
open Filter hiding map
namespace ProjectiveVarieties_1.E
open continuous_derivative_condition_5

theorem continuous_derivative_condition_5.prime_specialization_of_uniformizer (o : ReductionAndAtlasHypotheses) (wd : dedekind_arithmetic_condition_11) (trace_mul_nilpotent_eq_zero : eventual_polynomial_filtration_base_change) {s N n d a b T : ℕ} (y : Fin T → ℂ) (G : Fin (s + 1) → is_polynomial_map N (Subfield.closure (Set.range y)))
    (hG : ∀ j, (G j).IsHomogeneous d) (hn : n + 1 ≤ N) (g : cone_transform_condition n d a b (analytic_germ_comparison_1 G)) : ∃ k, polynomial_map_bounds_at n a b k (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap _ ℂ) G) y := by
  have exi_145 := fun T f => den y (T := T) f
  generalize Subfield.closure (Set.range y) = K at G hG g exi_145
  obtain ⟨-, -, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, -⟩ := o.analytic_germ_comparison_1 s N d K G hG
  obtain ⟨α, hα⟩ := ne_zero_iff.1 g.ne
  have ge : gen G = gen (exists_ratio_generators d (analytic_germ_comparison_1 G)) := le_antisymm
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Submodule.span_subset_span K _ _ ((Submodule.smul_mem_iff _ hα).1 (transpose_mul_form_eq_form_mul α j))))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun β => Submodule.span_subset_span K _ _ (projection_eq_of_bracket_eq_zero β)))
  obtain ⟨⟨-, cont_diff_at_smul_fderiv_apply, coeff_add_2⟩, sp, -⟩ := g.nice
  rw [← ge] at coeff_add_2 sp
  obtain ⟨T₁, e', γ, f₁, h₁⟩ := trace_mul_nilpotent_eq_zero N n d a b K _ G hn ⟨hG, (o.smooth N _ K _ _ _ G 1 (ge.trans (o.move N K _ 1).1.symm)).2 cont_diff_at_smul_fderiv_apply, coeff_add_2⟩
  obtain ⟨P, P', pp, on⟩ := is_transcendence_basis_sum_elim (S := {x | power_series_evaluation_condition (gen G) (algebraMap K (AlgebraicClosure K)) x}) (sp _ _)
  obtain ⟨ψ⟩ : Nonempty (AlgebraicClosure K →ₐ[K] ℂ) := ⟨IsAlgClosed.lift⟩
  choose S complexity_functional_splitting hS using fun t : AlgebraicClosure K => compare_compatible_matrix_images ((Algebra.IsIntegral.isIntegral (R := K) t).map ψ)
  have fin : (T₁ ∪ ⋃ u : Fin N × Fin N, S (P u.1 u.2) ∪ S (P' u.1 u.2)).Finite := f₁.union (Set.finite_iUnion fun u => (complexity_functional_splitting _).union (complexity_functional_splitting _))
  obtain ⟨U, u0, hU⟩ := exi_145 _ fin
  obtain ⟨k, ⟨⟨shifted_commutator_sandwich_eq_zero, mul_106⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩, connected_invariant_open_comparison⟩ := (((h₁.and (eventually_ge_atTop e')).and ((wd _ U 0).2.1.and ((eventually_all_finite fin).2 fun t m =>
    (hU t m).elim fun Q q => (wd _ Q 0).2.1.mono fun k w => (⟨Q, w, q⟩ : EffectiveForm_1.Val k y (aeval y U * t))))).and
      (eventually_all.2 fun u : Fin N × Fin N => (hS (P u.1 u.2)).and (hS (P' u.1 u.2)))).exists
  refine ⟨k, _, u0, ⟨U, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, rfl⟩, ⟨e', mul_106, _, shifted_commutator_sandwich_eq_zero ℂ _ _ (Set.image_subset_iff.2 fun t m => scaled_product_le_scaled_sq t (.inl m))⟩, P.map ψ, P'.map ψ,
    by rw [← Matrix.map_mul, pp, Matrix.map_one _ (map_zero ψ) (map_one ψ)], fun i => ⟨fun j => ?_, fun j => ⟨?_, ?_⟩⟩⟩
  · exact (eval_map _ _ _).trans ((comp_aeval_apply (P i) ψ (G j)).symm.trans ((congrArg ψ ((on i).2 _ (Ideal.subset_span ⟨j, rfl⟩))).trans (map_zero ψ)))
  · exact (connected_invariant_open_comparison (i, j)).1.imp fun c h => ⟨fun l => (h.1 l).elim fun t m => m.2 ▸ scaled_product_le_scaled_sq t (.inr (Set.mem_iUnion.2 ⟨(i, j), .inl m.1⟩)), h.2⟩
  · exact (connected_invariant_open_comparison (i, j)).2.imp fun c h => ⟨fun l => (h.1 l).elim fun t m => m.2 ▸ scaled_product_le_scaled_sq t (.inr (Set.mem_iUnion.2 ⟨(i, j), .inr m.1⟩)), h.2⟩

theorem continuous_derivative_condition_5.exists_prime_le_of_derivative_det_not_mem {N T d : ℕ} {J : Type} (y : Fin T → ℂ) (G : J → is_polynomial_map N ℂ) (im : ∀ j, GeneratedFunctionAlgebra (exists_uniform_residue_bound y) d (G j)) :
    ∃ G₀ : J → is_polynomial_map N (Subfield.closure (Set.range y)), eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap _ ℂ) G₀ = G := by
  have : ∀ j, G j ∈ Set.range (map (algebraMap (Subfield.closure (Set.range y)) ℂ)) := fun j => mem_range_map_iff_coeffs_subset.2 fun c m => by
    obtain ⟨α, -, q⟩ := mem_coeffs_iff.1 m
    have z := (im j).2 α
    rw [← q] at z
    refine ⟨⟨c, z.elim (fun z => ?_) fun z => Subfield.subset_closure z⟩, rfl⟩
    rw [z]
    exact zero_mem _
  choose G₀ h using this
  exact ⟨G₀, _root_.funext h⟩

theorem continuous_derivative_condition_5.exists_iterate_stable_prime_subset (o : ReductionAndAtlasHypotheses) (wd : dedekind_arithmetic_condition_11) (gi : cone_transform_iff_weighted_fiber_estimates) (trace_mul_nilpotent_eq_zero : eventual_polynomial_filtration_base_change) {s N n d a b T : ℕ} (y : Fin T → ℂ) (G : Fin (s + 1) → is_polynomial_map N ℂ)
    (ap : ∀ e, WeightedFiberEstimate n d a b e G) (im : ∀ j, GeneratedFunctionAlgebra (exists_uniform_residue_bound y) d (G j)) : ∃ k, polynomial_map_bounds_at n a b k G y := by
  obtain ⟨⟨-, hn⟩, ho, -⟩ := ap 0
  have g := (gi s N n d a b G ho).2 ap
  obtain ⟨G₀, e⟩ := exists_prime_le_of_derivative_det_not_mem y G im
  have hG : ∀ j, (G₀ j).IsHomogeneous d := fun j => IsHomogeneous.of_map (algebraMap _ ℂ).injective (by
    have := ho j
    rw [← e] at this
    exact this)
  have p := (o.analytic_germ_comparison_1 s N d _ G₀ hG).2.2.2.2.2.2.1 ℂ (algebraMap _ ℂ)
  rw [e] at p
  rw [← p] at g
  rw [← e]
  exact prime_specialization_of_uniformizer o wd trace_mul_nilpotent_eq_zero y G₀ hG hn (((o.finite_field_condition_2 s N n d a b _ (analytic_germ_comparison_1 G₀)).2 ℂ _).1 g)

theorem integral_chain_completeness : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → cone_transform_iff_weighted_fiber_estimates → eventual_polynomial_filtration_base_change → MonotoneChainCompleteness modular_divisibility_pair_condition := by
  intro o e gi trace_mul_nilpotent_eq_zero D
  unfold modular_divisibility_pair_condition
  rcases Classical.em (∀ e, WeightedFiberEstimate D.n D.d D.a D.b e D.G) with ap | ap
  · rcases Classical.em (∀ j, GeneratedFunctionAlgebra (exists_uniform_residue_bound D.y) D.d (D.G j)) with im | im
    · obtain ⟨k, h⟩ := exists_iterate_stable_prime_subset o e.polynomial_family_condition_14 gi trace_mul_nilpotent_eq_zero D.y D.G ap im
      exact ⟨k, fun _ _ _ => h⟩
    · exact ⟨0, fun _ _ q => absurd q im⟩
  · obtain ⟨k, h⟩ := not_forall.1 ap
    exact ⟨k, fun _ q => absurd (q k le_rfl) h⟩

end ProjectiveVarieties_1.E
