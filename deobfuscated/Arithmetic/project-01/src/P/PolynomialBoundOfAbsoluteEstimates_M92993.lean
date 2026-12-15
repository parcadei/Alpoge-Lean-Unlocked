import P.FieldRangeLeOfRatiosGenerate_M86899
import P.DefinableVectorCombination_M22110
import P.HypersurfaceBoundOfJacobian_M59274
import P.EvalFrobeniusScaling_M24432
import P.ExistsMapOfAevalEqZeroIff_M70575

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.FieldOfDefinition
open MvPolynomial IntermediateField Set
open SmoothHypersurfaces_1.EffectiveForm_1 (bounded_family_relation NaturalScalarFamilyCondition)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing)

theorem irreducible_chart_of_comp {K L : Type} [Field K] [Field L] (φ : K →+* L) {m C N s r : ℕ} {κ : Fin C → K} {ξ : Fin N → K} {η : Fin s ⊕ Fin r → K} {f : Option (Fin r) → K}
    (h : IrreducibleChartCriterion m (φ ∘ κ) (φ ∘ ξ) (φ ∘ η) (φ ∘ f)) : IrreducibleChartCriterion m κ ξ η f := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, (map_ne_zero φ).1 c, fun o => ⟨(SmoothHypersurfaces_1.EffectiveForm_1.vanishing_of_many_curve_points_2.hypersurface_bound_of_jacobian φ _).1 ?_, (SmoothHypersurfaces_1.EffectiveForm_1.vanishing_of_many_curve_points_2.valuation_eval_degree_bound φ).1 ?_⟩, fun o => (SmoothHypersurfaces_1.EffectiveForm_1.vanishing_of_many_curve_points_2.valuation_eval_degree_bound φ).1 ?_⟩
  · rw [Sum.comp_elim]
    exact (d o).1
  · rw [Sum.comp_elim]
    exact (d o).2
  · rw [Sum.comp_elim]
    exact e o
theorem ratio_generator_comp {K L : Type} [Field K] [Field L] (φ : K →+* L) {C : ℕ} (N : ℕ) (κ : Fin C → K) (e : ℕ → K) (i : ℕ) : field_range_le_of_ratios_generate N (φ ∘ κ) (φ ∘ e) i = φ ∘ field_range_le_of_ratios_generate N κ e i :=
  funext fun j => by simp [field_range_le_of_ratios_generate]

theorem polynomial_bound_of_absolute_estimates (up : UniformPoints_1.SubobjectUltraproduct) : UniformPoints_1.field_polynomial_extension_property := by
  rintro ⟨c, hc, H⟩
  refine ⟨c, hc, fun σ k _ _ _ K L _ _ _ _ j m C N s r κ ξ η f _ l adjoin_bound_of_polynomial_relation Ω _ _ ρ e homogeneous_system_of_integral_extension id => ?_⟩
  obtain ⟨top, tb, ind, hy, valuation_eq_uniformizer_pow_2⟩ := adjoin_bound_of_polynomial_relation
  obtain ⟨F, _, _, cl, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, matrix_reduction_of_auxiliary_bounds, hS⟩ := small ((countable_range κ).union (countable_range (ρ ∘ e)))
  obtain ⟨_, _⟩ := tow F k K
  obtain ⟨_, _⟩ := tow F k L
  choose infinite_place_bounds_1 h_loc_24655 using fun i => hS (Or.inl (mem_range_self i))
  obtain ⟨Ω₀, _, h_arg_9176, ρ₀, e₀, eval_product_coeff_relation⟩ := mat_100 ρ (algebraMap F k) e fun n => hS (Or.inr (mem_range_self n))
  clear hS
  obtain rfl : κ = algebraMap F k ∘ infinite_place_bounds_1 := funext fun i => (h_loc_24655 i).symm
  obtain ⟨K₀, _, _, iK, h_loc_230, rfl, complex_coordinates_belong_to_neighborhood, -⟩ := gen F η
  obtain ⟨L₀, _, _, iL, h_loc_13854, rfl, -, h_arg_10590⟩ := gen F ξ
  have e1 : ∀ (W : IntermediateField F L) i, (algebraMap k L ∘ algebraMap F k ∘ infinite_place_bounds_1) i ∈ W := fun W i => by
    have := W.algebraMap_mem (infinite_place_bounds_1 i)
    rwa [IsScalarTower.algebraMap_apply F k L] at this
  obtain ⟨j₀, hj⟩ := factorial_mem_prime_of_log_norm_bound ((j.restrictScalars F).comp iK) iL complex_coordinates_belong_to_neighborhood fun o => normalized_power_in_adjoin (hy.2.2.2.1 o).2 _ (Sum.rec (e1 _) fun i => ⟨h_loc_13854 i, rfl⟩)
  choose f₀ lie_generators_eq_smul using fun o => normalized_power_in_adjoin (hy.2.2.2.2 o) ((j.restrictScalars F).comp iK).fieldRange (Sum.rec (e1 _) fun i => ⟨h_loc_230 i, rfl⟩)
  obtain rfl : f = iK ∘ f₀ := funext fun o => (j.injective (lie_generators_eq_smul o)).symm
  have hy₀ : IrreducibleChartCriterion m (algebraMap F L₀ ∘ infinite_place_bounds_1) h_loc_13854 (j₀ ∘ h_loc_230) (j₀ ∘ f₀) := irreducible_chart_of_comp (iL : L₀ →+* L) (by
    rw [show (iL : L₀ →+* L) ∘ algebraMap F L₀ ∘ infinite_place_bounds_1 = algebraMap k L ∘ algebraMap F k ∘ infinite_place_bounds_1 from funext fun i => (iL.commutes _).trans (IsScalarTower.algebraMap_apply F k L _),
      show (iL : L₀ →+* L) ∘ j₀ ∘ h_loc_230 = j ∘ iK ∘ h_loc_230 from funext fun i => hj _, show (iL : L₀ →+* L) ∘ j₀ ∘ f₀ = j ∘ iK ∘ f₀ from funext fun i => hj _]
    exact hy)
  have h_loc_6807 : IsTranscendenceBasis F (h_loc_230 ∘ .inr) := transcendence_basis_of_algebraic_generators (algebraic_independent_of_comp (K := k) iK tb.1) complex_coordinates_belong_to_neighborhood fun o =>
    algebraic_of_polynomial_data (y := Sum.elim (algebraMap F K₀ ∘ infinite_place_bounds_1) (h_loc_230 ∘ .inr)) ((SmoothHypersurfaces_1.EffectiveForm_1.vanishing_of_many_curve_points_2.hypersurface_bound_of_jacobian (j₀ : K₀ →+* L₀) _).1 (by
      rw [Sum.comp_elim, show (j₀ : K₀ →+* L₀) ∘ algebraMap F K₀ ∘ infinite_place_bounds_1 = algebraMap F L₀ ∘ infinite_place_bounds_1 from funext fun i => j₀.commutes _]
      exact (hy₀.2.2.2.1 o).1)) _ (Sum.rec (fun i => IntermediateField.algebraMap_mem _ (infinite_place_bounds_1 i)) fun i => subset_adjoin F _ (mem_range_self i))
  have fr : UniformBounds_1.IndependentTriple k iK := ⟨top_le_iff.1 (top ▸ adjoin.mono _ _ _ (range_comp_subset_range _ _)), tb.cardinalMk_eq_trdeg.symm.trans h_loc_6807.cardinalMk_eq_trdeg⟩
  have h_loc_8936 : AlgebraicIndependent F fun i => f₀ (some i) / f₀ none := algebraic_independent_of_comp (K := k) iK (by
    rw [show (iK ∘ fun i => f₀ (some i) / f₀ none) = fun i => (iK ∘ f₀) (some i) / (iK ∘ f₀) none from funext fun i => map_div₀ iK _ _]
    exact ind)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap F L₀).injective
  have : CharZero Ω₀ := h_arg_9176.charZero
  have e2 : ∀ i P, aeval (field_range_le_of_ratios_generate N (algebraMap F k ∘ infinite_place_bounds_1) (ρ ∘ e) i) (map (algebraMap F k) P) = algebraMap F k (aeval (field_range_le_of_ratios_generate N infinite_place_bounds_1 (ρ₀ ∘ e₀) i) P) := fun i P => by
    rw [eval_product_coeff_relation, ratio_generator_comp]
    exact aeval_map_comp k (Algebra.ofId F k) _ P
  obtain ⟨n, hn, P, prime_measure_cutoff, bounded_bilinear_relation_complexity, hP⟩ := H σ F K₀ L₀ j₀ m C N s r infinite_place_bounds_1 h_loc_13854 h_loc_230 f₀ (exists_map_of_aeval_eq_zero_iff L₀) l ⟨complex_coordinates_belong_to_neighborhood, h_loc_6807, h_loc_8936, hy₀, fun o p => valuation_eq_uniformizer_pow_2 o (up F k K K₀ iK cl fr _ _ m _ p)⟩ Ω₀ ρ₀ e₀
    (UniformBounds_1.FilteredSubspaces.torus_realization_of_algebra_hom h_arg_9176.toRatAlgHom homogeneous_system_of_integral_extension) fun i P p => (map_eq_zero (algebraMap F k)).1 ((e2 i P).symm.trans (id i (show aeval (iL ∘ h_loc_13854) (map (algebraMap F k) P) = 0 by
      rw [aeval_map_comp, show aeval h_loc_13854 P = 0 from p, map_zero])))
  refine ⟨n, hn, map (algebraMap F k) P, fun p => prime_measure_cutoff ((map_eq_zero iL).1 ((aeval_map_comp k iL h_loc_13854 P).symm.trans p)), ?_, fun i p => (e2 i P).trans ?_⟩
  · exact (Finset.sup_mono (support_map_subset _ P)).trans bounded_bilinear_relation_complexity
  · exact (map_eq_zero _).2 (hP i p)
end UniformPoints_1.FieldOfDefinition
