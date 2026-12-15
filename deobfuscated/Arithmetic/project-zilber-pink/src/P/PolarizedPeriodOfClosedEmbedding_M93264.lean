import P.ExistsRatioGenerators_M51359

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.period_block_projection
open SiegelGeometry Matrix MvPolynomial differentiable_function_integral_estimate
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart Le con_101 valuation_comparison_of_relations le_expansion exp_bound_mono exp_iterate_add)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] is_admissible_matrix.co PolynomialMatrix_4.E
variable (g_of_lefschetz_and_symmetric_operators : polynomial_pair_relation) (symmetric_shear_conjugation : F.frame_zilber_pink_height_bound) (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) {j M M' R v : ℕ} (h_loc_15100 : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (hM : 0 < M') (combine_algebra_blocks : ThetaMonodromyCriterion g r M' (relation_witness_subsets g M'))
  (eq : matrix_representation_condition g r M' R) (c0 : 8 * M' ^ 2 ≤ R) {π : Fin j → is_admissible_complex_matrix (g * j) (r * j) M' → is_admissible_complex_matrix g r M'}
  (hπ : ∀ p : Fin j → WittCoordinateLift (g + r), (∀ i, p i ∈ theta_coordinate_value_pow_four_transform g r) →
    block_diagonal_adjoint j p ∈ theta_coordinate_value_pow_four_transform (g * j) (r * j) ∧ ∀ k, co M' (block_diagonal_adjoint j p) k = ∏ i, co M' (p i) (π i k))
  {ι : is_admissible_complex_matrix g r M → is_admissible_complex_matrix g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {c₀ : is_admissible_complex_matrix g r M} {I : Fin v → is_admissible_complex_matrix g r M}
include hπ in
theorem frame_representative_product_formula {p : Fin j → WittCoordinateLift (g + r)} {c : is_admissible_complex_matrix g r M'} (hp : ∀ i, p i ∈ theta_coordinate_value_pow_four_transform g r ∧ co M' (p i) c ≠ 0) :
    co M' (block_diagonal_adjoint j p) = (∏ i, co M' (p i) c) • fun k => ∏ i, F.exists_intermediate_field_with_indep_generators (co M') c (p i) (π i k) := funext fun k => by
  rw [(hπ p fun i => (hp i).1).2, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (hp i).2).symm
theorem polarized_period_of_closed_embedding (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {Z : ℕ} (h : ClosedProjectiveEmbedding f Z (2 ^ Z)) : PolarizedPeriodData Z f :=
  ⟨(p1 σ f _ _ h).1, fun m => by exact_mod_cast (p1 σ f _ _ h).2 m⟩
include g_of_lefschetz_and_symmetric_operators symmetric_shear_conjugation p1 h_loc_15100 hM combine_algebra_blocks eq c0 hπ hι
theorem elim {δ R₀ : ℕ} {V : Set (WittCoordinateLift (g + r))} {W : Set (WittCoordinateLift (g * j + r * j))} (is_adic_complete_span_singleton : is_relative_polynomial_zero_locus (theta_coordinate_value_pow_four_transform g r) (co M) Set.univ δ V)
    (bounded_projection_weight : is_relative_polynomial_zero_locus (theta_coordinate_value_pow_four_transform (g * j) (r * j)) (co M') Set.univ δ W) (evr_100 : δ + 1 ≤ R₀) (blm_100 : (δ + 1) ^ Fintype.card (is_admissible_complex_matrix g r M) ≤ R₀)
    (def_100 : (δ + 1) ^ Fintype.card (is_admissible_complex_matrix (g * j) (r * j) M') ≤ R₀) (c1 : R₀ * R₀ + R₀ * R₀ + j * v ≤ R)
    (c2 : j * Fintype.card (is_admissible_complex_matrix g r M') + 1 ≤ R) (curve_point_vanishing_of_fiber_hypotheses : (j + 1) * R₀ ≤ R) (K : Subfield ℂ) [Countable K] [IsAlgClosed K]
    (polynomial_family_relation_of_det_bound : ∀ p : Fin j → WittCoordinateLift (g + r), (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) → block_diagonal_adjoint j p ∈ W →
      ¬ AlgebraicIndependent K fun x : Fin j × Fin v => F.exists_intermediate_field_with_indep_generators (co M) c₀ (p x.1) (I x.2)) :
    ∃ Φ, (matrix_function_bound ((2 ^ E 2 R + 2 ^ E 2 R + 1) ^ (E 2 R + 1) ^ R * E 2 R) Φ ∧ ∃ y, Φ y ≠ 0) ∧ ∀ p : Fin j → WittCoordinateLift (g + r),
      (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) → block_diagonal_adjoint j p ∈ W → Φ (fun x : Fin j × Fin v => F.exists_intermediate_field_with_indep_generators (co M) c₀ (p x.1) (I x.2)) = 0 := by
  classical
  have definable_coordinate_bounds : ∀ T k, F.exists_intermediate_field_with_indep_generators (co M) c₀ T k = F.exists_intermediate_field_with_indep_generators (co M') (ι c₀) T (ι k) := fun T k => by simp only [F.exists_intermediate_field_with_indep_generators, hι]
  have sV : V ⊆ theta_coordinate_value_pow_four_transform g r := by obtain ⟨_, -, rfl⟩ := is_adic_complete_span_singleton; exact fun _ h => h.1
  obtain ⟨μ, m1, n, e, a, 𝒢, g1, g2⟩ := exists_finite_polynomial_system is_adic_complete_span_singleton evr_100 blm_100
  obtain ⟨μ', h_loc_5042, n', e', a', 𝒢', backward_orbit_level_compatibility, h_loc_24544⟩ := exists_finite_polynomial_system bounded_projection_weight evr_100 def_100
  have cd : Fintype.card ((Fin μ ⊕ Fin μ') ⊕ Fin j × Fin v) ≤ R := by simp; omega
  obtain ⟨s, s1, s2⟩ := exists_finite_period_cover ((Fin μ ⊕ Fin μ') ⊕ Fin j × Fin v) (E 2 R)
  obtain ⟨⟨P, x1, deformed_anticommutator⟩, cubic_parameter_bound⟩ := matrix_function_bound_prod_nonzero (d := E 2 R)
    (s.filter fun f => PolarizedPeriodData (E 2 R) f ∧ ∃ y, aeval (Sum.elim (Sum.elim a a') y) f ≠ 0)
    (f := fun f y => aeval (Sum.elim (Sum.elim a a') y) f) fun f h => ⟨by
      convert matrix_function_bound_of_aeval (Finset.mem_filter.1 h).2.1.1 (Sum.map (Sum.elim a a') id) using 4 with y k
      ext k; cases k <;> rfl, (Finset.mem_filter.1 h).2.2⟩
  refine ⟨_, ⟨⟨P, x1.trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (s1.trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by positivity) cd))))), deformed_anticommutator⟩, cubic_parameter_bound⟩, fun p hp hW => ?_⟩
  have hp' : ∀ i, p i ∈ theta_coordinate_value_pow_four_transform g r ∧ co M' (p i) (ι c₀) ≠ 0 := fun i => ⟨sV (hp i).1, hι _ _ ▸ (hp i).2⟩
  have local_pair_relation : R₀ ≤ R := le_trans (by nlinarith) curve_point_vanishing_of_fiber_hypotheses
  have pr : ∀ {q : Fin j → WittCoordinateLift (g + r)}, (∀ i, q i ∈ theta_coordinate_value_pow_four_transform g r ∧ co M' (q i) (ι c₀) ≠ 0) →
      HomogeneousEliminationData (co M' (block_diagonal_adjoint j q)) fun k => ∏ i, F.exists_intermediate_field_with_indep_generators (co M') (ι c₀) (q i) (π i k) := fun {q} h =>
    have := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => (h i).2
    ⟨_, inv_ne_zero this, by rw [frame_representative_product_formula hπ h, smul_smul, inv_mul_cancel₀ this, one_smul]⟩
  rcases exists_ratio_generators g_of_lefschetz_and_symmetric_operators symmetric_shear_conjugation h_loc_15100 hM combine_algebra_blocks eq c0 (β := Empty) cd (by simpa using c2) K (ι c₀) (Sum.elim a a')
    (fun x : Fin j × Fin v => F.exists_intermediate_field_with_indep_generators (co M) c₀ (p x.1) (I x.2)) Empty.elim hp' with ⟨F, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ | ⟨y, b', p', h1, h2, h3, -⟩
  · exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨s2 F (polarized_period_of_closed_embedding p1 f1), polarized_period_of_closed_embedding p1 f1, map_ring_bifiltration_exp_mul_exp⟩) f2
  have n0 : ∀ i, co M (p' i) c₀ ≠ 0 := fun i => hι _ _ ▸ (h2 i).2
  refine absurd ?_ (polynomial_family_relation_of_det_bound p' (fun i => ⟨(g2 _ (h2 i).1 _ (homogeneous_coordinate_ratios _ (n0 i))).2 fun F hF => ?_, n0 i⟩)
    ((h_loc_24544 _ (hπ p' fun i => (h2 i).1).1 _ (pr h2)).2 fun F hF => ?_))
  · refine Eq.subst (motive := fun y : Fin j × Fin v → ℂ => AlgebraicIndependent K y) (funext fun x => ?_) h1
    have key := (h3 _ (SmoothHypersurfaces_1.fg_adjoin_and_is_transcendence_basis ((complex_function_degree_condition.exists_complex_lattice_realization (Sum.inl (Sum.inr x))).mono (by omega))
      ((complex_function_degree_condition.exists_complex_lattice_realization (Sum.inr (Sum.inr (x.1, ι (I x.2))))).mono (by omega)) (by omega)))
    simp only [optional_place_transition, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact (sub_eq_zero.1 (key (sub_eq_zero.2 (definable_coordinate_bounds _ _)))).trans (definable_coordinate_bounds _ _).symm
  · have := (g2 _ (hp' i).1 _ (homogeneous_coordinate_ratios _ (hp i).2)).1 (hp i).1 F hF
    simp only [definable_coordinate_bounds] at this ⊢
    have key := h3 _ (SmoothHypersurfaces_1.comp (d := 1) (g1 F hF) (e := fun x => Sum.elim (fun l => x (Sum.inl (Sum.inl (Sum.inl l))))
      fun l => x (Sum.inr (Sum.inr (i, ι (e l))))) (fun k => by cases k <;> exact complex_function_degree_condition.exists_complex_lattice_realization _) (by omega) local_pair_relation)
    simp only [optional_place_transition, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact key this
  · have key := h3 _ (SmoothHypersurfaces_1.comp (d := j + 1) (backward_orbit_level_compatibility F hF) (e := fun x => Sum.elim (fun l => x (Sum.inl (Sum.inl (Sum.inr l))))
      fun l => ∏ i, x (Sum.inr (Sum.inr (i, π i (e' l))))) (fun k => by
        cases k
        exacts [(complex_function_degree_condition.exists_complex_lattice_realization _).mono (by omega), (complex_function_degree_condition.witt_filtration_finset_prod _ fun _ => complex_function_degree_condition.exists_complex_lattice_realization _).mono (by simp)]) curve_point_vanishing_of_fiber_hypotheses local_pair_relation)
    simp only [optional_place_transition, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact key ((h_loc_24544 _ (hπ p fun i => (hp' i).1).1 _ (pr hp')).1 hW F hF)
end is_admissible_matrix.period_block_projection
