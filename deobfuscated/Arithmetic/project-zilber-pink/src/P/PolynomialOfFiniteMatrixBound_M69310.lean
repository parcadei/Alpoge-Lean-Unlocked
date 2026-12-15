import P.ArithmeticCompatibility_M13139
import P.ExistsFiniteFiberOffExceptionalSet_M59628

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticMatrix.J
open finite_scale_index ArithmeticMatrix.L PeriodDomainRepresentation SiegelGeometry.F Matrix Metric MvPolynomial
open SiegelGeometry (HomogeneousEliminationData complex_family_growth)
open is_admissible_matrix (bounded_doubled_coordinates laurent_series_compatible homogeneous_ideal_vanishes_smul)
open is_admissible_matrix.N (closed_subset mem_of_closed_of_elimination polarization_symm monomial_formula_reindex)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} {κ κ' S : Type} (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (h3 : 3 ∣ M)
include a x₀ height_bound_of_valuation_bounds l1 h3
omit height_bound_of_valuation_bounds l1 h3
theorem _root_.AlgebraicPolynomials.polynomial_of_finite_matrix_bound {infinite_place_bounds_1 : ℕ} (lb : AlgebraicPolynomials.ArithmeticCompatibility infinite_place_bounds_1) (y₀ : FiberAnalyticHypotheses) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (matrix_condition_of_fiber_hypotheses : finite_cover_by_compatible_pairs) (matrix_condition_of_embedding_and_fiber : valuation_extension_finite_matrix_condition) : AlgebraicPolynomials.infinite_place_polynomial_bound infinite_place_bounds_1 := fun am height_bound_of_valuation_bounds _ l1 exi_119 local_congruence_of_intertwining period_lattice_transform al two ju cn => by
  have key : ∀ g, differentiable_function_integral_estimate.arithmetic_index_condition infinite_place_bounds_1 g fun M => ∀ r 𝔲 (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲), 3 ∣ M → ∀ (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ] (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) 𝒯,
      B.D.Base M θ 𝒯 → _ ∧ _ := fun g => differentiable_function_integral_estimate.arithmetic_index_condition.mono (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (lb.good g) (al g)) (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (local_congruence_of_intertwining g) (period_lattice_transform g)) (ju g)))
      fun M M0 ⟨⟨⟨c₀, 𝒯, hg⟩, al⟩, ⟨local_congruence_of_intertwining, period_lattice_transform⟩, ju⟩ r 𝔲 D h3 B κ _ θ h_arg_14064 hb => show (∀ V (ε : ℝ), Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios D.θ θ)) V → 0 < ε →
        ∃ C : ℝ, ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios D.θ θ)) (map_aeval_eq_zero_of_ker_le M 𝔲 p) = k ∧
          is_admissible_matrix.galois_equivariant_correspondence_growth.bounded_lift_relation 𝔲 N s.1 p.1 ∧ ScaleDominates B.E N (B.image_kernel_factorizations p) (B.image_kernel_factorizations s)) → (∀ p ∈ F, ∀ q ∈ F, HomogeneousEliminationData (exists_generators_with_coordinate_ratios D.θ θ p) (exists_generators_with_coordinate_ratios D.θ θ q) → p = q) →
          C * N ^ ε < F.card → ∃ p ∈ F, theta_locus_at (B.X r) (exists_generators_with_coordinate_ratios D.θ θ) (map_aeval_eq_zero_of_ker_le M 𝔲) V p) ∧ DistinctProjectiveOrbit (B.X r) (exists_generators_with_coordinate_ratios D.θ θ) (map_aeval_eq_zero_of_ker_le M 𝔲) (BoundedCoefficientFamily M) by
    obtain ⟨c₁, PP, c1, R⟩ := x₀.red B.D
    have c0 := lt_min hg.red.1 c1
    have red : ∀ z ∈ B.X r, ∃ γ, laurent_series_compatible γ ∧ ∃ δ ∈ B.D.norm_kronecker_eq_mul 3, ReductionCompatible PP (min c₀ c₁) (aeval_preserves_congruence γ δ z) := fun z h =>
      let ⟨γ, u, v⟩ := (a.l.continuous_group_condition g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => is_admissible_matrix.N.valuation_family_coefficient_transfer c0 (min_le_left _ _)) _ h.1
      let ⟨δ, d, P, m, y, χ, w⟩ := R _ h.2
      ⟨γ, u, δ, d, v, P, m, y, χ, (a.G.f.type_a_root_relations _ Unit _ _ χ c1 w).1 _ c0 (min_le_right _ _)⟩
    have L := (l1 g r B).2
    obtain ⟨-, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := period_lattice_transform r 𝔲 D h3 B κ θ h_arg_14064 hb
    have sum_vanishes_iff_on_uniqueness_sets := fun S Q => top (S := S) (Q := Q) a x₀ height_bound_of_valuation_bounds l1 h3 hg D hb.model.ne M0 (local_congruence_of_intertwining r 𝔲 D h3 B κ θ h_arg_14064 hb).2 (fun p h =>
      (al r 𝔲 D h3 B κ θ h_arg_14064 hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2)
      (fun W h => (((bracket_quadratic_form_le ⊤).1 W).1 h).1) definable_formula_exists_arrays (ju r 𝔲 D h3 B κ θ h_arg_14064 hb) red
    refine ⟨fun V ε hV hε => ?_, fun V hV ε hε => ?_⟩
    · obtain ⟨E, e, q⟩ := y₀.pd B.D B.D
      obtain ⟨B₂, rfl⟩ := am (g + g) E
      obtain ⟨n, nb⟩ := exists_uniform_correspondence_bound_1 a l1 D.symm x₀ y₀ height_bound_of_valuation_bounds two q
      refine (sum_vanishes_iff_on_uniqueness_sets _ _ (generator_ratio_estimate a x₀ l1 D.symm q y₀ two (a.b.adm_100 g r M _ _ hg) hb fun β _ δ ε hε => fiber_coordinate_result a x₀ l1 exists_square_decomposition_of_quartic c0 hε matrix_condition_of_fiber_hypotheses matrix_condition_of_embedding_and_fiber q M0 h3 hb PP)
        n hV hε).imp fun C h s hs k N F n1 hF => ?_
      obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
      refine h ⟨_, r₁⟩ k ⌊N⌋₊ N F n1 (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
      obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, le_mul_pow_succ_of_div_le, integer_height_one_prime, v6, h_le_5573⟩ := hF p m
      exact (nb _ s hs p (closed_subset hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, le_mul_pow_succ_of_div_le, integer_height_one_prime, Nat.cast_le.2 (Nat.le_floor v6), h_le_5573⟩
        z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, vanishing_bound_le_of_approx w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
    refine (sum_vanishes_iff_on_uniqueness_sets _ _ (auxiliary_set_subset_lift a l1 D.symm fun β _ δ ε hε => orthogonal_parity_of_theta_base c0 hε matrix_condition_of_fiber_hypotheses cn M0 h3 hb PP) 0 hV hε).imp fun C h k N F n1 hF =>
      h () k N N F (Nat.one_le_cast.2 n1) le_rfl fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, le_mul_pow_succ_of_div_le⟩ := hF p m
    obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := galois_compatibility_prime_tower a l1 D.symm (closed_subset hV v) u
    rw [map_aeval_eq_zero_of_ker_le, ← determinant_product_equations_of_fintype] at le_mul_pow_succ_of_div_le
    obtain ⟨γ₀, g1, δ₀, g2, w, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := le_mul_pow_succ_of_div_le.le (mem_orbit_closure_of_mem ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z map_zeta_ratio_inv_action).1).1).1)
    obtain ⟨tez_100, twm_100, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w lift_compatibility_of_intertwining
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((height_bound_of_valuation_bounds g r B).1 γ₀ (is_admissible_matrix.germ_computable_of_mem a.l g1) δ₀ (generated_le_of_subset x₀.lv _ h3 g2)) ((height_bound_of_valuation_bounds g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := t' l'
    obtain ⟨valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction, prime_condition_of_torsion_uniformization, -⟩ := t2 w tez_100
    rw [← show z = aeval_preserves_congruence γ₀ δ₀ w from level_subgroup_of_matrix_and_polynomial] at valuation_of_lie_reduction_1 polynomial_criterion_of_valuation_reduction prime_condition_of_torsion_uniformization
    obtain ⟨-, t8, t9, -⟩ := integral_base_of_positive_level z valuation_of_lie_reduction_1
    refine ⟨l'', t8 (polynomial_criterion_of_valuation_reduction ((((L _ _).1 v2).2 w).1 lift_compatibility_of_intertwining)), vanishing_bound_le_of_approx (matrix_submodule_bound_combined _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (exi_113 a x₀ height_bound_of_valuation_bounds l1 h3 exists_square_decomposition_of_quartic exi_119 D.symm valuation_of_lie_reduction_1 (prime_condition_of_torsion_uniformization.ge.trans ?_))).trans (congruence_preserves_membership height_bound_of_valuation_bounds l1 D.symm i d map_zeta_ratio_inv_action).2.1.le)⟩
    rintro _ ⟨o, def_101, rfl⟩
    exact le_mul_pow_succ_of_div_le.ge ⟨γ₀, g1, δ₀, g2, o, twm_100.le def_101, rfl⟩
  exact ⟨fun g => differentiable_function_integral_estimate.arithmetic_index_condition.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).1,
    fun g => differentiable_function_integral_estimate.arithmetic_index_condition.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).2⟩
end ArithmeticMatrix.J
end
