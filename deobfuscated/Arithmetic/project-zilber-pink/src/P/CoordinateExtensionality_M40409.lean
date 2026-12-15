import P.ExistsNonzeroMinorAndLargerVanish_M81994
import P.MemTransferZeroIffSmulEqZero_M10476
import P.ExistsUniformValuationConstant_M51106
import P.BracketQuadraticFormLe_M43661
import P.ExistsNearbyValueWithBoundedFinset_M50068
import P.HeightComparisonOfBoxParametrization_M11610

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.matrix_analytic_at
open Matrix Complex finite_scale_index Set
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift GermExpressionBound)
open is_admissible_matrix (theta_coordinate_value_pow_four_transform)

theorem imaginary_identity_mem_domain (g r : ℕ) : I • (1 : WittCoordinateLift (g + r)) ∈ theta_coordinate_value_pow_four_transform g r := by
  refine ⟨isSymm_one.smul I, ?_⟩
  rw [show (I • (1 : WittCoordinateLift (g + r))).submatrix (Fin.castAdd r) (Fin.castAdd r) = I • (1 : WittCoordinateLift g) from
    Matrix.ext fun i j => by simp [one_apply, (Fin.castAdd_injective g r).eq_iff]]
  refine ⟨isSymm_one.smul I, ?_⟩
  rw [show (I • (1 : WittCoordinateLift g)).map im = 1 from Matrix.ext fun i j => by by_cases h : i = j <;> simp [one_apply, h]]
  exact PosDef.one

theorem exists_etale_solution_of_det_transform (a : EmbeddingWeightHypotheses) {n g r : ℕ} {𝔲 : is_admissible_matrix.Sub r} {D : ApproximateRootTranslations n} {ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ} (p : Int_100 𝔲 D ρ)
    {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) : ∃ μ, EtaleSolution ρ T μ := by
  obtain ⟨𝔭, q, s⟩ := (a.l.module_condition_1 g r).2.1
  obtain ⟨x, e⟩ := (Submodule.span_le (p := LinearMap.range (exi_111 ρ ℂ))).2 (by
    rintro _ ⟨A, m, rfl⟩
    obtain ⟨x, rfl⟩ := (p.mem_adjoin_iff_exists_preimage A).1 ((q A).1 m)
    exact ⟨_, ProjectionMatrix.complexification_apply ρ x⟩) (s T h).1.2.2
  exact ⟨(2 * I)⁻¹ • x, h, by rw [map_smul, smul_inv_smul₀ (by simp), e]⟩

theorem equivalence_refl {n : ℕ} (D : ApproximateRootTranslations n) (Γ : Subgroup (matrix_transformation_group n)) (μ : complex_coordinate_condition n ℂ) : Eqv D Γ μ μ :=
  ⟨1, one_mem _, 0, zero_mem _, by
    rw [L.ad_zero_2, add_zero, mul_one, show (1 : matrix_transformation_group n).1.map (Int.cast : ℤ → ℂ) = 1 from L.matrix_lift_one, one_mulVec]⟩

theorem coordinate_extensionality (a : EmbeddingWeightHypotheses) (exists_limit_polynomial_system : bounded_rational_parameter_existence) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (pt : etale_solution_specialization_lift) (exists_uniform_integral_span_bound : radius_degree_condition) (fr : dehomogenization_coeff_spec_1) (c1 : exists_dvd_of_box_dimension) (c2 : card_common_zeros_le_of_not_dvd) (exists_polynomial_relations_of_integral : valuation_restriction_neighborhood_condition) (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) :
    simultaneous_projective_realization := fun g => by
  obtain ⟨M₀, M0, go⟩ := a.b.analytic_number_field_condition g
  refine ⟨M₀, M0, fun M m0 m1 r 𝔲 𝒟 => ?_⟩
  obtain ⟨c, 𝒯, go⟩ := go M m0 m1
  have combine_algebra_blocks := a.b.adm_100 g r M c 𝒯 go
  obtain ⟨n, D, ρ, p⟩ := exists_limit_polynomial_system g r 𝔲 𝒟.symm
  choose! ε hε using fun T => exists_etale_solution_of_det_transform a p (T := T)
  have u1 : ∀ {T μ}, EtaleSolution ρ T μ → ε T = μ := fun h => (eval_eq_zero_of_aeval_eq_zero_of_indep n g r 𝔲 D ρ p ℂ).1
    (smul_right_injective _ (show 2 * I ≠ 0 by simp) ((hε _ h.1).2.symm.trans h.2))
  have mem_subfield_of_algebraic_sequence : ∀ {T T' μ}, EtaleSolution ρ T μ → EtaleSolution ρ T' μ → T = T' := fun h h' =>
    is_admissible_matrix.exponential_coordinate_list.eq_of_transfer_invariant (a.l.analytic_matrix_condition_20 g r _ h.1).1 (a.l.analytic_matrix_condition_20 g r _ h'.1).1 (h.2.trans h'.2.symm)
  have h₀ := hε _ (imaginary_identity_mem_domain g r)
  generalize ε (I • 1) = μ₀ at h₀
  obtain ⟨p0, p1⟩ := pt n g r 𝔲 D ρ _ _ p h₀
  obtain ⟨Γ, ar, im⟩ := exists_uniform_integral_span_bound n g r 𝔲 D ρ _ _ p h₀ (is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (fun β h => ((combine_algebra_blocks.mem β).1 h).1)
    (combine_algebra_blocks.fin.imp fun G h β b => (h β b).2)
  replace c1 := c1 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im
  replace c2 := c2 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im 𝒟
  obtain ⟨e1, e2⟩ := exists_polynomial_relations_of_integral n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im
  replace zero_free_polydisc_iff_ring_bifiltration := (zero_free_polydisc_iff_ring_bifiltration n D μ₀ p0 Γ ar).1
  have dyadic_quadratic_valuation_bound : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ε T ∈ prime_quotient_substitution_relations D μ₀ := fun T h => (p1 _).2 ⟨T, hε T h⟩
  have weighted_polynomial_degree : InjOn ε (theta_coordinate_value_pow_four_transform g r) := fun T h T' h' e => mem_subfield_of_algebraic_sequence (hε T h) (e ▸ hε T' h')
  have compatible_lift_of_unit_eval : ∀ S ⊆ theta_coordinate_value_pow_four_transform g r, ε '' S = {μ | ∃ T ∈ S, EtaleSolution ρ T μ} := fun S s => Set.ext fun μ =>
    ⟨fun ⟨T, t, e⟩ => ⟨T, t, e ▸ hε T (s t)⟩, fun ⟨T, t, e⟩ => ⟨T, t, u1 e⟩⟩
  have om : ∀ 𝔥 T, SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 T) ⊆ theta_coordinate_value_pow_four_transform g r := by
    rintro 𝔥 T _ ⟨γ, b, T', t, rfl⟩
    exact is_admissible_matrix.matrix_action_mem_of_maps_le a.G a.l ((combine_algebra_blocks.mem γ).1 b).1 t.1
  refine ⟨n, D, μ₀, Γ, ε, p0, ar, ⟨dyadic_quadratic_valuation_bound, weighted_polynomial_degree, fun μ m => ((p1 μ).1 m).imp fun T t => ⟨t.1, u1 t⟩⟩, (fr n g r 𝔲 D ρ _ _ p h₀).1,
    fun T h T' h' => (e1 T _ _ (hε T h)).trans ⟨fun ⟨T'', t, e⟩ => mem_subfield_of_algebraic_sequence e (hε T' h') ▸ t, fun t => ⟨T', t, hε T' h'⟩⟩,
    fun W w => ⟨?_, fun h => ?_⟩, ?_, fun S' s => ?_⟩
  · rintro ⟨𝒮, s, rfl⟩
    refine (zero_free_polydisc_iff_ring_bifiltration _).2 ⟨⟨{F ∈ affine_pullback_mem D μ₀ | ∃ f ∈ 𝒮, ∀ T μ, EtaleSolution ρ T μ → F μ = f T}, fun F h => h.1, Set.ext fun μ => ⟨?_, fun h => ?_⟩⟩,
      Subset.antisymm ?_ fun μ h => ⟨μ, h, equivalence_refl D Γ μ⟩⟩
    · rintro ⟨T, t, rfl⟩
      exact ⟨dyadic_quadratic_valuation_bound T t.1, fun F ⟨_, f, b, e⟩ => (e T _ (hε T t.1)).trans (t.2 f b)⟩
    · obtain ⟨T, t⟩ := (p1 μ).1 h.1
      refine ⟨T, ⟨t.1, fun f b => ?_⟩, u1 t⟩
      obtain ⟨F, k, e⟩ := c2 f (s b)
      exact (e T μ t).symm.trans (h.2 F ⟨k, f, b, e⟩)
    · rintro μ ⟨_, ⟨T, t, rfl⟩, e⟩
      obtain ⟨T', o, t'⟩ := (e1 T _ μ (hε T t.1)).1 e
      exact ⟨T', ⟨t'.1, fun f b => (is_admissible_matrix.subfield_descent.vanishes_iff_of_homogeneous_elimination (s b) ((𝒟.sep T t.1 T' t'.1).2 o)).2 (t.2 f b)⟩, u1 t'⟩
  · have q := (((a.b.group_admissibility g r M c 𝒯 go 𝔲 𝒟).2.1 ⊤).2.1 W).2
    rw [Subfield.coe_top] at q
    refine q ⟨⟨{f ∈ SiegelGeometry.F.exists_valuation_comparison_family (is_admissible_matrix.co M) | ∀ T ∈ W, f T = 0}, fun f b => b.1, Set.ext fun T =>
      ⟨fun t => ⟨w t, fun f b => b.2 T t⟩, fun t => ?_⟩⟩, fun T t T' t' => ?_⟩
    · obtain ⟨𝒮, s, e⟩ := h
      refine (weighted_polynomial_degree.mem_image_iff w t.1).1 (e.ge ⟨dyadic_quadratic_valuation_bound T t.1, fun F b => ?_⟩)
      obtain ⟨𝒰, k, z⟩ := c1 F (s b)
      obtain ⟨μ, i, j⟩ := z.ge ⟨t.1, fun f o => t.2 f ⟨k o, fun Z y =>
        (z.le ⟨_, hε Z (w y), (e.le ⟨Z, y, rfl⟩).2 F b⟩).2 f o⟩⟩
      exact u1 i ▸ j
    · exact (weighted_polynomial_degree.mem_image_iff w t'.1).1 (((zero_free_polydisc_iff_ring_bifiltration _).1 h).2.le ⟨_, ⟨T, t, rfl⟩, (e1 T _ _ (hε T (w t))).2
        ⟨T', ⟨1, one_mem _, T', t', (is_admissible_matrix.one_matrix_action _).symm⟩, hε T' t'.1⟩⟩)
  · rintro _ ⟨𝔥, T, b, k, rfl⟩
    exact ⟨om 𝔥 T, (e2 _).2 ⟨𝔥, T, b, k, compatible_lift_of_unit_eval _ (om 𝔥 T)⟩⟩
  · obtain ⟨𝔥, T, b, k, rfl⟩ := (e2 S').1 s
    exact ⟨_, ⟨𝔥, T, b, k, rfl⟩, compatible_lift_of_unit_eval _ (om 𝔥 T)⟩

theorem differential_condition_of_box_parametrization (d : simultaneous_projective_realization) (H : matrix_differential_hypothesis_1) : is_admissible_matrix.polynomial_list_criterion is_admissible_matrix.box_parametrization_principle := fun g => by
  obtain ⟨M₀, M0, d⟩ := d g
  refine ⟨M₀, M0, fun M m0 m1 r 𝔲 𝒟 V v _ => ?_⟩
  obtain ⟨n, D, μ₀, Γ, ε, p, ar, b, -, -, c, s1, s2⟩ := d M m0 m1 r 𝔲 𝒟
  have k : ∀ W ⊆ theta_coordinate_value_pow_four_transform g r, W = theta_coordinate_value_pow_four_transform g r ∩ ε ⁻¹' (ε '' W) := fun W w =>
    ((inter_comm _ _).trans (b.injOn.preimage_image_inter w)).symm
  refine (C.transfer_of_closed_preimages (𝓕 := 𝒟.exists_valuation_comparison_family) (S := 𝒟.is_subalgebra_orbit_image) (R := fun p q => q ∈ theta_coordinate_value_pow_four_transform g r ∧ Eqv D Γ (ε p) (ε q)) b.image_eq
    (fun W w => (c _ inter_subset_left).2 ?_) (fun W w => ?_) (fun W => ⟨fun w => ⟨_, (s1 W w).2, k W (s1 W w).1⟩, ?_⟩)
    (fun _ _ _ => Iff.rfl) (H n D μ₀ Γ p ar)).2.1 V v
  · rwa [image_inter_preimage, b.image_eq, inter_eq_right.2 (w.elim fun T t => t.2.le.trans (sep_subset _ _))]
  · have u : W ⊆ theta_coordinate_value_pow_four_transform g r := w.elim fun T t => t.2.le.trans (sep_subset _ _)
    exact ⟨_, (c W u).1 w, k W u⟩
  · rintro ⟨W', w, rfl⟩
    obtain ⟨S, u, rfl⟩ := s2 W' w
    exact k S (s1 S u).1 ▸ u

theorem complex_matrix_of_polynomial_and_valuation (siegel_polynomial_transfer : is_admissible_matrix.zilber_pink_height_of_box_parametrization) (siegel_derivative_transfer : is_admissible_matrix.subfield_descent.height_comparison_of_box_parametrization) (d : simultaneous_projective_realization) : height_bounds_of_matrix_differential := fun H => ⟨siegel_polynomial_transfer (differential_condition_of_box_parametrization d H), siegel_derivative_transfer (differential_condition_of_box_parametrization d H)⟩
end ArithmeticMatrix.matrix_analytic_at
