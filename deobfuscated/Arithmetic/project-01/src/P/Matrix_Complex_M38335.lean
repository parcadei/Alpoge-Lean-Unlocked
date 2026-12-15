import P.ArithmeticFunctionFamilyOfIntertwining_M40825
import P.MaxEntryValuationLtInverseBound_M98352
import P.ExistsUniformValuationBoundOfIsAlgebra_M47427
import P.ExistsUniformModelThreshold_M15100
import P.ReductionEqScaledSubstitution_M66285
set_option autoImplicit false

open int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix CanonicalHeights_1.P.ArithmeticDifferentials_1 in
open w_arith.AbelianHeights_1.RelativeForm_1 (paired_label_condition) in
open NumberFieldEmbeddings_1.RelativeForm_1 (level_four_theta_coordinate) in
theorem CanonicalHeights_1.P.snd (exists_residue_matrix_witness : CanonicalHeights_1.even_theta_relations_condition_2) (canonical_height_condition_of_polynomial : CanonicalHeights_1.automorphism_lift_equivariance) (isolate_weight_component : CanonicalHeights_1.prime_ideal_condition_9) (germ_rigidity_of_local_constancy : CanonicalHeights_1.polynomial_descent_of_iterate) : CanonicalHeights_1.lattice_pair_integral_polynomial_condition_1 := by
  intro K _ A m c s
  have sigma_mem_subring := s.dyadic_quadratic_valuation_bound.sg
  have h_loc_6254 := s.emb.tr.sg
  obtain ⟨Λ, hΛ, integer_matrix_certificate_spec⟩ := projective_lattice_embedding_weierstrass sigma_mem_subring
  obtain ⟨P, hP⟩ := sigma_mem_subring.exists_continuous_linear_equiv_uniformization
  obtain ⟨P₀, hP₀⟩ := compatible_level_coordinates.exi_101 h_loc_6254
  have on : ∀ z, ∃ b, eve_101 s.W b = z := hP ▸ P.surjective
  have ad : ∀ a b, eve_101 s.W (a + b) = eve_101 s.W a + eve_101 s.W b := hP ▸ map_add P
  have exists_subst_hom_preserving_constant : ∀ a b, eve_101 s.W (a - b) = eve_101 s.W a - eve_101 s.W b := hP ▸ map_sub P
  have derivation_residue_set : ∀ a b : auxiliary_index_type (Fin (8 * A.dim)), chain_of_injective_reindexing (a - b) = chain_of_injective_reindexing a - chain_of_injective_reindexing b := map_sub (compatible_level_coordinates.partial_derivative_relations _)
  have hD : Dense (Set.range fun a => eve_101 s.W (chain_of_injective_reindexing a)) := hP ▸ P.surjective.denseRange.comp (FiniteProductContinuity.den _) P.continuous
  obtain ⟨valuation_threshold_1, Θ, h_le_1881, h_arg_5332, h_loc_12265, hΘ⟩ := max_101 exists_residue_matrix_witness c s.emb.tr
  obtain ⟨ψ, h1, h2, -⟩ := isolate_weight_component K A m c s
  obtain ⟨a, sh⟩ := s.finite_polynomial_system_estimate
  obtain ⟨χ, hχ, h_arg_13141⟩ := exists_simultaneous_valuation_witness (P₀.toLinearMap.toAddMonoidHom.comp (compatible_level_coordinates.partial_derivative_relations _).toAddMonoidHom) (fun b => eve_101 s.W (chain_of_injective_reindexing b)) s.φ
    (fun i => (s.un.iso.lin i).imp fun N o b => (hP₀ _).symm.trans (o b)) ((0 : Fin 4).natAdd 4) (fun j : Fin 4 => j.castAdd 4) (a 0)
  obtain ⟨X, N, x1, deformed_anticommutator⟩ := ArithmeticDifferentials_1.ext sigma_mem_subring h_loc_6254 (f := χ) (h_arg_13141.imp fun N o b => (hP₀ _).trans (o b))
  obtain ⟨Y, N', mixed_anticommutator_eq_scaled_delta, y2⟩ := ArithmeticDifferentials_1.ext h_loc_6254 sigma_mem_subring (h1 4).1.1
  have binary_component : ∀ v, X (Y v) = v := compatible_level_coordinates.den (X ∘ₗ Y) .id fun v => by
    obtain ⟨b, hb⟩ := s.un.exists_theta_mem_mul_with_smul_identity (Pi.single 4 v)
    have e := h2 b
    simp only [hb] at e
    rw [ArithmeticDifferentials_1.tendsto_of_flat_valuation_transfer] at e
    show X (Y (chain_of_injective_reindexing v)) = chain_of_injective_reindexing v
    rw [mixed_anticommutator_eq_scaled_delta, x1, ← e, hχ]
    simp only [hb]
    rw [exists_admissible_scale_index]
  have jx : ∀ b, s.j (X (chain_of_injective_reindexing b)) = PairedCoreHypotheses.WittCoordinateLift.map (measure_estimate_of_continuous_graph A) s.e rfl (s.π (χ b)) := fun b => by rw [x1, s.ana_103]
  have admissible_of_bounded_matrix_tests : ∀ b ∈ BranchedFiberData _, s.j (X b) = 0 := fun b o => by
    obtain ⟨b, rfl⟩ := compatible_level_coordinates.subadditive_iteration_bound o
    rw [jx, hχ, AddMonoidHom.mem_ker.1 ((sh b).1 (compatible_level_coordinates.homogeneous_gluing_base_change.1 o) 0).2, map_zero]
  have eventually_residue_span_bound : ∀ v, s.j v = 0 → Y v ∈ BranchedFiberData _ := fun v o => by
    obtain ⟨b, rfl⟩ := compatible_level_coordinates.subadditive_iteration_bound (s.emb.tr.ker.1 o)
    rw [mixed_anticommutator_eq_scaled_delta]
    exact compatible_level_coordinates.homogeneous_gluing_base_change.2 ((h1 4).1.2 b (PairedCoreHypotheses.point_map_injective (measure_estimate_of_continuous_graph A) s.e rfl ((s.ana_103 b).trans (o.trans (map_zero _).symm))))
  choose affine_lie_morphism_of_torsion_fixed hl using valuation_threshold_1
  refine ⟨X, fun a => Y (affine_lie_morphism_of_torsion_fixed a), fun a => (congrArg s.j (binary_component _)).trans (hl a), fun v => ⟨Y v, binary_component v⟩, fun σ fx => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_residue_specialization s.k s.e fx
  have k : ∀ z ∈ K, σ (s.e z) = s.e z := fun z o => fx ⟨z, s.le o⟩
  have v1 : ∀ b b', HeightGrowthBounds σ (ComplexArithmetic.K.exi_110 4 s.W b) (ComplexArithmetic.K.exi_110 4 s.W b') ↔ HeightGrowthBounds σ (weierstrass_root_parameters 4 s.W (eve_101 s.W b)) (weierstrass_root_parameters 4 s.W (eve_101 s.W b')) := fun b b' => by
    rw [sigma_mem_subring.four_tuple_congr, sigma_mem_subring.four_tuple_congr]
    exact mem_homogeneous_relation_iff_smul (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have lv : level_four_theta_coordinate s.W = ComplexArithmetic.K.exi_110 4 s.W := funext fun b => funext fun i => NumberFieldEmbeddings_1.factorial_threshold_of_tag sigma_mem_subring.1 4 _ i
  have v2 : ∀ b b', paired_label_condition (level_four_theta_coordinate s.W) σ b b' ↔ HeightGrowthBounds σ (weierstrass_root_parameters 4 s.W (eve_101 s.W b)) (weierstrass_root_parameters 4 s.W (eve_101 s.W b')) := fun b b' => by
    rw [lv]
    exact v1 b b'
  have v3 : ∀ b b', HomogeneousEliminationData (exists_homogeneous_polynomial_over_algebra 4 s.ε s.θ b') (γ ∘ exists_homogeneous_polynomial_over_algebra 4 s.ε s.θ b) → HeightGrowthBounds σ (weierstrass_root_parameters 4 s.W (eve_101 s.W (chain_of_injective_reindexing b))) (weierstrass_root_parameters 4 s.W (eve_101 s.W (chain_of_injective_reindexing b'))) := fun b b' o => by
    have e : ∀ b, ComplexArithmetic.K.exi_110 4 s.W (chain_of_injective_reindexing b) = s.κ • (s.e ∘ exists_homogeneous_polynomial_over_algebra 4 s.ε s.θ b) := fun b => funext (finite_place_sum.MatrixParameterBounds.reduction_eq_scaled_substitution s.dyadic_quadratic_valuation_bound b)
    have h_ne_zero_319 : s.κ ≠ 0 := left_ne_zero_of_smul ((e b).symm.trans_ne ((bihomogeneous_addition_of_orbit_approximation sigma_mem_subring).ne _))
    rw [← v1, e, e, mem_homogeneous_relation_iff_smul h_ne_zero_319 h_ne_zero_319]
    exact hypersurface_bound_of_jacobian hγ o
  have tor : ∀ n : ℕ, n ≠ 0 → ∃ U : auxiliary_index_type (Fin (8 * A.dim)) →ₗ[ℚ] auxiliary_index_type (Fin (8 * A.dim)), ∀ b, n • b ∈ NondegenerateAdjointRepresentation _ →
      HeightGrowthBounds σ (weierstrass_root_parameters 4 s.W (eve_101 s.W (chain_of_injective_reindexing b))) (weierstrass_root_parameters 4 s.W (eve_101 s.W (chain_of_injective_reindexing (U b)))) ∧ CanonicalHeights_1.exists_independent_descent s.le γ • s.π (χ b) = s.π (χ (U b)) := fun n n0 => by
    obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := s.law γ n n0
    refine ⟨U, fun b o => ⟨v3 _ _ ⟨1, one_ne_zero, ((canonical_height_condition_of_polynomial _ _ _ _ _ _ s.dyadic_quadratic_valuation_bound s.k fun t n n0 => (s.law t n n0).imp fun _ q => ⟨q.1, q.2.1, trivial⟩).2 γ n U _ n0 u1 mem_subfield_of_algebraic_sequence o).symm.trans
      (one_smul _ _).symm⟩, ?_⟩⟩
    rw [hχ, hχ]
    exact map_sub_sum_zsmul s.π (AddMonoidHom.mk' (fun P : TranslatedThresholdFamily A => CanonicalHeights_1.exists_independent_descent s.le γ • P) (smul_add _)) (a 0) (triple_sub_one_mul_eq_zero b o _) fun j => triple_sub_one_mul_eq_zero b o _
  have g1 : PairedRepresentationBounds Λ fun z => Θ (N *ᵥ z) := ⟨h_le_1881.comp (stacked_period_matrix_action N), fun _ => h_arg_5332 _, fun z l o => by
    obtain ⟨z, rfl⟩ := on z
    obtain ⟨l, rfl⟩ := on l
    show ∃ c : ℂ, Θ (N *ᵥ _) = c • Θ (N *ᵥ _)
    rw [← ad, ← deformed_anticommutator, ← deformed_anticommutator]
    exact h_loc_12265 _ _ (by rw [map_add, map_add, admissible_of_bounded_matrix_tests l ((hΛ l).1 o), add_zero])⟩
  have g2 : PairedRepresentationBounds Λ fun z => weierstrass_root_parameters 4 s.W (N' *ᵥ (N *ᵥ z)) := ⟨integer_matrix_certificate_spec.diff.comp ((stacked_period_matrix_action N').comp (stacked_period_matrix_action N)), fun _ => integer_matrix_certificate_spec.ne _, fun z l o => (integer_matrix_certificate_spec.inj _ _).2 (by
    obtain ⟨l, rfl⟩ := on l
    rw [mulVec_add, mulVec_add, add_sub_cancel_left, ← deformed_anticommutator, ← y2]
    exact (hΛ _).2 (eventually_residue_span_bound _ (admissible_of_bounded_matrix_tests l ((hΛ l).1 o))))⟩
  have shifted_commutator_sandwich_eq_zero := addition_formula_derivatives (σ := σ) (vanishing_of_monomial_relations integer_matrix_certificate_spec) integer_matrix_certificate_spec.diff integer_matrix_certificate_spec.ne integer_matrix_certificate_spec.inj hD g1 g1 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, n0, o⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem b
    obtain ⟨U, hU⟩ := tor n n0
    refine ⟨_, (hU b o).1, ?_⟩
    show HeightGrowthBounds σ (Θ (N *ᵥ eve_101 s.W (chain_of_injective_reindexing b))) (Θ (N *ᵥ eve_101 s.W (chain_of_injective_reindexing (U b))))
    rw [← deformed_anticommutator, ← deformed_anticommutator, hΘ σ k, jx, jx, abelian_point_image_map (measure_estimate_of_continuous_graph A) k (CanonicalHeights_1.exists_independent_descent s.le γ) hγ, (hU b o).2])
  have mul_106 := addition_formula_derivatives (σ := σ) (vanishing_of_monomial_relations integer_matrix_certificate_spec) integer_matrix_certificate_spec.diff integer_matrix_certificate_spec.ne integer_matrix_certificate_spec.inj hD g2 g2 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, n0, o⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem b
    obtain ⟨U, hU⟩ := tor n n0
    refine ⟨_, (hU b o).1, ?_⟩
    show HeightGrowthBounds σ (weierstrass_root_parameters 4 s.W (N' *ᵥ (N *ᵥ eve_101 s.W (chain_of_injective_reindexing b)))) (weierstrass_root_parameters 4 s.W (N' *ᵥ (N *ᵥ eve_101 s.W (chain_of_injective_reindexing (U b)))))
    rw [← deformed_anticommutator, ← deformed_anticommutator, ← y2, ← y2, x1, x1, mixed_anticommutator_eq_scaled_delta, mixed_anticommutator_eq_scaled_delta]
    exact v3 _ _ (germ_rigidity_of_local_constancy K A m c s _ (h1 4).1 γ _ _ (hU b o).2))
  have c1 : ∀ b, ∃ b', paired_label_condition (level_four_theta_coordinate s.W) σ b b' := fun b => by
    obtain ⟨z, hz⟩ := (shifted_commutator_sandwich_eq_zero (eve_101 s.W b)).1
    obtain ⟨b', rfl⟩ := on z
    exact ⟨b', (v2 _ _).2 hz⟩
  have curve_point_vanishing_of_fiber_hypotheses : ∀ b b', paired_label_condition (level_four_theta_coordinate s.W) σ b b' → exists_alg_equiv_of_fixed_values (measure_estimate_of_continuous_graph A) k (s.j (X b)) = s.j (X b') := fun b b' o => by
    rw [← hΘ σ k, deformed_anticommutator, deformed_anticommutator]
    exact (shifted_commutator_sandwich_eq_zero _).2 _ ((v2 _ _).1 o)
  refine ⟨c1, fun b b' d d' o o' => ?_, fun b b' o => ⟨RingHom.ext fun z => k z z.2, curve_point_vanishing_of_fiber_hypotheses b b' o⟩, fun p p' ⟨_, o⟩ => ?_⟩
  · rw [v2, exists_subst_hom_preserving_constant, exists_subst_hom_preserving_constant]
    refine ArithmeticDifferentials_1.fg_adjoin_and_is_transcendence_basis (vanishing_of_monomial_relations integer_matrix_certificate_spec) integer_matrix_certificate_spec.diff integer_matrix_certificate_spec.ne integer_matrix_certificate_spec.inj hD ?_ ((v2 _ _).1 o) ((v2 _ _).1 o')
    rintro _ ⟨b, rfl⟩ _ ⟨d, rfl⟩
    obtain ⟨n, n0, o⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem b
    obtain ⟨n', h_loc_22588, o'⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem d
    obtain ⟨U, hU⟩ := tor (n * n') (mul_ne_zero n0 h_loc_22588)
    have w : (n * n') • b ∈ NondegenerateAdjointRepresentation _ := by rw [mul_comm n, mul_smul]; exact nsmul_mem o _
    have w' : (n * n') • d ∈ NondegenerateAdjointRepresentation _ := by rw [mul_smul]; exact nsmul_mem o' _
    have := (hU (b - d) (by rw [smul_sub]; exact sub_mem w w')).1
    rw [map_sub, derivation_residue_set, derivation_residue_set, exists_subst_hom_preserving_constant, exists_subst_hom_preserving_constant] at this
    exact ⟨_, _, (hU b w).1, (hU d w').1, this⟩
  · obtain ⟨b', q⟩ := c1 (Y (affine_lie_morphism_of_torsion_fixed p))
    have e0 := curve_point_vanishing_of_fiber_hypotheses _ _ q
    rw [binary_component] at e0
    have e := (congrArg (exists_alg_equiv_of_fixed_values (measure_estimate_of_continuous_graph A) k) (hl p)).symm.trans e0
    have r : HeightGrowthBounds σ (weierstrass_root_parameters 4 s.W (N' *ᵥ (N *ᵥ eve_101 s.W (Y (affine_lie_morphism_of_torsion_fixed p))))) (weierstrass_root_parameters 4 s.W (N' *ᵥ (N *ᵥ eve_101 s.W b'))) := (mul_106 _).2 _ ((v2 _ _).1 q)
    rw [← deformed_anticommutator, ← deformed_anticommutator, binary_component, ← y2, ← y2] at r
    refine (v2 _ _).2 (r.right ((integer_matrix_certificate_spec.inj _ _).2 ?_))
    show eve_101 s.W (Y (X b')) - eve_101 s.W (Y (affine_lie_morphism_of_torsion_fixed p')) ∈ Λ
    rw [← exists_subst_hom_preserving_constant, hΛ, ← map_sub]
    exact eventually_residue_span_bound _ ((map_sub s.j _ _).trans (sub_eq_zero.2 (e.symm.trans (Eq.trans o (hl p').symm))))
