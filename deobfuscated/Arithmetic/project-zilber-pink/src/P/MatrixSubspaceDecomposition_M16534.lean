import P.BlockMatrixCommutatorEq_M17472
import P.NonemptyInvariantSetFamily_M91548

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6
open finite_scale_index Matrix Module Complex finite_scale_index.L finite_scale_index.Top.U
open finite_scale_index.Lie (ComplexVectorPairData complex_matrix_function_condition TaggedMatrixPreservation graph_coordinates complex_parameter_condition_1 bounded_convex_lie_chart_laws integral_commutator_matrix_condition exists_integral_commutator_expansion)
open finite_scale_index.Top (BoundedLieFiltration AffineLieMorphism FermionicVacuumRelations CommonFormallyEtaleHypersurfaceChart)
variable {F G : Sc} {R r : ℕ} {D : IsHypersurfacePresentation} {E E' : BoundedLieFiltration} {A : FiniteReductionBounds r}

theorem tensor_stabilizer_dimension_estimate (mv : Lie.valuation_subring_extension_condition) {n} {L : IntegralLieBracket n} {J} (P : ComplexVectorPairData L J E A ⊤) (j : J ∈ homogeneous_system_of_integral_extension L) (valuation_le_of_map_le : complex_matrix_function_condition E') (cm : complex_matrix_function_condition E) (le : E' ≤ E)
    (hk : 3 ^ r * finrank ℚ E' ≤ finrank ℚ E) (F : P.Full_1) (h : ∀ σ σ' : InvariantTensorStabilizer, (∀ a ∈ E', σ a = σ' a) → P.μ σ = P.μ σ') :
    ∃ (J' : _) (P' : ComplexVectorPairData L J' E A ⊤), ∀ σ, complex_parameter_condition_1 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, complex_parameter_condition_1 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (3 ^ r) → Fin r → ℤ, Set.Icc (-1) 1 ⊆ Set.range f :=
    ⟨fun i j => (finFunctionFinEquiv.symm i j).1 - 1, fun ν a => ⟨finFunctionFinEquiv fun j => ⟨(ν j + 1).toNat, by
      have : ν j ≤ 1 := a.2 j
      omega⟩, funext fun j => by
        have : -1 ≤ ν j := a.1 j
        simp only [Equiv.symm_apply_apply]; omega⟩⟩
  have := cm.1
  obtain ⟨t, t1, t2⟩ := exists_independent_descent (fun L c => (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 L c).1) le hk f
  obtain ⟨a, ha, a1⟩ := valuation_le_of_map_le.2.1
  have a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0 := fun σ e => a1 (conj_eq_iff_im.1
    (σ.injective ((valuation_le_of_map_le.2.2 σ a ha).2.trans (conj_eq_iff_im.2 e))))
  obtain ⟨J', b, P', F', e⟩ := embedding_weights_of_nonreal_conjugates mv P j cm F (le ha) a0 t t1
  have p : ∀ (σ : ℂ ≃+* ℂ) ν, 0 < (σ a).im → complex_parameter_condition_1 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := fun σ ν s w => by
    obtain ⟨J₁, b₁, P₁, -, e₁⟩ := embedding_weights_of_nonreal_conjugates mv P j cm F (le ha) a0 (fun _ => ν) fun _ _ _ => rfl
    obtain ⟨i, rfl⟩ := hf ((e₁ σ).2 s w ▸ box P₁ (connectedComponentIn_subset _ _ b₁) σ)
    obtain ⟨σ', x, y⟩ := t2 σ i
    exact ⟨σ', ((e σ').2 (by rwa [x a ha]) (by rwa [h σ' σ x, y])).trans y⟩
  refine ⟨J', P', fun σ => ⟨(e σ).1, fun ν w => ?_⟩⟩
  rcases lt_or_gt_of_ne (a0 σ) with s | s
  · obtain ⟨σ', x⟩ := p (σ.trans starRingAut) (-ν) (neg_pos.2 s) (by
      rw [ModularBranchData.conj P σ _ fun _ _ => rfl]; exact lie_constraints_neg w)
    exact ⟨σ'.trans starRingAut, by rw [ModularBranchData.conj P' σ' _ fun _ _ => rfl, x, neg_neg]⟩
  · exact p σ ν s w
theorem height_growth_of_equivalent_tuple (s : HeightGrowthBounds D R) {J} (x : J ∈ homogeneous_system_of_integral_extension D.L) (v : valuation_tuple_equivalent R J) : HeightGrowthBounds ⟨_, D.L, J, x⟩ R := height_growth_bounds_iff.2 ⟨(height_growth_bounds_iff.1 s).1, v⟩
theorem nonsingular_coordinates_of_differential (s : W.valuative_differential_condition D) : Lie.Isn_100 D.L := ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
theorem sym (exists_integral_matrix_of_real_roots : integral_commutator_matrix_condition) {n} {L : IntegralLieBracket n} {J} (P : ComplexVectorPairData L J E A ⊤) (y : ∀ σ, Lie.integer_weight_condition A (P.μ σ)) {σ} (z : P.μ σ ≠ 0)
    (nonarchimedean_sum_le_one_mul : ¬ Lie.Ab A (Set.range P.μ)) : Aᵀ = A ∧ 2 ≤ r := by
  rcases (exists_integral_matrix_of_real_roots r A (Set.range P.μ) P.operator_relations_of_anticommutation.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, z⟩).resolve_left nonarchimedean_sum_le_one_mul with h | h | h
  · exact (transpose_eq_of_symmetric h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega
  · exact (transpose_eq_of_symmetric h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega
  · exact ⟨(transpose_eq_of_symmetric h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
section
variable (g : GradedFractionGenerators F)
include g
theorem matrix_subspace_growth_bound (hc : bounded_convex_lie_chart_laws) (m0 : Lie.valuation_subring_extension_condition) (ext : intermediate_field_matrix_condition_4 F) (mv : valuation_subring_extension_condition F) (P : ComplexVectorPairData D.L D.y₀ E' A ⊤) (s : HeightGrowthBounds D R) (p : GermExpressionBound R P) (f : lowering_eq_inv_smul_raising R E)
    (valuation_le_of_map_le : complex_matrix_function_condition E') (cm : complex_matrix_function_condition E) (le : E' ≤ E) (h : 3 ^ r * finrank ℚ E' ≤ finrank ℚ E) :
    ∃ (D' : IsHypersurfacePresentation) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), TaggedMatrixPreservation D'.L D.L φ ∧ AffineLieMorphism D D' (φ.map (Int.cast : ℤ → ℚ)) 0 ∧
      CommonFormallyEtaleHypersurfaceChart D' (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧ HeightGrowthBounds D' (F (F R)) ∧ IteratedIdealBounds (F (F R)) (φ.map (Int.cast : ℤ → ℚ)) ∧
      ∃ P' : ComplexVectorPairData D'.L D'.y₀ E A ⊤, P'.Full_1 ∧ GermExpressionBound (F (F R)) P' ∧ ∀ σ, complex_parameter_condition_1 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, complex_parameter_condition_1 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨D₁, φ, s1, s2, a, b, c, Q, u, e, q⟩ := ext D E' r A P R s valuation_le_of_map_le p E cm le f
  obtain ⟨J₀, P₀, y⟩ := tensor_stabilizer_dimension_estimate m0 Q D₁.mem valuation_le_of_map_le cm le h u fun σ σ' h => e ▸ neg_inj.1
    ((ModularBranchData.conj P σ (σ.trans starRingAut) fun _ _ => rfl).symm.trans (ModularBranchData.conj P σ' _ fun a b => congrArg star (h a b)))
  obtain ⟨J', x, P', v1, v2, v3, le_mul_pow_succ_of_div_le⟩ := mv D₁ E r A Q _ s1 cm q u P₀.μ (fun σ => (y σ).1) (ModularBranchData.conj P₀)
  rw [e, ← v2] at y
  rw [graph_coordinates_eq_rational_trace] at b
  refine ⟨⟨_, D₁.L, J', connectedComponentIn_subset _ _ x⟩, φ, a, affine_lie_morphism_of_linear_action hc (rational_matrix_condition_of_tagged_preservation a) (injective_rat_mul_vec_of_full_rank a.1)
    (mem_connectedComponentIn D.mem) (b ▸ D₁.mem) (b ▸ x), ⟨range_mul_vec_is_subalgebra (rational_matrix_condition_of_tagged_preservation a), c.trans (Submodule.span_mono ?_)⟩,
    height_growth_of_equivalent_tuple (height_growth_bounds_mono_2 (diagonal_exponent_le_add_one g _) s1) _ le_mul_pow_succ_of_div_le, (s2.map (Int.castRingHom ℚ)).mono (diagonal_exponent_le_add_one g _), P', v1, v3, y⟩
  rintro _ ⟨ω, s, v, rfl⟩
  exact ⟨ω, s, _, ⟨v, rfl⟩, rfl⟩
theorem hom_family_separation (prod_map_permuted_ratio : bounded_lie_direct_sum_decomposition F) {m : ℕ} {B H : Fin m → IsHypersurfacePresentation} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin D.n) ℚ} {α : ∀ j, Matrix (Fin (H j).n) (Fin (B j).n) ℚ}
    (b : ContainsSpecialLinear_1 R) (l : m ≤ R) (h : ∀ j, D.Hom (B j) (ρ j)) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x = 0)
    (a : ∀ j, AffineLieMorphism (B j) (H j) (α j) 0) (s : ∀ j, HeightGrowthBounds (H j) R ∧ (B j).n ≤ R ∧ IteratedIdealBounds R (α j) ∧ IteratedIdealBounds R (ρ j)) : ∃ D' ι π γ, LieDirectSumDecomposition D' H ι π ∧
      HeightGrowthBounds D' (F^[3] R) ∧ (∀ j, IteratedIdealBounds (F^[3] R) (π j) ∧ π j * γ = α j * ρ j) ∧ AffineLieMorphism D D' γ 0 ∧ IteratedIdealBounds (F^[3] R) γ := by
  obtain ⟨D', ι, π, d, s1, s2⟩ := prod_map_permuted_ratio R m H b l fun j => (s j).1
  obtain ⟨γ, e, u⟩ := d.flat_bound_of_surjective_tests h k a
  simp only [mulVec_zero, Finset.sum_const_zero] at u
  refine ⟨D', ι, π, γ, d, height_growth_bounds_mono_2 (up g R 1 3) s1, fun j => ⟨WeightedIrreducibilityBounds.mono (up g R 1 3) (s2 j).2, e j⟩, u, ?_⟩
  rw [← Matrix.one_mul γ, ← d.sum, Matrix.sum_mul]
  refine weighted_bound_sum g (contains_special_linear_iterate g b 2) (((Finset.card_fin m).trans_le l).trans (up g R 0 2)) fun j _ => ?_
  rw [Matrix.mul_assoc, e]
  exact weighted_bounds_mul g (definable_vector_combination g b) (((Fintype.card_fin _).trans_le (s j).1.2.1.1).trans (diagonal_exponent_le_add_one g R)) (s2 j).1
    (weighted_bounds_mul g b ((Fintype.card_fin _).trans_le (s j).2.1) (s j).2.2.1 (s j).2.2.2)
end

theorem matrix_subspace_decomposition (h : domain_vector_condition F G) (hc : bounded_convex_lie_chart_laws) (exists_integral_matrix_of_real_roots : integral_commutator_matrix_condition) (m0 : Lie.valuation_subring_extension_condition) (pj : is_admissible_sequence F) (complexity_select_option : scale_valuation_restriction_condition F) (block_perturbation_estimate : matrix_extension_condition_4 F) (mv : valuation_subring_extension_condition F) (ext : intermediate_field_matrix_condition_4 F) (exists_injective_matrix_extension : integral_polynomial_presentation F)
    (dec : bounded_projection_section_decomposition F) (prod_map_permuted_ratio : bounded_lie_direct_sum_decomposition F) (exi_138 : eventual_linear_change_height_criterion F) : absolute_value_extension_condition G := fun D R s => by
  classical
  have g := h.1
  have b := contains_special_linear_iterate g s.1
  obtain ⟨m, scaled_det_eq_of_mem_span, H, π, ι₀, a, -, k⟩ := dec D R s
  replace scaled_det_eq_of_mem_span := fun j => (scaled_det_eq_of_mem_span.trans s.2.1.1).trans (up g R 0 j)
  have one : ∀ j, ∃ (B : IsHypersurfacePresentation) (α : _) (E : _) (r : ℕ) (A : FiniteReductionBounds r) (Q : ComplexVectorPairData B.L B.y₀ E A ⊤), AffineLieMorphism (H j) B α 0 ∧ complex_matrix_function_condition E ∧
      (Aᵀ = A ∧ 2 ≤ r ∧ ∃ σ, Q.μ σ ≠ 0) ∧ HeightGrowthBounds B (F^[4] R) ∧ IteratedIdealBounds (F^[4] R) α ∧ GermExpressionBound (F^[4] R) Q := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y, p, v⟩ := block_perturbation_estimate _ _ (a j).1 (nonsingular_coordinates_of_differential (a j).2.1)
    have x' := connectedComponentIn_subset _ _ x
    have complex_block_matrix : J ≠ 0 := fun z => (a j).2.1.1 (eq_zero_of_basepoint_zero (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (H j).mem)))
    obtain ⟨σ, z⟩ := exists_nonzero_weight_of_nonzero_ideal P x' complex_block_matrix
    have e : exists_positive_trace_ratio 1 *ᵥ J = J := by simp [exists_positive_trace_ratio]
    have l : AffineLieMorphism (H j) ⟨_, _, J, x'⟩ 1 0 := affine_lie_morphism_of_linear_action hc (fun x => by simp) (fun _ _ e => by simpa using e) x (e.symm ▸ x')
      (e.symm ▸ mem_connectedComponentIn x')
    have s1 := height_growth_of_equivalent_tuple (height_growth_bounds_mono_2 (up g R 1 2) (a j).1) x' v
    by_cases c : Lie.Ab A (Set.range P.μ)
    · obtain ⟨B, α, c1, c2, curve_point_vanishing_of_fiber_hypotheses, r', integer_ring_criterion_of_saturation, P', -, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation⟩ := exists_injective_matrix_extension ⟨_, _, J, x'⟩ E r A P _ s1 cm p complex_block_matrix c
      exact ⟨B, α, E, r', _, P', by simpa using affine_lie_morphism_comp l c1, cm, ⟨CartanMatrix.A_isSymm r', integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩, height_growth_bounds_mono_2 (up g R 3 4) curve_point_vanishing_of_fiber_hypotheses, WeightedIrreducibilityBounds.mono (up g R 3 4) c2,
        valuation_extension_of_approximation.mono (up g R 3 4)⟩
    · exact ⟨⟨_, _, J, x'⟩, 1, E, r, A, P, l, cm, ⟨(sym exists_integral_matrix_of_real_roots P y z c).1, (sym exists_integral_matrix_of_real_roots P y z c).2, σ, z⟩, height_growth_bounds_mono_2 (up g R 2 4) s1, fun i k => by
        rw [one_apply]; split_ifs; exacts [eq_one_iff_eventually_eq_one (b 4), AckermannBounds_1.zero_is_dependent (blm_100 (b 4))], p.mono (up g R 2 4)⟩
  choose B α E' r A Q l valuation_le_of_map_le t s1 s2 mul_vec_eq_zero_of_det_ne_zero using one
  obtain ⟨G₀, ι, ρ, γ, d, d1, d2, d3, analytic_complexity_bound⟩ := hom_family_separation g prod_map_permuted_ratio (b 4) (scaled_det_eq_of_mem_span 4) (fun j => (a j).2.2.2.2.1) k l fun j =>
    ⟨s1 j, (a j).1.2.1.1.trans (up g R 1 4), s2 j, WeightedIrreducibilityBounds.mono (up g R 1 4) (a j).2.2.1⟩
  obtain ⟨p, pl, E, r1, r2, cm, f, sp, e⟩ := exi_138 (F^[7] R) (Finset.univ.image E') _ (b 7) le_rfl fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨valuation_le_of_map_le j, (mul_vec_eq_zero_of_det_ne_zero j).1.mono (up g R 4 7)⟩
  choose H' φ _ bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data P' normal_level_polynomial_bound _ definable_determinant_product_equations using fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    matrix_subspace_growth_bound g hc m0 ext mv (Q j) (height_growth_bounds_mono_2 (up g R 4 8) (s1 j)) ((mul_vec_eq_zero_of_det_ne_zero j).mono (up g R 4 8)) f (valuation_le_of_map_le j) cm t.1 (le_trans (Nat.mul_le_mul_right _
      ((three_pow_le_bound g (b 4) ((pj _ _ _ _ _ _ _ _ (height_growth_bounds_iff.1 (s1 j)).1 (mem_connectedComponentIn (B j).mem) (valuation_le_of_map_le j) (mul_vec_eq_zero_of_det_ne_zero j)).1.trans (s1 j).2.1.1)).trans
        (up g R 5 7))) t.2)
  obtain ⟨D', ι', ρ', β, c, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := hom_family_separation g prod_map_permuted_ratio (b 10) (scaled_det_eq_of_mem_span 10) (fun j => (d.cont_diff_at_smul_fderiv_apply j).hom (d.frame_residual j)) (fun x h y _ => by
    rw [joint_projections_injective d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show cartier_operator_of_perfect_field (0 : complex_coordinate_condition G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) bracket_quadratic_form_le fun j =>
    ⟨eva_104 j, (s1 j).2.1.1.trans (up g R 4 10), definable_exists_finite_coefficient_data j, WeightedIrreducibilityBounds.mono (up g R 7 10) (d2 j).1⟩
  obtain ⟨q, w⟩ := c.pre cm fun j => by
    obtain ⟨t1, t2, σ, matrix_submodule_bound_combined⟩ := t j
    obtain ⟨σ', integral_base_of_positive_level⟩ := (definable_determinant_product_equations j σ).2 _ complex_parameter_refl
    exact ⟨vacuum_relations_of_full (P' j) cm ⟨normal_level_polynomial_bound j, t1, t2, σ', by rwa [integral_base_of_positive_level]⟩, fun _ σ ν w => (definable_determinant_product_equations j σ).2 ν (parameter_condition_trans (definable_determinant_product_equations j σ).1 w)⟩
  refine ⟨D', _, 0, _, by simpa using affine_lie_morphism_comp d3 curve_point_vanishing_of_fiber_hypotheses, hypersurface_root_condition.mono (h.valuation_le_aeval_pow R 14) ⟨(invariant_lie_range integer_ring_criterion_of_saturation).mono (up g R 13 14), c.gram_form_eq_quadratic_of_sum (range_mul_vec_is_subalgebra curve_point_vanishing_of_fiber_hypotheses.lie) definable_formula_exists_arrays ?_, E,
    D'.n.eq_zero_or_pos.elim (fun z => ⟨height_growth_bounds_mono_2 (up g R 13 14) c1, f.mono (up g R 8 14), q, w, fun j => (((q.P j).mem ⟨0, (q.P j).operator_relations_of_anticommutation.2⟩).1
      (funext fun i => (Fin.cast z i).elim0)).elim⟩) ((complexity_select_option D' _ c1 ⟨E, q, w⟩).2.2.2 E q w), p, pl.trans (up g R 8 14), r1, r2,
      fun ν n1 power_growth_estimate_of_le_pow f f1 f2 => sp ν n1 power_growth_estimate_of_le_pow f f1 (f2.trans ((β.mulVecLin.finrank_range_le.trans_eq (finrank_fin_fun ℚ)).trans d1.2.1.1))⟩,
    WeightedIrreducibilityBounds.mono (h.valuation_le_aeval_pow R 14) (weighted_bounds_mul g (b 13) (((Fintype.card_fin _).trans_le d1.2.1.1).trans (up g R 7 13)) integer_ring_criterion_of_saturation (WeightedIrreducibilityBounds.mono (up g R 7 13) analytic_complexity_bound)),
    fun _ => AckermannBounds_1.zero_is_dependent ((blm_100 s.1).trans (h.valuation_le_aeval_pow R 0)), fun y _ => ?_⟩
  · rintro j _ ⟨x, rfl⟩
    exact ⟨_, ⟨ι j *ᵥ x, rfl⟩, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (c2 j).2, ← mulVec_mulVec, (d.cont_diff_at_smul_fderiv_apply j).wei_100]⟩
  · rw [add_zero, matrix_transform_mul_1, ← mulVec_mulVec, LinearMap.range_eq_map, map_mem_of_generators_mem]
    exact ⟨_, mem_derivation_residue_set_top, rfl⟩

theorem matrix_growth_of_domain_data (h : domain_vector_condition F G) (l1 : SiegelGeometry.coefficientNorm_1) (on : Sym_100.local_automorphism_compatibility_criterion) (hc : bounded_convex_lie_chart_laws) (c0 : Lie.matrix_growth_condition_1) (exists_integral_matrix_of_real_roots : integral_commutator_matrix_condition) (m0 : Lie.valuation_subring_extension_condition) (pj : is_admissible_sequence F) (block_perturbation_estimate : matrix_extension_condition_4 F)
    (local_orbit_comparison : matrix_growth_condition_1 F) (mv : valuation_subring_extension_condition F) (ext : intermediate_field_matrix_condition_4 F) (exi_138 : eventual_linear_change_height_criterion F) (affine_lie_morphism_of_torsion_fixed : matrix_extension_hypothesis F) : hypersurface_bound_of_invariant_family G := by
  have g := h.1
  refine ⟨fun D R d s not_countable_image_ball => ?_, fun D R d s ⟨_, _, ⟨c⟩⟩ => ?_⟩ <;> obtain ⟨J, x, E', r, A, valuation_le_of_map_le, P, y, p, v⟩ := block_perturbation_estimate D R d (nonsingular_coordinates_of_differential s) <;>
    have x' := connectedComponentIn_subset _ _ x <;> have commute_ad : D.X = prime_quotient_substitution_relations D.L J := connectedComponentIn_eq x <;>
    have d1 := height_growth_of_equivalent_tuple (height_growth_bounds_mono_2 (diagonal_exponent_le_add_one g R) d) x' v
  swap
  · obtain ⟨k, shifted_commutator_sandwich_eq_zero, m, m1, c', c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := local_orbit_comparison ⟨_, _, J, x'⟩ E' r A P _ d1 valuation_le_of_map_le p ((c0 _ _ _ x' _ _ _ P valuation_le_of_map_le).2 ⟨_, _, nonempty_invariant_set_family l1 on c x⟩)
    obtain ⟨τ, a, b⟩ := on k _ m _ J c' x' _ (commute_ad.le (mem_connectedComponentIn D.mem))
    have l := h.valuation_le_aeval_pow R 2
    exact ⟨k, shifted_commutator_sandwich_eq_zero.trans l, m, m1.trans l, { c' with τ₀ := τ, mem := a.1, complex_of_rooted_direction_system := (((l1 k).1 τ a.1).2.2.2.2 _).2 b.symm },
      fun i => WeightedIrreducibilityBounds.mono l (c1 i), fun i => WeightedIrreducibilityBounds.mono l (c2 i), curve_point_vanishing_of_fiber_hypotheses.mono l⟩
  have b := contains_special_linear_iterate g d.1
  obtain ⟨complex_block_matrix, nonarchimedean_sum_le_one_mul⟩ := not_or.1 fun h => not_countable_image_ball (let ⟨g, m, ⟨c⟩⟩ := (c0 _ _ _ x' _ _ _ P valuation_le_of_map_le).1 h
    ⟨g, m, nonempty_invariant_set_family l1 on c (commute_ad.le (mem_connectedComponentIn D.mem))⟩)
  obtain ⟨σ, z⟩ := exists_nonzero_weight_of_nonzero_ideal P x' complex_block_matrix
  have t := sym exists_integral_matrix_of_real_roots P y z nonarchimedean_sum_le_one_mul
  obtain ⟨q, ql, E, p1, p2, cm, even_coordinate_form, sp, e⟩ := exi_138 (F R) {E'} _ (b 1) le_rfl (by simpa using ⟨valuation_le_of_map_le, p.1⟩)
  obtain ⟨le, e⟩ := e E' (Finset.mem_singleton_self _)
  have := valuation_le_of_map_le.1
  have pair_eq_code_of_equality : 0 < finrank ℚ E' := finrank_pos
  obtain ⟨D', φ, a, l, f, s1, s2, P', transform_polynomial_pair, mul_vec_eq_zero_of_det_ne_zero, w⟩ := matrix_subspace_growth_bound g hc m0 ext mv (D := ⟨_, _, J, x'⟩) P (height_growth_bounds_mono_2 (up g R 1 2) d1) (p.mono (up g R 1 2)) even_coordinate_form valuation_le_of_map_le cm le
    (le_trans (Nat.mul_le_mul_right _ (three_pow_le_bound g d.1 ((pj D _ _ _ _ _ _ P (height_growth_bounds_iff.1 d1).1 x valuation_le_of_map_le p).1.trans d.2.1.1))) e)
  obtain ⟨σ', o⟩ := (w σ).2 _ complex_parameter_refl
  have i := injective_rat_mul_vec_of_full_rank a.1
  obtain ⟨y', t', m, ϱ, ψ, a', z', e', dt, -⟩ := affine_lie_morphism_of_torsion_fixed D' _ ⟨fun h => z (funext fun i => by
      have := P'.con_105 σ' i
      rw [show block_mem_lie_algebra_iff D'.y₀ = 0 from funext fun k => Complex.ofReal_eq_zero.2 (congrFun h k), exists_integral_commutator_expansion, ad_zero_2, zero_mulVec, o] at this
      simpa using (smul_eq_zero.1 this.symm).resolve_right (ModularBranchData.eval_ne_zero_iff_eventually P' σ' i)), (coordinate_system_nonsingular P' D'.mem).2⟩
    (exists_nonscalar_commuting_matrix P' D'.mem cm transform_polynomial_pair (((blm_100 (b 1)).trans (Nat.le_mul_of_pos_right _ pair_eq_code_of_equality)).trans e))
    ⟨s1, _, mem_connectedComponentIn D'.mem, E, r, A, P', cm, transform_polynomial_pair, t.1, t.2, mul_vec_eq_zero_of_det_ne_zero⟩
  refine ⟨D', _, (scaled_mul_mem_filtration D'.L ℤ).det.natAbs, le_trans (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (abs_le_of_dependence (det_complexity_bound g (b 7)
      (((Fintype.card_fin _).trans_le s1.2.1.1).trans (up g R 4 7)) (weighted_irreducibility_form g (height_growth_bounds_iff.1 s1).1))))) (h.valuation_le_aeval_pow R 8),
    hypersurface_root_condition.mono (h.valuation_le_aeval_pow R 4) ⟨invariant_lie_range s2, f, E, ⟨s1, mul_vec_eq_zero_of_det_ne_zero.1, vacuum_relations_of_full P' cm ⟨transform_polynomial_pair, t.1, t.2, σ', o ▸ z⟩, fun _ σ ν v => (w σ).2 ν (parameter_condition_trans (w σ).1 v),
      fun _ => mul_vec_eq_zero_of_det_ne_zero⟩, q, ql.trans (up g R 2 4), p1, p2, fun ν n1 power_growth_estimate_of_le_pow g g1 g2 => sp ν n1 power_growth_estimate_of_le_pow g g1 (g2.trans
        (((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun ℚ)).trans d1.2.1.1))⟩,
    ⟨y', t', m, ϱ, ψ, a', z', e', dt.mono (h.valuation_le_aeval_pow R 5)⟩, ⟨⟨1, one_pos, le_rfl, fun i j => by simp⟩,
      (LinearMap.finrank_range_of_inj i).trans (finrank_fin_fun ℚ), l.lie,
      fun y h => (congrArg (· ∈ D'.X) (add_zero _)).mp (l.mem y (commute_ad.le h)), by simp, f.2.trans (Submodule.span_mono ?_)⟩, WeightedIrreducibilityBounds.mono (h.valuation_le_aeval_pow R 4) s2⟩
  rintro _ ⟨ω, c, _, ⟨v, rfl⟩, rfl⟩
  exact ⟨ω, v, c, rfl⟩
end PolynomialMethods.prime_finset_condition_6
