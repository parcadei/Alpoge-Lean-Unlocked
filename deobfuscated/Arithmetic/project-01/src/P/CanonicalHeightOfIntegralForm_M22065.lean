import P.RationalBoxApproximation_M48317
import P.FgAdjoinAndIsTranscendenceBasis_M78645
import P.TraceSpanOfPairedScalars_M89645
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P
open CategoryTheory AlgebraicGeometry int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix Module Additive NumberField
open w_arith.AbelianHeights_1 (AbelianVariety_1)

theorem canonical_height_of_integral_form (canonical_heights_of_absolute_bound : CanonicalHeights_1.ackermann_growth_inequalities) (canonical_height_reduction : CanonicalHeights_1.graded_vanishing_filtration_bound_2) (mod : CanonicalHeights_1.uniform_valuative_condition) (vanishing_of_monomial_relations : CanonicalHeights_1.irreducibility_polynomial_measure_condition) (canonical_height_group_property_1 : CanonicalHeights_1.arithmetic_scheme_condition_2) (group_action_of_lie_data : CanonicalHeights_1.complex_family_condition) (inv : CanonicalHeights_1.integral_form_condition)
    (iso : CanonicalHeights_1.square_corner_polynomial_hypothesis) (canonical_height_group_property : CanonicalHeights_1.arithmetic_differential_hypothesis) (homogeneous_system_of_integral_extension : CanonicalHeights_1.etale_solution_specialization_lift) (canonical_height_of_finite_fibers : CanonicalHeights_1.theta_number_field_differential_condition) (scalar_tower_polynomial_comparison : CanonicalHeights_1.dedekind_number_field_condition_21) (isolate_weight_component : CanonicalHeights_1.prime_ideal_condition_9) (ind : CanonicalHeights_1.analytic_differentiability_condition_3) (binary_quadratic_form : CanonicalHeights_1.linear_lift_of_pushforward)
    (exists_generators_and_derivations : CanonicalHeights_1.exists_compatible_level_operators) (rat : CanonicalHeights_1.theta_valuation_condition) : CanonicalHeights_1.graded_vanishing_filtration_height_bound := by
  intro K _ A m c s hA t ⟨n, n0, ge⟩
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := homogeneous_system_of_integral_extension _ s.e s.W s.κ s.ε s.θ s.dyadic_quadratic_valuation_bound
  have dyadic_quadratic_valuation_bound := exists_generators_and_derivations K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, e2, -, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := isolate_weight_component K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨c1, c2, -, -, curve_point_bound_of_auxiliary_bounds⟩ := (scalar_tower_polynomial_comparison K A m c).2.2 s.y s.emb.scalar_tower_polynomial_comparison
  obtain ⟨L', G, eq, zero_dependent_over_transport, -⟩ := mod _ T _ s.k _ _ x _ τ dyadic_quadratic_valuation_bound
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := vanishing_of_monomial_relations _ T x L' eq.mem_of_coordinate_extension
  obtain ⟨Λ, u, H, ϑ, base_point_free_section_bound, uniform_arithmetic_bounds, exists_finite_valuation_cover_2⟩ := canonical_height_group_property_1 _ s.e s.W s.κ s.ε s.θ s.dyadic_quadratic_valuation_bound T x τ ρ pt
  obtain ⟨J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := inv _ s.e s.W s.κ s.ε s.θ s.dyadic_quadratic_valuation_bound T x τ ρ pt
  have analytic_at_of_local_condition : s.l ≠ 0 := s.un.iso.ne
  have sp := canonical_height_of_finite_fibers _ s.e s.W s.κ s.ε s.θ s.dyadic_quadratic_valuation_bound s.k s.fd.1 fun γ N n0 => (s.law γ N n0).imp fun U u => ⟨u.1, u.2.1, trivial⟩
  have fin := ComplexMatrix_2.weighted_power_estimate_1 _ _ _ _ _ _ _ finrank_pos s.fd.2 (ack_pos _ _) ((canonical_heights_of_absolute_bound _).1 (Nat.pos_of_ne_zero hA)).1
    (ack_le_ack (Nat.le_succ 10) le_rfl) t
  generalize (2 * finrank ℚ s.k) ^ ack 7 (8 * A.dim) = C at sp fin
  obtain ⟨⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, polynomial_family_relation_of_det_bound, ad, cont_diff_at_smul_fderiv_apply⟩ := GroupPowers.additive_closure_of_sub s.Hom F ⟨_, (e1 4).1⟩ fun a ha b hb =>
    ⟨GroupPowers.fg_adjoin_and_is_transcendence_basis s ha hb, (hF a ha).2.2.2.2.1 b hb⟩
  have hY : ∀ y : SeparatingLevelCoordinates (8 * A.dim) (8 * A.dim), (RelativelyClosedPullbackField s.W s.W C y ∧ ∀ l ∈ NondegenerateAdjointRepresentation _, y l ∈ NondegenerateAdjointRepresentation _) → y ∘ₗ ψ 4 ∈ s.Hom := fun y hy =>
    ⟨(finite_prime_condition_of_max_valuation_diff C y hy.1).imp fun N h => h.1, fun a ha => hy.2 _ ((e1 4).1.2 a ha)⟩
  obtain ⟨S, hS⟩ : ∃ S : Set T, ∀ b, b ∈ S ↔ ∃ (y : SeparatingLevelCoordinates (8 * A.dim) (8 * A.dim)) (P : CanonicalHeights_1.cartier_image_condition A),
    (RelativelyClosedPullbackField s.W s.W C y ∧ ∀ l ∈ NondegenerateAdjointRepresentation _, y l ∈ NondegenerateAdjointRepresentation _) ∧ c.iff_exists_bounded_block_data P ≤ t ∧ b = F (y ∘ₗ ψ 4) (up A P) := ⟨Set.ofPred _, fun _ => Iff.rfl⟩
  obtain ⟨Γ, hΓ⟩ := u1 (AddSubgroup.closure S)
  have shifted_commutator_sandwich_eq_zero : ∀ P, c.iff_exists_bounded_block_data P ≤ t → ∀ y ∈ AddSubgroup.closure {y' | RelativelyClosedPullbackField s.W s.W C y' ∧ ∀ l ∈ NondegenerateAdjointRepresentation _, y' l ∈ NondegenerateAdjointRepresentation _},
      y ∘ₗ ψ 4 ∈ s.Hom ∧ F (y ∘ₗ ψ 4) (up A P) ∈ AddSubgroup.closure S := fun P hP y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact ⟨hY y hy, AddSubgroup.subset_closure ((hS _).2 ⟨y, P, hy, hP, rfl⟩)⟩
    | zero => rw [LinearMap.zero_comp, determinant_product_equations_of_fintype]; exact ⟨map_zeta_ratio_inv_action, zero_mem _⟩
    | add a b _ _ ha hb => rw [LinearMap.add_comp, (ad _ ha.1 _ hb.1).2]; exact ⟨(ad _ ha.1 _ hb.1).1, add_mem ha.2 hb.2⟩
    | neg a _ ha => rw [LinearMap.neg_comp, (polynomial_family_relation_of_det_bound _ ha.1).2]; exact ⟨(polynomial_family_relation_of_det_bound _ ha.1).1, neg_mem ha.2⟩
  have mul_106 : ∀ i, ∀ R ∈ CanonicalHeights_1.module {P | c.iff_exists_bounded_block_data P ≤ t}, F (s.l • ψ i) (up A R) ∈ AddSubgroup.closure S := fun i R hR => by
    refine (AddSubgroup.closure_le (AddSubgroup.comap ((F (s.l • ψ i)).comp (up A)) (AddSubgroup.closure S))).2 ?_ hR
    rintro _ ⟨P, hP, f, hf, rfl⟩
    obtain ⟨a, y, -, a2, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := integral_polynomial_hypothesis_of_aux_conditions f i hf
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := shifted_commutator_sandwich_eq_zero P hP y (sp y mixed_anticommutator_eq_scaled_delta y2)
    have distinguished_value_2 : y ∘ₗ ψ 4 = (s.l • ψ i) ∘ₗ a := h_le_4472
    rw [distinguished_value_2] at bracket_quadratic_form_le definable_formula_exists_arrays
    rw [(hF _ (cont_diff_at_smul_fderiv_apply _ (e1 i).1 _).1).2.2.2.2.2 f a hf bracket_quadratic_form_le a2, ← (binary_quadratic_form K A m c s f hf).2.2.1] at definable_formula_exists_arrays
    exact definable_formula_exists_arrays
  have scaled_product_le_scaled_sq : ∀ b, τ b ∈ Γ := fun b => by
    rw [e2 b, map_sum]
    refine sum_mem fun i _ => ?_
    have h1 := cont_diff_at_smul_fderiv_apply _ (cont_diff_at_smul_fderiv_apply _ (e1 i).1 s.l).1 n
    obtain ⟨w, hw⟩ := GroupPowers.hol_100 (ψ i) n0 analytic_at_of_local_condition (s.φ i b)
    have h2 := ((canonical_height_group_property (TranslatedThresholdFamily A) _ _ s.y (x ∘ F (n • s.l • ψ i)) (RingEquiv.refl Q) (AddEquiv.refl _)
      (fun a => ⟨c1 a, (dyadic_quadratic_valuation_bound.ext L hL).ne _⟩) c2 (hF _ h1.1).2.1 fun a => ⟨1, one_ne_zero, (one_smul Q (s.y a)).symm⟩).1 _).1
      (curve_point_bound_of_auxiliary_bounds {R | n • R ∈ CanonicalHeights_1.module {P | c.iff_exists_bounded_block_data P ≤ t}} ge (s.π w))
    rw [← hw, ← (hF _ h1.1).2.2.1]
    refine hΓ.ge fun e p hp => h2 e p ?_
    rintro _ ⟨R, hR, rfl⟩
    refine hp _ (show F (n • s.l • ψ i) (up A R) ∈ AddSubgroup.closure S from ?_)
    rw [h1.2, AddMonoidHom.nsmul_apply, ← map_nsmul, ← map_nsmul]
    exact mul_106 i _ hR
  have C0 : (0 : ℝ) ≤ 16 * C + 1 := by positivity
  have connected_invariant_open_comparison : ∀ b ∈ S, LocalAutomorphismCompatibility s.k (x b) ∧ exists_ring_realization_of_stabilizer (ht ∘ x) b ≤ (16 * C + 1) * max t 0 := fun b hb => by
    obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
    obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt _ (hY y hy) _ C (hF _ (hY y hy)).1 (finite_prime_condition_of_max_valuation_diff C y hy.1) P
    exact ⟨r1, r2.trans (mul_le_mul_of_nonneg_left (hP.trans (le_max_left _ _)) C0)⟩
  have card_orthogonal_set_le : ∀ b, b ∈ is_algebraic_of_mem_adjoin_1 x (AddSubgroup.closure S) := fun b e p hp => dyadic_quadratic_valuation_bound.dense b e p (by
    rintro _ ⟨a, rfl⟩
    exact hΓ.le (scaled_product_le_scaled_sq a) e p hp)
  have differential_generating_system_seven : ∀ b ∈ AddSubgroup.closure S, LocalAutomorphismCompatibility s.k (x b) := fun b hb => by
    induction hb using AddSubgroup.closure_induction with
    | mem b hb => exact (connected_invariant_open_comparison b hb).1
    | zero => exact zero_dependent_over_transport
    | add a b _ _ ha hb => exact (mem_subfield_of_algebraic_sequence s.k eq.generated_algebra_1 a b ha hb).1
    | neg a _ ha => rw [← zero_sub]; exact (mem_subfield_of_algebraic_sequence s.k eq.generated_algebra_1 0 a zero_dependent_over_transport ha).2
  have exists_injective_matrix_extension : ∀ z, ∃ b, eve_101 s.W b = z := fun z => s.dyadic_quadratic_valuation_bound.sg.exists_continuous_linear_equiv_uniformization.elim fun P hP => hP ▸ P.surjective z
  have differential_generating_system_2 : RationalBoxApproximation Λ u (AddSubgroup.closure S) := fun N hN => ComplexMatrix_2.trace_span_of_paired_scalars base_point_free_section_bound.base.ker.1 N.mulVecLin.toAddMonoidHom hN fun b hb => by
    obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
    obtain ⟨y', mixed_anticommutator_eq_scaled_delta, y2⟩ := ComplexMatrix_2.exists_scale_matrix_representation (W := s.W) (N := N) fun a ha => by
      obtain ⟨a', e⟩ := exists_injective_matrix_extension (N *ᵥ eve_101 s.W a)
      exact ⟨a', (uniform_arithmetic_bounds.exists_kernel_vector_or_bounded_multiplier a').1 (by rw [e]; exact hN _ ((uniform_arithmetic_bounds.exists_kernel_vector_or_bounded_multiplier a).2 ha)), e⟩
    obtain ⟨N₀, h₀, -⟩ := hy.1
    obtain ⟨N₁, h₁⟩ := (hY y hy).1
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := shifted_commutator_sandwich_eq_zero P hP (y' ∘ₗ y) (sp _ ⟨N * N₀, fun a => (mixed_anticommutator_eq_scaled_delta (y a)).trans (by rw [h₀, mulVec_mulVec])⟩
      fun l hl => y2 _ (hy.2 l hl))
    obtain ⟨z, hz⟩ := s.emb.base.exists_theta_mem_mul_with_smul_identity (up A P)
    obtain ⟨v, wed_100⟩ := exists_injective_matrix_extension (N₁ *ᵥ z)
    obtain ⟨v', hv'⟩ := exists_injective_matrix_extension (N *ᵥ eve_101 s.W v)
    refine ⟨eve_101 s.W v, _, definable_formula_exists_arrays, (uniform_arithmetic_bounds.transfer_invariant_valuation_predicate _ _).2 ((hF _ (hY y hy)).1 N₁ h₁ z _ v hz wed_100), ?_⟩
    have := (uniform_arithmetic_bounds.transfer_invariant_valuation_predicate _ _).2 ((hF _ bracket_quadratic_form_le).1 (N * N₁) (fun a => (mixed_anticommutator_eq_scaled_delta ((y ∘ₗ ψ 4) a)).trans (by rw [h₁, mulVec_mulVec])) z _ v' hz
      (by rw [hv', wed_100, mulVec_mulVec]))
    rw [hv'] at this
    exact this
  obtain ⟨r1, r2⟩ := canonical_height_reduction _ T _ s.k _ _ x _ τ dyadic_quadratic_valuation_bound _ S ((16 * C + 1) * max t 0) s.fd.2 (mul_nonneg C0 (le_max_right _ _))
    ((group_action_of_lie_data _ _ _ s.e Λ u H ϑ x base_point_free_section_bound).1 _ (ComplexMatrix_2.ack_lower_bounds 5 _ le_rfl)) connected_invariant_open_comparison card_orthogonal_set_le fun σ =>
      iso _ T _ s.k _ _ x _ τ dyadic_quadratic_valuation_bound s.e _ Λ u H ϑ s.W ρ J _ σ base_point_free_section_bound uniform_arithmetic_bounds exists_finite_valuation_cover_2 derivation_coordinate_eq_sum deriv_eq_sub_base_value differential_generating_system_seven card_orthogonal_set_le differential_generating_system_2
  exact ⟨r1.trans (fin r1), fun n a => (r2 n a).trans (fin r1)⟩

end CanonicalHeights_1.P
