import P.TrdegOfIndependentCoordinatePolynomial_M35841
import P.ExistsExponentialCountingParameters_M51132
import P.ValuationBoundOfDerivationStability_M19108
import P.ScaledSpanPowMulMem_M04868
import P.AevalMapSubring_M45552

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods.Z.MatrixPolynomialBounds
open finite_scale_index finite_scale_index.Z finite_scale_index.H Matrix MvPolynomial
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding Indep)
open polynomial_ideal_degree_condition (RationalBoxApproximation iterated_ratio_closure transform_bivariate)
attribute [local irreducible] A

theorem analytic_invariant_function_property (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) (p1 : SiegelGeometry.F.scaled_corrections_mem_valuation_subring) (s1 : SiegelGeometry.scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.scalar_extension_condition_1.finite_place_chordal_distance_properties) (sec : polynomial_atlas_analytic_regularity) (bounded_relation_complexity_of_section_coordinate : global_valuation_condition_4) (ib : number_field_valuation_hypothesis_1) (admissible_polynomial_family_estimate : number_field_absolute_value_condition_10) :
    valuation_condition_of_height_and_relations := by
  intro finite_type_of_open_fiber_point hn eq sp weighted_product_pos_and_bound derivative_transformed_section norm_bound_operator_action separating_coordinates_smul s κ _ η I R b n pre ι _ J k _ y n' hI ⟨c₀, hc₀⟩ ⟨h, Ξ, m, i, e, C, le, symmetric_shear_conjugation, H, H0⟩ hy ind hk
  classical
  obtain ⟨δ, S⟩ := polynomial_ideal_degree_condition.exists_independent_derivation_approximation η I pre.1
  have projective_family_weight_2 := (valuation_map_le_one_of_mem pre.1).trans n
  obtain ⟨E, hE⟩ : ∃ E, E = 3 ^ i * e := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * E * s + s + 1 := ⟨_, rfl⟩
  have nm := exists_exponential_counting_parameters b le projective_family_weight_2 hE ht
  have B : ∀ j, ContainsSpecialLinear_1 (A j R) := fun j => scale_estimate_of_bounds b (le_expanded_bound_of_level_le j R)
  have directional_valuation_bounds : ∀ i j k, i + j ≤ k → A i (A j R) ≤ A k R := fun i j k h => (scale_add i j R).trans_le (stage_bound_mono_1 h R)
  obtain ⟨extension_set_of_finset, fr⟩ := separating_coordinates_smul ℂ κ s (A 1 R) δ η I (B 1) (n.trans (le_expanded_bound_of_level_le 1 R)) S (pre.mono (le_expanded_bound_of_level_le 1 R)).2 (t * i + 1) (by omega)
  obtain ⟨L, hL⟩ : ∃ L, L = iterated_ratio_closure δ (Set.range η ∪ Set.range η⁻¹) (t * i + 1) := ⟨_, rfl⟩
  rw [← hL, ← iterate_bound_succ] at extension_set_of_finset fr
  have : Fintype L := (hL ▸ S.arithmetic_matrix_domain_of_action _).fintype
  replace extension_set_of_finset : ∀ j, 2 ≤ j → Fintype.card L ≤ A j R := fun j l => (Nat.card_eq_fintype_card.ge.trans extension_set_of_finset).trans (stage_bound_mono_1 l R)
  let π : κ → L := fun c => ⟨η c, hL.ge (polynomial_ideal_degree_condition.mono (Nat.zero_le _) (.inl ⟨c, rfl⟩))⟩
  let ξ : L → ℂ := fun a => RingHom.id ℂ a
  choose fa fb f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine using fun q : L => fr q q.2
  have local_property_of_uniform_presentations : FermionicVacuumRelations (A 8 R) ξ (π ∘ I) := ⟨pre.1, fun q => (eq s κ η I _ (B 3) (n.trans (le_expanded_bound_of_level_le _ _)) (pre.mono (le_expanded_bound_of_level_le _ _)) q
    (projector_data_mono (K.projector_data_of_eval_ratio (B 2) (n.trans (le_expanded_bound_of_level_le _ _)) (zero_free_polydisc_of_coeff_dependent (f1 q)) (zero_free_polydisc_of_coeff_dependent (f2 q)) ((eval_jacobian_minor _ _).trans_ne (map_ring_bifiltration_exp_mul_exp q))
      (by rw [eval_jacobian_minor, eval_jacobian_minor]; exact lie_bracket_matrix_intertwine q)) (directional_valuation_bounds 1 2 3 le_rfl))).mono (directional_valuation_bounds _ 3 8 (by omega))⟩
  obtain ⟨g, f, g1, nz, transform_lift_condition_1⟩ := polynomial_ideal_degree_condition.differentiable_at_of_commutes_with_i (RingHom.id ℂ) π (I := I) (η := η) sec S hL.ge (fun c => .inl ⟨c, rfl⟩) local_property_of_uniform_presentations.is_transcendence_basis_sum_elim rfl symmetric_shear_conjugation H H0
  rw [← hE] at transform_lift_condition_1
  have u0 : (π (J c₀)).1 = 1 := hc₀
  obtain ⟨a₀, a0, b₀, exi_122, transfer_invariant_valuation_predicate, hz⟩ := polynomial_ideal_degree_condition.polynomial_absolute_value_bound_1 (RingHom.id ℂ) p1 bounded_relation_complexity_of_section_coordinate ib S hL.ge (fun c => π (J c)) u0 (by positivity) g1 nz transform_lift_condition_1
  have pr := (p1 L Alg_100 ξ).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have h_loc_10482 := stage_bound_mono_1 (show 1 ≤ 8 by omega) R
  have lie_normalizer_reduction_1 := stage_bound_mono_1 (show 8 ≤ 10 by omega) R
  obtain ⟨a₁, b₁, d1, d2, evr_100, e1⟩ := weighted_product_pos_and_bound s L ξ _ _ (B 8) (extension_set_of_finset 8 (by omega)) local_property_of_uniform_presentations a₀ b₀ (|C| ^ t) exi_122 fun y hy u => (transfer_invariant_valuation_predicate y hy u).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega)) (by positivity))
  let G : Set L × L × L × L → MvPolynomial L ℂ := fun u => X u.2.1 ^ t * X u.2.2.1 ^ E * X u.2.2.2 ^ (m * t + E)
  obtain ⟨a₂, b₂, p2, projection_eq_of_bracket_eq_zero, power_growth_estimate_of_le_pow, hQ⟩ := derivative_transformed_section s L ξ _ _ (B 10) (extension_set_of_finset 10 (by omega)) (local_property_of_uniform_presentations.mono lie_normalizer_reduction_1) {u // ∃ Q, CompatibleRingLift ξ (a₁ * G u) b₁ u.1 Q} a₁ b₁
    (fun u => G u.1) (fun u => u.1.1) ((scalar_tower_polynomial_comparison (B 9) (extension_set_of_finset 9 (by omega))).trans (directional_valuation_bounds 1 9 10 le_rfl)) (d1.trans (directional_valuation_bounds _ 8 10 (by omega)))
    (d2.trans (directional_valuation_bounds _ 8 10 (by omega))) (fun c => (pr.mem_or_mem c).elim (fun c => (pr.mem_or_mem (by
      have := add_mem e1 (Ideal.mul_mem_right b₀ _ c)
      rwa [sub_add_cancel] at this)).elim a0 evr_100) evr_100) fun u => ⟨zero_free_polydisc_monomial_1 (B 10) s1 _ _ _ (by omega), u.2⟩
  have scale_pow_le := directional_valuation_bounds 40 10 60 (by omega)
  replace p2 := zero_free_polydisc_mono p2 scale_pow_le
  replace projection_eq_of_bracket_eq_zero := zero_free_polydisc_mono projection_eq_of_bracket_eq_zero scale_pow_le
  have partial_derivative_relations : ∀ {P : MvPolynomial L ℂ}, ZeroFreePolydisc (A 60 R) P → eval ξ P = 0 → P ∈ polynomial_relation_ideal Alg_100 ξ := fun p u =>
    Ideal.subset_span ⟨fun m => algebraic_of_dependent_1 (p.2 m), u⟩
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using local_property_of_uniform_presentations.2
  have bounded_decomposition_of_component_bounds : ∀ j ≤ 63, Indep ((fun j => (y j : ℂ)) ∘ I) (A 7 (A j R)) := fun j l => scalar_extension_independent.1 (indep_of_le_1 ind (directional_valuation_bounds 7 j 70 (by omega)))
  obtain ⟨y', -, e', u1⟩ := (pre.mono (le_expanded_bound_of_level_le 2 R)).ext eq (B 2) (n.trans (le_expanded_bound_of_level_le _ _)) (P := fun q : L => map (algebraMap ℤ ℂ) (fb q))
    (fun q => ⟨zero_free_polydisc_of_coeff_dependent (f2 q), (eval_jacobian_minor _ _).trans_ne (map_ring_bifiltration_exp_mul_exp q)⟩) sp (extension_set_of_finset 2 le_rfl) id rfl hy (bounded_decomposition_of_component_bounds 2 (by omega))
  obtain rfl : y' = fun j => (y j : ℂ) := e'
  have h_loc_19265 := (exists_admissible_scale_index (B 59)).trans (directional_valuation_bounds 1 59 60 le_rfl)
  have h_loc_11537 := (exists_admissible_scale_index (B 65)).trans (directional_valuation_bounds 1 65 66 le_rfl)
  obtain ⟨x, hx, ex, mem_of_differential_valuation⟩ := (local_property_of_uniform_presentations.mono (stage_bound_mono_1 (show 8 ≤ 60 by omega) R)).ext eq (B 60) (extension_set_of_finset 60 (by omega))
    (P := fun o : Option (Option L) => o.elim a₂ fun o => o.elim b₂ fun q =>
      map (algebraMap ℤ ℂ) (rename (fun o : Option _ => o.elim q (π ∘ I)) (pderiv none (Q q))))
    (Option.rec ⟨p2, fun u => power_growth_estimate_of_le_pow (Ideal.mul_mem_right _ _ (partial_derivative_relations p2 u))⟩ (Option.rec ⟨projection_eq_of_bracket_eq_zero, fun u => power_growth_estimate_of_le_pow (Ideal.mul_mem_left _ _ (partial_derivative_relations projection_eq_of_bracket_eq_zero u))⟩
      fun q => ⟨zero_free_polydisc_mono (zero_free_rename_pderiv (B 8) s1 mul_vec_eq_zero_of_det_ne_zero (bracket_quadratic_form_le q) _ _) (directional_valuation_bounds 1 8 60 (by omega)), ((eval_jacobian_minor _ _).trans (aeval_rename_option_1 ξ q _)).trans_ne (eva_104 q)⟩)) sp
    (by have := extension_set_of_finset 59 (by omega); have := K.P.exists_rescaled_parameter_bounds (B 59) (k := 2); rw [Fintype.card_option, Fintype.card_option]; omega)
    π rfl hy (bounded_decomposition_of_component_bounds 60 (by omega))
  have exp_ad_of_small_fixed_vector : ∀ q, x q ∈ k := fun q => by
    have := aeval_eq_zero_of_relation hx (X q * rename π (fb q) - rename π (fa q)) (by
      rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename]; exact sub_eq_zero.2 (lie_bracket_matrix_intertwine q))
    rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename, ex, sub_eq_zero] at this
    rw [eq_div_of_mul_eq ((eval_jacobian_minor _ _).symm.trans_ne (u1 q)) this, ← rational_box_approximation_of_definable_1, ← rational_box_approximation_of_definable_1]
    exact div_mem (Subtype.prop _) (Subtype.prop _)
  obtain ⟨Y, rfl⟩ : ∃ Y : L → k, x = fun q => (Y q : ℂ) := ⟨fun q => ⟨_, exp_ad_of_small_fixed_vector q⟩, rfl⟩
  obtain rfl : y = Y ∘ π := funext fun c => Subtype.ext (congrFun ex c).symm
  obtain ⟨z, hz'⟩ : ∃ z : k, (z : ℂ) = eval (fun q => (Y q : ℂ)) a₂ / eval (fun q => (Y q : ℂ)) b₂ :=
    ⟨⟨_, div_mem (eval_mem (fun i _ => hk _ (p2.2 i)) exp_ad_of_small_fixed_vector) (eval_mem (fun i _ => hk _ (projection_eq_of_bracket_eq_zero.2 i)) exp_ad_of_small_fixed_vector)⟩, rfl⟩
  refine (top h0 (admissible_polynomial_family_estimate finite_type_of_open_fiber_point hn) (I := π ∘ I) (a := m * t + E) (m := A 1 (A 60 R)) S hL.ge (fun c => π (J c)) u0 hx
    (fun a => (hI a).imp fun c => congrArg π) (fun q => ⟨closed_projective_embedding_scalar_extension (bracket_quadratic_form_le q) (stage_bound_mono_1 (show 8 ≤ 66 by omega) R), definable_formula_exists_arrays q, fun c => mem_of_differential_valuation (some (some q))
      ((eval_jacobian_minor _ _).trans ((rational_box_approximation_of_definable_1 Y _).symm.trans (congrArg Subtype.val ((aeval_rename_option_1 Y q _).trans c))))⟩)
    (mul_ne_zero (Nat.cast_ne_zero.2 (A 60 R).factorial_ne_zero) (show z ≠ 0 from fun c => div_ne_zero (mem_of_differential_valuation none) (mem_of_differential_valuation (some none))
      (hz'.symm.trans (congrArg Subtype.val c)))) ht (B 66) (by
        have := extension_set_of_finset 65 (by omega); have := directional_valuation_bounds 1 60 65 (by omega); have := le_expanded_bound_of_level_le 65 R; have := stage_bound_mono_1 (show 1 ≤ 65 by omega) R; omega)
    (indep_of_le_1 ind (directional_valuation_bounds 4 66 70 le_rfl)) fun v τ t0 wed_100 x' x₁ c p q o hp hq => ?_).trans_eq (by rw [scale_add])
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := hQ ⟨(_, π (J c), p, q), (hz _ x' x₁ c p q o hp hq).imp fun _ => trdeg_of_independent_coordinate_polynomials pr exi_122 (by
    convert Ideal.mul_mem_right (G (∅, π (J c), p, q)) _ e1 using 1
    simp only [G]; ring)⟩
  have := tez_100.2 _ hx (show eval _ b₂ ≠ 0 from mem_of_differential_valuation (some none))
  simp only [G, map_mul, map_pow, eval_X] at this
  rw [mul_div_right_comm, ← hz'] at this
  rw [mul_assoc]
  refine norm_bound_operator_action k {q | v (Y q) ≤ 1} _ W v τ (fun q => Y q.1) _ (B 60) ((Fintype.card_subtype_le _).trans (extension_set_of_finset 60 (by omega))) hk tez_100.1 (twm_100.trans scale_pow_le)
    (fun i => zero_free_polydisc_mono (analytic_tensor_entry i) scale_pow_le) t0 wed_100 (fun q => q.2) ?_
  push_cast
  exact this
theorem field_matrix_of_chordal_bounds (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) (p1 : SiegelGeometry.F.scaled_corrections_mem_valuation_subring) (s1 : SiegelGeometry.scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.scalar_extension_condition_1.finite_place_chordal_distance_properties) : valuation_condition_of_height_and_relations :=
  analytic_invariant_function_property h0 p1 s1 mul_vec_eq_zero_of_det_ne_zero finite_scale_index.Z.A.valuation_bound_of_derivation_stability finite_scale_index.Z.A.analytic_multivariate_polynomial finite_scale_index.Z.A.admissible_weight_of_valuation_hypothesis PolynomialAbsoluteValue_2.analytic_matrix_criterion_1
end PolynomialMethods.Z.MatrixPolynomialBounds
