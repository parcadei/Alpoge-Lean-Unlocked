import P.ExistsExponentialCountingParameters_M24869
import P.WeightedAutomorphyPolynomialRelation_M71895
import P.SaturationOfDivisorData_M51627

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open SiegelGeometry Matrix Complex MvPolynomial differentiable_function_integral_estimate differentiable_function_integral_estimate.subfield_descent
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images Le exp_iterate_add bound_mono_right exp_bound_mono le_expansion exists_alg_hom_of_relations valuation_comparison_of_relations)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g n M : ℕ}

def polynomial_sum_range_bound (o : analytic_index_space (n + 1)) : analytic_index_space (n + 1) := if exi_110 o 0 = 1 then some ⟨(0, 0), le_rfl⟩ else none
def period_pairing_sequence (o : analytic_index_space (n + 1)) (j : Fin n) : analytic_index_space (n + 1) := if exi_110 o j.succ = 1 then some ⟨(j.succ, j.succ), le_rfl⟩ else none
theorem reduction_succ_eq_zero (o : analytic_index_space (n + 1)) : exi_110 (polynomial_sum_range_bound o) 0 = exi_110 o 0 ∧ ∀ j : Fin n, exi_110 (polynomial_sum_range_bound o) j.succ = 0 := by
  unfold polynomial_sum_range_bound
  split_ifs with h
  · exact ⟨by rw [h]; simp [exi_110], fun j => by simp [exi_110]⟩
  · exact ⟨((reduction_eq_zero_or_one o 0).resolve_right h).symm, fun _ => rfl⟩
theorem local_reduction_exponential_identity (evr_100 : vector_submodule_of_matrix) {T : WittCoordinateLift (g + (n + 1))} (h : T ∈ theta_coordinate_value_pow_four_transform g (n + 1)) (o : analytic_index_space (n + 1)) (c : FiniteRelationWitnesses g M) :
    co M T (polynomial_sum_range_bound o, c) = exi_113 M (local_component_lifting T) (fun i => elliptic_quotient_parameter T i 0 * exi_110 o 0) c * eval_product_coeff_relation (subfield_descent.exists_bounded_conjugate_cocharacter o 0 0 * is_semisimple_ad_of_commuting T 0 0) := by
  rw [coefficient_eq_mul_exp evr_100 h]
  congr 2
  · funext i; simp [mulVec, dotProduct, Fin.sum_univ_succ, (reduction_succ_eq_zero o).1, (reduction_succ_eq_zero o).2]
  · simp [exists_galois_equivariant_injection, subfield_descent.exists_bounded_conjugate_cocharacter, trace, mul_apply, Fin.sum_univ_succ, (reduction_succ_eq_zero o).1, (reduction_succ_eq_zero o).2]
theorem involution_bound_add (H : WeightedAutomorphyFactor) (evr_100 : vector_submodule_of_matrix) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (v : power_series_order_ideal g → ℝ) {y : Fin n → ℂ} (hy : ∀ j, y j ≠ 0) (t : ℂ)
    (o : analytic_index_space (n + 1)) (c : FiniteRelationWitnesses g M) : co M (field_range_le_of_ratios_generate τ (commuting_span_involution_bound n v) (eta_100 y + t • single 0 0 1)) (o, c) =
      exi_113 M τ (fun i => v i * exi_110 o 0) c * eval_product_coeff_relation (subfield_descent.exists_bounded_conjugate_cocharacter o 0 0 * t) * ∏ j, if exi_110 o j.succ = 1 then y j else 1 := by
  rw [coefficient_eq_mul_exp evr_100 (H.pow_mul_mem_of_span_mul_le hτ _ (symmetric_single_perturbation y t)), H.local_component_lifting_recover hτ _ (symmetric_single_perturbation y t), H.quotient_parameter_reconstruction hτ _ (symmetric_single_perturbation y t),
    H.recover_semisimple_parameter hτ _ (symmetric_single_perturbation y t), eval_shifted_monomial_1 (α := fun j => if exi_110 o j.succ = 1 then 1 else 0) (fun j => by
      rcases reduction_eq_zero_or_one o j.succ with h | h <;> simp [subfield_descent.exists_bounded_conjugate_cocharacter, h]) hy, mul_assoc]
  congr 2
  · funext i; simp [mulVec, dotProduct, commuting_span_involution_bound, Fin.sum_univ_succ]
  · simp only [pow_ite, pow_one, pow_zero]
theorem theta_matrix_eq_add (p : height_parameters_1 g n) (t : ℂ) : height_parameter_lift p t = exists_combined_theta_data p + conjugate_commutation_criterion g n t := by
  have : (diagonal (Fin.cons t fun j => log (p.2.2 j) / (Real.pi * I)) : WittCoordinateLift (n + 1)) = eta_100 p.2.2 + t • single 0 0 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [eta_100, diagonal_apply, single_apply, (Fin.succ_ne_zero _).symm]
  simp only [height_parameter_lift, this]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [exists_combined_theta_data, conjugate_commutation_criterion, idempotent_glue_mul, commuting_span_involution_bound]
theorem theta_coordinate_translation_1 (H : WeightedAutomorphyFactor) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (v : power_series_order_ideal g → ℝ) (y : Fin n → ℂ) (t : ℂ) :
    exists_combined_theta_data (τ, eve_101 τ v, y) + conjugate_commutation_criterion g n t = field_range_le_of_ratios_generate τ (commuting_span_involution_bound n v) (eta_100 y + (mem_of_automorphic_norm_identity τ v + t) • single 0 0 1) := by
  rw [combined_theta_data_apply, conjugate_commutation_criterion, ← H.add_block_eq_reconstruct hτ _ (symmetric_single_perturbation y _), add_assoc, ← add_smul]
theorem eval_single_add_sum_single {κ ι : Type} [Fintype ι] (x : κ → ℂ) (a : κ) (f : ι → κ) :
    exi_136 x (Finsupp.single a 1 + ∑ j, Finsupp.single (f j) 1) = x a * ∏ j, x (f j) := by
  rw [monomial_add_1, monomial_sum_eq_prod]; simp [exi_136]
def admissible_exponent_relation (g n M : ℕ) (β β' : is_admissible_complex_matrix g (n + 1) M →₀ ℕ) : Prop := β.degree = n + 1 ∧ β'.degree = n + 1 ∧
  ∀ p ∈ exists_etale_algebra_of_polynomials g n, ∀ t, exi_136 (co M (exists_combined_theta_data p + conjugate_commutation_criterion g n t)) β = exi_136 (co M (exists_combined_theta_data p + conjugate_commutation_criterion g n t)) β'
theorem balancing_of_weighted_automorphy (H : WeightedAutomorphyFactor) (general_position_polynomial_transform : polynomial_differential_condition_6) (evr_100 : vector_submodule_of_matrix) {T : WittCoordinateLift (g + (n + 1))} (h : T ∈ theta_coordinate_value_pow_four_transform g (n + 1)) (off : ∀ o, ∃ c, co M T (o, c) ≠ 0)
    (hb : ∀ β β', admissible_exponent_relation g n M β β' → exi_136 (co M T) β = exi_136 (co M T) β') :
    ∃ p ∈ exists_etale_algebra_of_polynomials g n, ∃ t, co M T = co M (exists_combined_theta_data p + conjugate_commutation_criterion g n t) := by
  obtain ⟨c₀, h₀⟩ := off none
  have key : ∀ o c, co M T (o, c) = co M T (polynomial_sum_range_bound o, c) * ∏ j : Fin n, if exi_110 o j.succ = 1 then
      co M T (some ⟨(j.succ, j.succ), le_rfl⟩, c₀) / co M T (none, c₀) else 1 := fun o c => by
    have := hb (Finsupp.single (o, c) 1 + ∑ _j : Fin n, Finsupp.single (none, c₀) 1)
      (Finsupp.single (polynomial_sum_range_bound o, c) 1 + ∑ j, Finsupp.single (period_pairing_sequence o j, c₀) 1) ⟨by simp [add_comm], by simp [add_comm],
        fun p hp t => by
          obtain ⟨τ, hτ, v, y, hy, rfl⟩ := exists_cone_coordinates general_position_polynomial_transform hp
          rw [eval_single_add_sum_single, eval_single_add_sum_single, theta_coordinate_translation_1 H hτ, involution_bound_add H evr_100 hτ v hy _ o, involution_bound_add H evr_100 hτ v hy _ (polynomial_sum_range_bound o), mul_assoc _ (∏ _, _),
            mul_assoc _ (∏ _, _), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          simp only [subfield_descent.exists_bounded_conjugate_cocharacter, of_apply, (reduction_succ_eq_zero o).1, (reduction_succ_eq_zero o).2, zero_ne_one, if_false, one_mul]
          refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
          unfold period_pairing_sequence
          split_ifs
          · rw [polynomial_specialization_at_rank_one_update H evr_100 hτ v hy, mul_comm]
          · rw [one_mul]⟩
    rw [eval_single_add_sum_single, eval_single_add_sum_single] at this
    rw [eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun _ _ => h₀) this, mul_div_assoc, ← Finset.prod_div_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    unfold period_pairing_sequence
    split_ifs
    exacts [rfl, div_self h₀]
  have hy : ∀ j : Fin n, co M T (some ⟨(j.succ, j.succ), le_rfl⟩, c₀) / co M T (none, c₀) ≠ 0 := fun j z => by
    obtain ⟨c, hc⟩ := off (some ⟨(j.succ, j.succ), le_rfl⟩)
    exact hc (by rw [key, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [z]; simp [exi_110]), mul_zero])
  refine ⟨(local_component_lifting T, eve_101 (local_component_lifting T) fun i => elliptic_quotient_parameter T i 0, _), ⟨h.2, hy⟩, is_semisimple_ad_of_commuting T 0 0 - mem_of_automorphic_norm_identity (local_component_lifting T) fun i => elliptic_quotient_parameter T i 0,
    funext fun x => ?_⟩
  rw [theta_coordinate_translation_1 H (τ := local_component_lifting T) h.2, add_sub_cancel, involution_bound_add H evr_100 (τ := local_component_lifting T) h.2 _ hy _ x.1 x.2, ← local_reduction_exponential_identity evr_100 h, ← key]

def field_polynomial_compatibility_1 : Prop := ∀ g M, Ari_100 6 g M → ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (dist_le_of_observable_family_close g r M 𝔲)
theorem polynomial_condition_of_valuation_growth (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) (symplectic_comparison_of_auxiliary_bounds : analytic_zero_locus_closedness) (go : square_corner_number_field_polynomial_condition) (sp : special_locus_height_condition) (mu' : field_polynomial_compatibility_1) (z : square_corner_polynomial_hypothesis_1) :
    orbit_height_of_height_degree_bound := by
  intro g n M hM hd Γ hN V is_adic_complete_span_singleton
  have H : WeightedAutomorphyFactor := ⟨G.f.matrix_nondegenerate, G.f.binary_map_property_1, l.scalar_field_condition, l.group_field_condition, l.continuous_group_condition, l.analytic_matrix_condition_20⟩
  have general_position_polynomial_transform := differential_condition_of_nondegenerate G.f.matrix_nondegenerate
  have us := analytic_reduction_of_span_bounds G.f l.scalar_field_condition l.group_field_condition l.continuous_group_condition l.analytic_matrix_condition_20 l.module_condition_1 l.analytic_matrix_condition_3 l.analytic_continuity_19 l.admissible_continuity l.finite_analytic_condition_6 b.hB1 b.adm_100
  have lv := valuation_polynomial_estimate_of_field_hypotheses hM hd
  have height_succ_le_pow_two : Ari_100 6 g M := lv.mono (by norm_num) le_rfl
  have g_of_lefschetz_and_symmetric_operators := (go g M height_succ_le_pow_two).good
  have combine_algebra_blocks := b.adm_100 g (n + 1) M _ _ g_of_lefschetz_and_symmetric_operators
  obtain ⟨⟨h_arg_14064, md'⟩, -⟩ := b.finite_index_condition_24 g (n + 1) M _ _ g_of_lefschetz_and_symmetric_operators
  obtain ⟨D₀, e, d1, d2⟩ := etale_matrix_lifting l.module_condition_1 combine_algebra_blocks md'
  obtain ⟨D⟩ := mu' g M height_succ_le_pow_two (n + 1) (successor_subspace n) is_symm_of_mem_successor
  have s1 := sp g M height_succ_le_pow_two _ _ D
  obtain ⟨P, hP⟩ := (l.group_field_condition g (n + 1)).2.1
  obtain ⟨aeval_tower_eq_eval_map, -⟩ := admissibility_of_siegel_coordinates G.f l.scalar_field_condition l.group_field_condition l.continuous_group_condition l.analytic_matrix_condition_20 l.module_condition_1 l.analytic_matrix_condition_3 l.matrix_module_condition_1 k.analytic_differential_condition_74 b.hB1 b.adm_100 b.finite_index_condition_24 b.group_admissibility symplectic_comparison_of_auxiliary_bounds g_of_lefschetz_and_symmetric_operators hM
    dvd_rfl D₀ (sp g M height_succ_le_pow_two _ _ D₀) (Γ := P) (fun γ => (hP γ).1) fun γ h _ => (hP γ).2 h
  obtain ⟨e1, e2⟩ := domain_pair_congr aeval_tower_eq_eval_map D₀.is_subalgebra_orbit_image
  have subgroup_image_eq_orbit := (matrix_differential_condition_transfer aeval_tower_eq_eval_map D₀.is_subalgebra_orbit_image).2.1 (G.f.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ D₀.model (sp g M height_succ_le_pow_two _ _ D₀)).1
  obtain ⟨c1, bounded_polynomial_projection⟩ := weighted_automorphy_polynomial_relation H general_position_polynomial_transform l.module_condition_1 G.f l.analytic_matrix_condition_3 k.analytic_differential_condition_74 b.hB1 b.adm_100 b.group_admissibility symplectic_comparison_of_auxiliary_bounds us
    (polynomial_condition_of_general_position H G.f.siegel_coordinate_condition G.f.siegel_matrix_condition l.module_condition_1 b.hB1 b.adm_100 general_position_polynomial_transform) g_of_lefschetz_and_symmetric_operators hM dvd_rfl D s1 hN V is_adic_complete_span_singleton
  obtain ⟨-, 𝔶, SelfAdjointLieProjection, v1, v2, v3, -⟩ := us g n M _ _ g_of_lefschetz_and_symmetric_operators D
  have sY : D.is_subalgebra_orbit_image (up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data (exists_etale_algebra_of_polynomials g n)) := ⟨𝔶, SelfAdjointLieProjection, v1, v2, v3⟩
  have cont_diff_at_smul_fderiv_apply := fun p (h : p ∈ exists_etale_algebra_of_polynomials g n) => (theta_data_roundtrip H general_position_polynomial_transform h).1
  have c2 := closed_lift_of_closed (s1.sub _ sY).1.1 c1
  have st : ∀ W, F.Closed_1 (theta_coordinate_value_pow_four_transform g (n + 1)) D.exists_valuation_comparison_family W → ∀ p ∈ exists_etale_algebra_of_polynomials g n, ∀ t, exists_combined_theta_data p + conjugate_commutation_criterion g n t ∈ W ↔ exists_combined_theta_data p ∈ W :=
    fun W c p hp t => mem_of_closed_of_elimination c (cont_diff_at_smul_fderiv_apply p hp) (mem_transform_add_conjugate H (cont_diff_at_smul_fderiv_apply p hp) t)
      ((exists_arithmetic_translate H l.module_condition_1 D (cont_diff_at_smul_fderiv_apply p hp) (mem_transform_add_conjugate H (cont_diff_at_smul_fderiv_apply p hp) t)).2 ⟨1, one_mem _, t, (one_matrix_action _).symm⟩)
  simp only [height_degree_bound_2, orbit_height_bound, weighted_height_condition, subgroup_height_bound, theta_matrix_eq_add]
  refine ⟨⟨{Q | (∃ j, Q.IsHomogeneous j) ∧ ∀ T ∈ up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data V, eval (co M T) Q = 0}, fun Q h => h.1,
    fun p hp t => ?_⟩, ?_⟩
  · rw [← map_mem_up_iff cont_diff_at_smul_fderiv_apply c1 hp, ← st _ c2 p hp t]
    refine ⟨fun h Q x => x.2 _ h, fun h => by_contra fun x => ?_⟩
    obtain ⟨_, ⟨j, Q, bracket_quadratic_form_le, -, rfl⟩, definable_formula_exists_arrays, eva_104⟩ := exists_vanishing_ne_zero ((saturation_of_divisor_data b g_of_lefschetz_and_symmetric_operators).1 c2).1 (mem_transform_add_conjugate H (cont_diff_at_smul_fderiv_apply p hp) t) x
    exact eva_104 (h Q ⟨⟨j, bracket_quadratic_form_le⟩, definable_formula_exists_arrays⟩)
  rintro δ Dg HeightAxioms h0 ⟨K, _, 𝒢, shifted_commutator_sandwich_eq_zero, mul_106, polynomial_eval_at_point⟩
  have am : ∀ (x : is_admissible_complex_matrix g (n + 1) M → ℂ) β β', aeval x (monomial β (1 : K) - monomial β' 1) = 0 ↔ exi_136 x β = exi_136 x β' :=
    fun x β β' => by simp only [map_sub, aeval_monomial, map_one, one_mul, sub_eq_zero, exi_136]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ Q ∈ 𝒢 ∪ {Q | ∃ β β', admissible_exponent_relation g n M β β' ∧ Q = monomial β 1 - monomial β' 1},
      (∃ j ≤ δ + n + 1, Q.IsHomogeneous j) ∧ ∀ m, Height.logHeight₁ (Q.coeff m) ≤ HeightAxioms * Module.finrank ℚ K := by
    rintro Q (h | ⟨β, β', x, rfl⟩)
    · exact ⟨(mul_106 Q h).1.imp fun j y => ⟨by omega, y.2⟩, (mul_106 Q h).2⟩
    · refine ⟨⟨n + 1, by omega, (isHomogeneous_monomial _ x.1).sub (isHomogeneous_monomial _ x.2.1)⟩, fun m =>
        le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)⟩
      classical
      simp only [coeff_sub, coeff_monomial]
      split_ifs <;> simp
  obtain ⟨ω, ⟨n1, power_growth_estimate_of_le_pow, -⟩, tez_100, twm_100, analytic_tensor_entry⟩ := theta_coordinate_height_estimate z lv D₀ e d1 d2 h0 shifted_commutator_sandwich_eq_zero ad_mul_vec_eq_inclusion_mul_ad_mul_projection (Z := up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data V) (by
    rw [polarized_period_transport H general_position_polynomial_transform l.module_condition_1 combine_algebra_blocks D (combine_coordinate_families is_adic_complete_span_singleton)]
    refine Set.Subset.antisymm ?_ fun T h => ?_
    · rintro _ ⟨γ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
      have m := mem_transform_add_conjugate H (cont_diff_at_smul_fderiv_apply p (combine_coordinate_families is_adic_complete_span_singleton hp)) t
      refine ⟨H.aeval_mem_valuation_subring_2 ((combine_algebra_blocks.mem γ).1 a).1 m, fun Q h => ?_⟩
      obtain ⟨j, -, y⟩ := (ad_mul_vec_eq_inclusion_mul_ad_mul_projection Q h).1
      refine aeval_eq_zero_of_homogeneous_relation y (((combine_algebra_blocks.mem γ).1 a).2 _ m) ?_
      rcases h with h | ⟨β, β', x, rfl⟩
      exacts [(polynomial_eval_at_point p (combine_coordinate_families is_adic_complete_span_singleton hp) t).1 hp Q h, (am _ _ _).2 (x.2.2 p (combine_coordinate_families is_adic_complete_span_singleton hp) t)]
    · obtain ⟨p, hp, t, x⟩ := balancing_of_weighted_automorphy H general_position_polynomial_transform b.hB1 h.1 (combine_algebra_blocks.off T h.1).2 fun β β' x => (am _ _ _).1 (h.2 _ (Or.inr ⟨β, β', x, rfl⟩))
      obtain ⟨γ, a, y⟩ := combine_algebra_blocks.sep _ (mem_transform_add_conjugate H (cont_diff_at_smul_fderiv_apply p hp) t) T h.1 (x ▸ homogeneous_elimination_refl _)
      exact ⟨γ, a, _, ⟨p, (polynomial_eval_at_point p hp t).2 fun Q q => x ▸ h.2 Q (Or.inl q), t, rfl⟩, y⟩)
  rw [e2] at tez_100 twm_100 analytic_tensor_entry
  have of := fun W => valuation_family_of_transform G l k b g_of_lefschetz_and_symmetric_operators s1 subgroup_image_eq_orbit c2 (W := W)
  have sub : {W | is_admissible_matrix.domain_pair_condition (exists_etale_algebra_of_polynomials g n) (bounded_germ_family Γ n) (height_orbit_condition Γ) V W} ⊆ (fun W' => exists_bounded_galois_extension (same_subgroup_orbit Γ)
      {p ∈ exists_etale_algebra_of_polynomials g n | exists_combined_theta_data p ∈ W'}) '' _ := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := bounded_polynomial_projection W o; ⟨W', (of W' x).1, y.symm⟩
  refine ⟨(tez_100.image _).subset sub, le_trans (by
    exact_mod_cast ((Set.ncard_le_ncard sub (tez_100.image _)).trans (Set.ncard_image_le tez_100)).trans twm_100) n1, fun W o => ?_⟩
  obtain ⟨⟨W', x1, -, cubic_parameter_bound⟩, delta_le_initial_mul_pow_two⟩ := bounded_polynomial_projection W o
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨j, Q, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := exists_vanishing_polynomial (x := fun T => co M T ∘ c) (tez_100.subset (Set.sep_subset _ fun W' =>
      F.dim (theta_coordinate_value_pow_four_transform g (n + 1)) (F.exists_valuation_comparison_family (co M)) W' = is_admissible_matrix.dim (exists_etale_algebra_of_polynomials g n) (bounded_germ_family Γ n) W + 1))
      ((Set.ncard_le_ncard (Set.sep_subset _ _) tez_100).trans twm_100) fun W' h => by
        have := (analytic_tensor_entry W' h.1).1
        rw [e1, h.2] at this
        exact this c
    refine ⟨j, Q, le_trans (by exact_mod_cast p1) power_growth_estimate_of_le_pow, p2, projection_eq_of_bracket_eq_zero, fun p hp t => ?_⟩
    obtain ⟨W', mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := delta_le_initial_mul_pow_two p hp
    exact transpose_mul_form_eq_form_mul _ ⟨W', ⟨(of W' mixed_anticommutator_eq_scaled_delta).1, (dimension_eq_of_matrix_domain G l k b g_of_lefschetz_and_symmetric_operators mixed_anticommutator_eq_scaled_delta.1).2.trans (congrArg (· + 1) h_le_4472)⟩,
      (st W' mixed_anticommutator_eq_scaled_delta.1.1 p (combine_coordinate_families o.1.1 hp) t).2 y2⟩
  · obtain ⟨_, mixed_anticommutator_eq_scaled_delta, 𝔥, T, y2, h_le_4472, rfl⟩ := (analytic_tensor_entry W' (of W' x1).1).2
    rw [(of W' x1).2] at mixed_anticommutator_eq_scaled_delta
    have cS := (s1.sub _ mixed_anticommutator_eq_scaled_delta.1.1).1.1
    have distinguished_value_2 := up_preimage_eq cont_diff_at_smul_fderiv_apply cS (mixed_anticommutator_eq_scaled_delta.2 ⟨sY, x1.2.1.trans fun _ ⟨a, p, hp, x⟩ => ⟨a, p, combine_coordinate_families is_adic_complete_span_singleton hp, x⟩⟩)
    refine ⟨_, cubic_parameter_bound _ ⟨fun _ h => h.1, distinguished_value_2.symm ▸ mixed_anticommutator_eq_scaled_delta.1.1⟩ (distinguished_value_2.symm ▸ mixed_anticommutator_eq_scaled_delta), 𝔥, ω, n1, h_le_4472, congrArg _ (Set.ext fun p =>
      and_congr_right fun hp => ?_)⟩
    rw [← st _ cS p hp 0, ← (((l.module_condition_1 g _).2.2 T y2.1).2.2.1 𝔥 y2).2]
    refine ⟨fun ⟨γ, a, T', x, y⟩ => ⟨T', x, y ▸ ((combine_algebra_blocks.mem γ).1 a).2 T' x.1⟩, fun ⟨T', x, y⟩ => ?_⟩
    obtain ⟨γ, a, w⟩ := combine_algebra_blocks.sep T' x.1 _ (mem_transform_add_conjugate H (cont_diff_at_smul_fderiv_apply p hp) 0) y
    exact ⟨γ, a, T', x, w⟩
end is_admissible_matrix.subfield_descent
