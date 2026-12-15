import P.ExistsUniformValuationBoundOfIsAlgebra_M88452
import P.ExistsBoundedIntegralRealization_M93557
import P.IsTranscendenceBasisSumElim_M36006
import P.StageBoundMono_M44305

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.integral_matrix_relation_1
open SiegelGeometry is_admissible_matrix.period_block_projection MvPolynomial differentiable_function_integral_estimate
open PolynomialMatrix_4 (E ThetaLevelHypotheses Le con_101 valuation_comparison_of_relations le_expansion CommonFormallyEtaleHypersurfaceChart)
open is_admissible_matrix.subfield_descent (combine_coordinate_families)
open SiegelGeometry.F (exists_valuation_comparison_family)
attribute [local irreducible] PolynomialMatrix_4.E PolynomialMethods.A
variable {P κ : Type} [Fintype κ] {j : ℕ} {Y V : Set P} {𝒯 : Finset (Finset κ)} {θ : P → κ → ℂ}

theorem theta_scalar_extension_estimate (G : is_admissible_matrix.ValuationGrowthHypotheses) (fx : ThetaLevelHypotheses) (g_of_lefschetz_and_symmetric_operators : polynomial_pair_relation) (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (local_congruence_of_intertwining : F.ProjectiveImageCriterion Y θ 𝒯) (hV : F.matrix_domain_condition Y (exists_valuation_comparison_family θ) V) {R v e w : ℕ}
    (ev : F.dim Y (exists_valuation_comparison_family θ) V = v) (hd : theta_family_bound θ v e V) (h_loc_15100 : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (hw : Fintype.card κ * (e + 1) ^ (v + 1) + j * v ≤ w)
    (c1 : w + 2 + j * Fintype.card κ ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R) (curve_point_vanishing_of_fiber_hypotheses : 1 + (v + 1) * e ≤ R) (integer_ring_criterion_of_saturation : 1 + j ≤ R)
    (cc : Fin (w + 2) → Fin j → κ) : ∃ H : MvPolynomial (Fin (w + 2)) ℤ, H ≠ 0 ∧ PolarizedPeriodData (E 2 R) H ∧ (∃ k, H.IsHomogeneous k) ∧
      ∀ p ∈ elimination_ideal j V, aeval (exists_uniform_valuation_bound_of_is_algebraic θ p ∘ cc) H = 0 := by
  subst ev
  obtain ⟨-, c₀, I, evr_100, blm_100⟩ := is_transcendence_basis_sum_elim G local_congruence_of_intertwining hV hd
  obtain ⟨h_arg_14064, exists_projective_image_data⟩ := exists_projective_image_witness local_congruence_of_intertwining j
  choose f f1 f2 map_ring_bifiltration_exp_mul_exp using blm_100
  choose y hy using f2
  have nd : ∀ c, ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (e + 1) ∧ (∃ T ∈ V, eval (θ T) Q ≠ 0) ∧ ∀ T, eval (θ T) Q ≠ 0 →
      θ T c₀ ≠ 0 ∧ f c (fun o => o.elim (y c none) fun l => F.exists_intermediate_field_with_indep_generators θ c₀ T (I l)) ≠ 0 := fun c => by
    have e1 : ∀ {σ : Type} (g : _ → σ), matrix_function_bound e fun x : σ → ℂ => f c fun o => o.elim (y c none) fun l => x (g l) := fun g => by
      obtain ⟨R, a, b⟩ := (f1 c).fg_adjoin_and_is_transcendence_basis (fun o => o.elim (.inl (y c none)) fun l => .inr (g l))
      exact ⟨R, a, fun x => (congrArg (f c) (funext fun o => by cases o <;> rfl)).trans (b x)⟩
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (e1 I).hom c₀
    obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := evr_100 _ _ (e1 id) ⟨fun l => y c (some l), fun z => hy c
      ((congrArg (f c) (funext fun o => by cases o <;> rfl)).trans z)⟩
    exact ⟨Q, bracket_quadratic_form_le, ⟨T, t1, fun z => matrix_submodule_bound_combined ((definable_formula_exists_arrays _).1 z t2)⟩, fun T z => Classical.not_imp.1 fun u => z ((definable_formula_exists_arrays _).2 u)⟩
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using nd
  obtain ⟨s, -, hs⟩ := exists_finite_period_cover (Fin (w + 2)) (E 2 R)
  obtain ⟨p, m, g⟩ := gen exists_projective_image_data fx (matrix_domain_pi local_congruence_of_intertwining fun _ => hV)
    (𝒮 := (Set.range fun x : Fin j × κ => Set.univ.pi fun l => {z ∈ Y | l = x.1 → eval (θ z) (Q x.2) = 0}) ∪
      (fun H => {p ∈ elimination_ideal j Y | True → eval (exists_uniform_valuation_bound_of_is_algebraic θ p) (rename cc (map (Int.castRingHom ℂ) H)) = 0}) ''
        {H | H ∈ s ∧ ∃ k, H.IsHomogeneous k})
    ((Set.countable_range _).union ((s.countable_toSet.mono fun _ a => a.1).image _)) (by
      rintro _ (⟨x, rfl⟩ | ⟨H, ⟨-, k, h⟩, rfl⟩)
      exacts [closed_product_of_closed local_congruence_of_intertwining fun l => analytic_coordinates_of_injective_deriv θ (bracket_quadratic_form_le _) _, analytic_coordinates_of_injective_deriv _ (h.map _).rename_isHomogeneous _])
  have measure_normalization_constant := fun i => combine_coordinate_families hV.1 (m i trivial)
  have nz : ∀ i c, eval (θ (p i)) (Q c) ≠ 0 := fun i c z =>
    let ⟨T, t1, t2⟩ := definable_formula_exists_arrays c
    t2 ((g _ (Or.inl ⟨(i, c), rfl⟩) (fun l _ => ⟨measure_normalization_constant l, fun u => u ▸ z⟩) (a := fun _ => T) (fun _ _ => t1) i trivial).2 rfl)
  have n0 := fun i => (eva_104 c₀ _ (nz i c₀)).1
  obtain ⟨H, h0, h1, h2, h3⟩ := exists_bounded_integral_realization g_of_lefschetz_and_symmetric_operators G.f.siegel_polynomial_condition_3 p1 h_loc_15100 f1 (fun c => y c none) I hw c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation (y := fun i => F.exists_intermediate_field_with_indep_generators θ c₀ (p i))
    (fun i c => ⟨map_ring_bifiltration_exp_mul_exp c _ (m i trivial) (n0 i), (eva_104 c _ (nz i c)).2⟩) cc (∏ i, θ (p i) c₀)
  have ev : ∀ q : Fin j → P, eval (exists_uniform_valuation_bound_of_is_algebraic θ q) (rename cc (map (Int.castRingHom ℂ) H)) = aeval (exists_uniform_valuation_bound_of_is_algebraic θ q ∘ cc) H := fun q =>
    (eval_rename _ _ _).trans (valuation_sum_monomials_le_one _ _)
  refine ⟨H, h0, h1, h2, fun q hq => (ev q).symm.trans ((g _ (Or.inr ⟨H, ⟨hs H h1, h2⟩, rfl⟩)
    ⟨fun i _ => measure_normalization_constant i, fun _ => (ev p).trans ((congrArg (aeval · H) (funext fun l => ?_)).trans h3)⟩ hq).2 trivial)⟩
  change ∏ i, θ (p i) (cc l i) = (∏ i, θ (p i) c₀) * ∏ i, θ (p i) (cc l i) / θ (p i) c₀
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (n0 i)).symm

theorem exists_quartic_duplication_matrix (fx : ThetaLevelHypotheses) (local_congruence_of_intertwining : F.ProjectiveImageCriterion Y θ 𝒯) {is_subalgebra_orbit_image period_function_space_2 : Set P → Prop} (s1 : F.zilber_pink_height_bound_2 Y (exists_valuation_comparison_family θ) is_subalgebra_orbit_image) (s2 : F.zilber_pink_height_bound_2 Y (exists_valuation_comparison_family θ) period_function_space_2)
    {s μ ω ω' : ℕ} {h_arg_2979 h_exists_141} (h : TupleClosureAxioms Y θ is_subalgebra_orbit_image period_function_space_2 j s h_arg_2979 h_exists_141) (hV : F.matrix_domain_condition Y (exists_valuation_comparison_family θ) V) {Z : Set (Fin j → P)}
    (hj : μ + s < j) (gradient_eq_fderiv_sum : ArithmeticAlgebra.coordinate_lift_condition (elimination_ideal j Y) (exists_uniform_valuation_bound_of_is_algebraic θ) h_arg_2979 ω Z) (l : ω ≤ ω') (c0 : Fintype.card (Fin j → κ) + 2 ≤ ω') (h_loc_20766 : elimination_ideal j V ⊆ Z)
    (hermitian_coordinate_derivation : ∀ W ⊆ Z, F.matrix_domain_condition (elimination_ideal j Y) (exists_valuation_comparison_family (exists_uniform_valuation_bound_of_is_algebraic θ)) W → F.dim (elimination_ideal j Y) (exists_valuation_comparison_family (exists_uniform_valuation_bound_of_is_algebraic θ)) W ≤ μ + j * F.dim Y (exists_valuation_comparison_family θ) V) :
    ∃ Q : MvPolynomial κ ℂ, (∃ k ≤ ω * ω' ^ differentiable_function_integral_estimate.A.transfer_of_algebraic_independent_images (Fintype.card (Fin j → κ)), Q.IsHomogeneous k) ∧ (∃ p ∈ V, eval (θ p) Q ≠ 0) ∧
      ∀ W, F.matrix_domain_condition Y (exists_valuation_comparison_family θ) W → W ⊆ V → F.local_derivation_defect Y (exists_valuation_comparison_family θ) is_subalgebra_orbit_image W < F.local_derivation_defect Y (exists_valuation_comparison_family θ) is_subalgebra_orbit_image V → ∀ p ∈ W, eval (θ p) Q = 0 := by
  classical
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := gradient_eq_fderiv_sum
  obtain ⟨h_arg_14064, exists_projective_image_data⟩ := exists_projective_image_witness local_congruence_of_intertwining j
  have no := (fx.siegel_finiteness _ _ _ _ _ exists_projective_image_data).1
  have exi_136 := (fx.symplectic_shift _ _ _ (fx.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).1).2.2.2.1
  have mn' := (fx.symplectic_shift _ _ _ no).2.2.2.1
  have adjoin_image_eq_top_of_base_change : ∀ W, F.matrix_domain_condition (elimination_ideal j Y) (exists_valuation_comparison_family (exists_uniform_valuation_bound_of_is_algebraic θ)) W → ∃ p ∈ W, h_arg_2979 (h_exists_141 p) ∧ W ⊆ h_exists_141 p := fun W u =>
    let ⟨p, a, b⟩ := gen exists_projective_image_data fx u h.lie_102.1 fun S m => (h.sub S m).1
    have c := (h.lie_102.2 p (combine_coordinate_families u.1 a)).1
    ⟨p, a, c.1, b _ c.1 c.2⟩
  obtain ⟨U, hU⟩ := s2.2 V hV
  obtain ⟨T, hT⟩ := s1.2 U (s2.1 U hU.1.1)
  have coordinate_condition_comp := matrix_domain_pi (j := j) local_congruence_of_intertwining fun _ => hV
  obtain ⟨p₀, g1, -, g2⟩ := adjoin_image_eq_top_of_base_change _ coordinate_condition_comp
  have lo := h.low V U p₀ hV hU (fun i => g1 i trivial) g2
  have ex : ∀ W ∈ def_101.toFinset.filter fun W => p₀ ∉ W, ∃ (Q : MvPolynomial (Fin j → κ) ℂ) (k : ℕ), k ≤ ω' ^ differentiable_function_integral_estimate.A.transfer_of_algebraic_independent_images (Fintype.card (Fin j → κ)) ∧
      Q.IsHomogeneous k ∧ eval (exists_uniform_valuation_bound_of_is_algebraic θ p₀) Q ≠ 0 ∧ ∀ q ∈ W, eval (exists_uniform_valuation_bound_of_is_algebraic θ q) Q = 0 := fun W m => by
    obtain ⟨m1, dot_product_singleton_words⟩ := Finset.mem_filter.1 m
    have ad_cube_apply_eq_ad_apply := def_101.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := differentiable_function_integral_estimate.A.global_bound_of_projective_image fx exists_projective_image_data ad_cube_apply_eq_ad_apply.1 c0 (differentiable_function_integral_estimate.A.theta_family_bound.mono (matrix_criterion_of_valuation_reduction W ad_cube_apply_eq_ad_apply) l)
    by_contra hc
    exact dot_product_singleton_words (c2.superset ⟨combine_coordinate_families coordinate_condition_comp.1 g1, fun Q hQ => by_contra fun z => let ⟨⟨k, a, b⟩, _⟩ := c1 Q hQ
      hc ⟨Q, k, a, b, z, fun T hT => (c2.subset hT).2 Q hQ⟩⟩)
  choose! Θ k shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq using ex
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := lift_vanishing_reduction (IsHomogeneous.prod _ Θ k mul_106) g1 (by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
    (S := {y | ∃ W, (F.matrix_domain_condition Y (exists_valuation_comparison_family θ) W ∧ W ⊆ V ∧ F.local_derivation_defect Y (exists_valuation_comparison_family θ) is_subalgebra_orbit_image W < F.local_derivation_defect Y (exists_valuation_comparison_family θ) is_subalgebra_orbit_image V) ∧ y ∈ W})
    (fun _ ⟨_, a, b⟩ => a.2.1 b) fun τ hτ => by
    choose W hW hτ using fun i => hτ i trivial
    have ad_mul_vec_decomposition := matrix_domain_pi local_congruence_of_intertwining fun i => (hW i).1
    obtain ⟨p, h1, h2, h3⟩ := adjoin_image_eq_top_of_base_change _ ad_mul_vec_decomposition
    obtain ⟨W', twm_100, tez_100, analytic_tensor_entry⟩ := exists_orbit_with_local_defect fx.symplectic_shift no h_arg_2979 ad_mul_vec_decomposition ((Set.pi_mono fun i _ => (hW i).2.1).trans h_loc_20766)
    have mem_sup_multiples_iff : W' ∈ def_101.toFinset.filter fun W => p₀ ∉ W := Finset.mem_filter.2 ⟨def_101.mem_toFinset.2 tez_100, fun m => by
      choose S hS using fun i => s1.2 _ (hW i).1
      have bounded_evaluation_span := hU.1.2.trans hT.1.2
      obtain ⟨p', r1, r2⟩ := h.up U S p hU.1.1 (fun i => ⟨(hS i).1.1, hU.1.2 ((hW i).2.1 (h1 i trivial)), (hS i).1.2 (h1 i trivial)⟩)
        T hT fun i => (hS i).2 ⟨hT.1.1, (hW i).2.1.trans bounded_evaluation_span⟩
      have add_le_mul_add_div := (h.lie_102.2 p' fun i _ => (r1 i).1).1
      have e1 := mn' _ _ ((h.lie_102.2 p (combine_coordinate_families ad_mul_vec_decomposition.1 h1)).2 ⟨add_le_mul_add_div.1, projective_equivalence_preserves_membership (h.sub _ add_le_mul_add_div.1).1 (combine_coordinate_families ad_mul_vec_decomposition.1 h1) add_le_mul_add_div.2 fun i => (r1 i).2⟩)
      have e2 : ∑ i, ((F.dim Y (exists_valuation_comparison_family θ) (S i) : ℤ) + F.dim Y (exists_valuation_comparison_family θ) U - F.dim Y (exists_valuation_comparison_family θ) T) ≤
          ∑ i, ((F.dim Y (exists_valuation_comparison_family θ) (W i) : ℤ) + (F.dim Y (exists_valuation_comparison_family θ) U - F.dim Y (exists_valuation_comparison_family θ) V - 1)) := Finset.sum_le_sum fun i _ => by
        obtain ⟨S', a, b, c⟩ := (derivation_defect_eq_dim_sub (Y := Y) (𝓕 := exists_valuation_comparison_family θ) (hS i).1.1 (hS i).1.2).2
        have := exi_136 _ _ ((hS i).2 ⟨a, b⟩)
        have := (derivation_defect_eq_dim_sub (Y := Y) (𝓕 := exists_valuation_comparison_family θ) hT.1.1 bounded_evaluation_span).1
        have := (hW i).2.2
        omega
      rw [Finset.sum_add_distrib (f := fun i => (F.dim Y (exists_valuation_comparison_family θ) (W i) : ℤ)), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Nat.cast_sum, mul_sub, mul_sub, mul_one, ← Nat.cast_mul, ← Nat.cast_mul] at e2
      have spe_100 := product_dimension_lower_bound local_congruence_of_intertwining fx _ W (fun i => (hW i).1) le_rfl
      have finite_prime_condition_of_max_valuation_diff := (derivation_defect_eq_dim_sub (Y := elimination_ideal j Y) (𝓕 := exists_valuation_comparison_family (exists_uniform_valuation_bound_of_is_algebraic θ)) h2 h3).1
      obtain ⟨q, -, a, b⟩ := adjoin_image_eq_top_of_base_change _ tez_100.1
      obtain ⟨S', a', b', integral_polynomial_hypothesis_of_aux_conditions⟩ := (derivation_defect_eq_dim_sub (Y := elimination_ideal j Y) (𝓕 := exists_valuation_comparison_family (exists_uniform_valuation_bound_of_is_algebraic θ)) a b).2
      have eval_zero_combination_eq_sq := lo.trans (mn' _ _ ((h.lie_102.2 p₀ (combine_coordinate_families coordinate_condition_comp.1 g1)).2 ⟨a', b' m⟩))
      have h_loc_14860 := hermitian_coordinate_derivation W' tez_100.2.1 tez_100.1
      have differential_control_of_integrality := (Nat.cast_le.2 e1).trans (r2.trans (add_le_add le_rfl e2))
      omega⟩
    rw [map_prod]
    exact Finset.prod_eq_zero mem_sup_multiples_iff (scaled_product_le_scaled_sq W' mem_sup_multiples_iff _ (twm_100 fun i _ => hτ i))
  refine ⟨Q, ⟨_, (Finset.sum_le_card_nsmul _ _ _ shifted_commutator_sandwich_eq_zero).trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)), bracket_quadratic_form_le⟩, definable_formula_exists_arrays,
    fun W a b c y m => eva_104 y ⟨W, ⟨a, b, c⟩, m⟩⟩
  rwa [Set.ncard_eq_toFinset_card _ def_101] at ist_100

theorem special_linear_degree_bound {k R : ℕ} (b : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (l : k ≤ 999 := by norm_num) : E k R ≤ PolynomialMethods.A 3 R :=
  have : 65536 ≤ R := b
  (exponential_bound_le_ackermann (by omega) (by omega)).trans ((show ack 6 R = PolynomialMethods.A 1 R by unfold PolynomialMethods.A; rfl).le.trans (stage_bound_mono_1 (by norm_num) R))

theorem theta_level_polynomial_estimate (G : is_admissible_matrix.ValuationGrowthHypotheses) (fx : ThetaLevelHypotheses) (g_of_lefschetz_and_symmetric_operators : polynomial_pair_relation) (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (p2 : scalar_extension_condition_1.BinaryPolynomial_1) : arithmetic_family_specialization_condition := by
  intro P κ _ Y θ 𝒯 is_subalgebra_orbit_image period_function_space_2 b c local_congruence_of_intertwining s1 s2 _ hb hn _ H d V hV hd
  have B : PolynomialMatrix_4.ContainsSpecialLinear_1 (d + b) := le_trans hb le_add_self
  have a1 : ∀ {k}, Le k (d + b) (Fintype.card κ) := Le.measure_singleton_eq_zero (hn.trans le_add_self)
  have a2 : ∀ {k}, Le k (d + b) (F.dim Y (exists_valuation_comparison_family θ) V) := Le.measure_singleton_eq_zero (((is_transcendence_basis_sum_elim G local_congruence_of_intertwining hV hd).1.trans hn).trans le_add_self)
  have a3 : ∀ {k}, Le k (d + b) d := Le.measure_singleton_eq_zero le_self_add
  generalize ev : F.dim Y (exists_valuation_comparison_family θ) V = v at hd a2
  have le_one_sub_inv_mul : Le 3 (d + b) ((d + 1) ^ (v + 1)) := (a3.add Le.exists_exponential_counting_parameters).pow (a2.add Le.exists_exponential_counting_parameters)
  obtain ⟨μ, hμ⟩ : ∃ μ, Fintype.card κ * (d + 1) ^ (v + 1) = μ := ⟨_, rfl⟩
  have iterate_two_pow_le_ack : Le 4 (d + b) μ := hμ ▸ a1.mul le_one_sub_inv_mul
  obtain ⟨j, hj⟩ : ∃ j, μ + b + 1 = j := ⟨_, rfl⟩
  have iterate_ack_le_higher_ack : Le 6 (d + b) j := hj ▸ (iterate_two_pow_le_ack.add (Le.measure_singleton_eq_zero le_add_self)).add Le.exists_exponential_counting_parameters
  have a7 : Le 9 (d + b) (μ + j * v + 2) := Le.add (Le.add iterate_two_pow_le_ack.mono (iterate_ack_le_higher_ack.mul a2)) Le.exists_exponential_counting_parameters
  have iterate_ack_six_le_ack_eight : Fintype.card (Fin j → κ) ≤ E 1 (d + b) := valuation_comparison_of_relations B (by simpa using (a1.pow iterate_ack_le_higher_ack).mono (k := 99))
  choose Φ pair_eq_code_of_equality f1 f2 map_ring_bifiltration_exp_mul_exp using theta_scalar_extension_estimate (j := j) (w := μ + j * v) G fx g_of_lefschetz_and_symmetric_operators p1 local_congruence_of_intertwining hV ev hd (B.E 1) (hμ ▸ le_rfl)
    (valuation_comparison_of_relations B (Le.add a7.mono (Le.mul iterate_ack_le_higher_ack.mono a1))) (valuation_comparison_of_relations B le_one_sub_inv_mul.mono) (valuation_comparison_of_relations B (Le.add Le.exists_exponential_counting_parameters (Le.mul (Le.add a2 Le.exists_exponential_counting_parameters) a3)))
    (valuation_comparison_of_relations B (Le.add Le.exists_exponential_counting_parameters iterate_ack_le_higher_ack.mono))
  rw [show E 2 (E 1 (d + b)) = E 3 (d + b) from PolynomialMatrix_4.exp_iterate_add 2 1 _] at f1
  obtain ⟨h_arg_2979, h_exists_141, h, gradient_eq_fderiv_sum⟩ := H (PolynomialMethods.A 3 (d + b)) j ((valuation_comparison_of_relations B iterate_ack_le_higher_ack.mono).trans (special_linear_degree_bound B))
  obtain ⟨h_arg_14064, exists_projective_image_data⟩ := exists_projective_image_witness local_congruence_of_intertwining j
  replace gradient_eq_fderiv_sum := gradient_eq_fderiv_sum (Set.range fun cc => rename (Sum.inr ∘ cc) (Φ cc)) (by
    rintro _ ⟨cc, rfl⟩
    refine ⟨fun t ρ r1 r2 => ?_, (f2 cc).imp fun k u => ?_⟩
    · rw [aeval_rename]
      refine (p2 _ _ _ (2 ^ E 3 (d + b)) (f1 cc).1 (fun m => by exact_mod_cast (f1 cc).2 m) _ ρ r1 fun i => r2 _).trans
        (mul_le_mul ?_ (pow_le_pow_right₀ r1 (special_linear_degree_bound B)) (by positivity) (by positivity))
      have : (E 3 (d + b) + 1) ^ (μ + j * v + 2) * 2 ^ E 3 (d + b) ≤ 2 ^ PolynomialMethods.A 3 (d + b) := ((con_101 (k := 3) B (Le.mul (Le.pow
        (Le.add (Le.measure_singleton_eq_zero le_rfl) Le.exists_exponential_counting_parameters) (Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (valuation_comparison_of_relations B a7.mono)))) (Le.pow Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero le_rfl)))).trans
        (special_linear_degree_bound B)).trans Nat.lt_two_pow_self.le
      rw [Fintype.card_fin]
      exact_mod_cast this
    · rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ (Fin j → κ) → ℕ) = 1 from funext (by rintro (i | i); exacts [i.elim0, rfl])]
      exact u.rename_isHomogeneous)
  beta_reduce
  generalize c (PolynomialMethods.A 3 (d + b)) = ω at gradient_eq_fderiv_sum ⊢
  have l : d + b ≤ ω + d + b := by omega
  have B' := B.mono l
  have hierarchy_le_of_domain_vector := iterate_ack_six_le_ack_eight.trans (PolynomialMatrix_4.bound_mono_right 1 l)
  have a0 : ω ≤ E 1 (ω + d + b) := PolynomialMatrix_4.exists_alg_hom_of_relations 1 (by omega)
  have key := exists_quartic_duplication_matrix (μ := μ) fx local_congruence_of_intertwining s1 s2 h hV (by omega) gradient_eq_fderiv_sum (a0.trans le_self_add) (Nat.add_le_add_right hierarchy_le_of_domain_vector 2)
  rw [ev] at key
  obtain ⟨Q, ⟨k, q0, bracket_quadratic_form_le⟩, definable_formula_exists_arrays⟩ := key (fun p m => ⟨combine_coordinate_families (matrix_domain_pi local_congruence_of_intertwining fun _ => hV).1 m, by
      rintro _ ⟨cc, rfl⟩
      rw [aeval_rename]
      exact map_ring_bifiltration_exp_mul_exp cc p m⟩) fun W u w => independent_germ_family_bound exists_projective_image_data fx w fun cc =>
    ⟨map (Int.castRingHom ℂ) (Φ cc), fun z => pair_eq_code_of_equality cc (map_injective _ Int.cast_injective (z.trans (map_zero _).symm)),
      (f2 cc).imp fun _ a => a.map _, fun p m => (valuation_sum_monomials_le_one _ _).trans (by
        have := (u m).2 _ ⟨cc, rfl⟩
        rw [aeval_rename] at this
        exact this)⟩
  exact ⟨Q, ⟨⟨k, q0.trans ((con_101 (k := 1) B' (Le.mul (Le.measure_singleton_eq_zero a0) (Le.pow (Le.add (Le.measure_singleton_eq_zero le_rfl) Le.exists_exponential_counting_parameters) (Le.mul (Le.pow Le.exists_exponential_counting_parameters
    (Le.mul (Le.add (Le.measure_singleton_eq_zero hierarchy_le_of_domain_vector) Le.exists_exponential_counting_parameters) (Le.add (Le.measure_singleton_eq_zero hierarchy_le_of_domain_vector) Le.exists_exponential_counting_parameters))) (Le.pow (Le.add (Le.measure_singleton_eq_zero hierarchy_le_of_domain_vector) Le.exists_exponential_counting_parameters) Le.exists_exponential_counting_parameters))))).trans
    (special_linear_degree_bound (k := 1 + 1) B' (by norm_num))), bracket_quadratic_form_le⟩, fun _ => trivial⟩, definable_formula_exists_arrays⟩
end ArithmeticAlgebra.integral_matrix_relation_1
