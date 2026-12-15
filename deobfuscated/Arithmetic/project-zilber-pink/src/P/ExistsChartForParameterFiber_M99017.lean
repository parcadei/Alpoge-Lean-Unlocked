import P.FieldTowerPolynomialCriterion_M33077
import P.PolynomialGrowthAndLocalExtension_M93189
import P.ExistsBoundedMetricExtension_M93955
import P.MatrixActionComp_M70550

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix Complex
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples toR PlaceSpecialization coefficient_norm_estimate nondegenerate_matrix_conditions_hold finite_type_of_open_fiber_point number_field_evaluation_estimate)
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation ThetaLevelHypotheses isi_100 valuative_differential_condition)
open analytic_on_complex_ball (sum_100 local_parameter)
open analytic_on_complex_ball.Y (grw transform_compact_domain symplectic_transform_formula action_iff_mul_action recursive_weight_bound)
open analytic_on_complex_ball.P (local_parameter_action_1)
open R (real_linear_combination coordinate_map_eq_sum)
open H (weighted_projectors_mul_inverse upper_half_plane_quadruple G complex_line_coefficient coordinate_matrix_linear_map_2 inner_product_bound_pos_2 inner_product_bound_le_one)
open N (real_pair_transform_condition)
open is_adjoint_weight_basis.PolynomialRelations_8 (filtered_section_one_iff algebraic_adjoin_of_dimension_gap)
open scoped N.monodromy_comparison_condition
variable {D : IsHypersurfacePresentation} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x y : complex_coordinate_condition D.n ℝ} {𝒥 f : complex_coordinate_condition D.n ℝ → ℂ}
  {Γ : Subgroup (matrix_transformation_group D.n)} {S : Matrix (power_series_order_ideal g) (Fin g) ℝ}

abbrev hypersurface_data (D : IsHypersurfacePresentation) := grw (fun y : D.X => 1 + ‖y.1‖) fun y => analytic_on_complex_ball.P.one_le_log_norm_discr_sum y.1
theorem differentiable_germ_and_valuation : f ∈ D.affine_pullback_mem ↔ D.DifferentiablePointGerm f ∧ (fun y : D.X => f y) ∈ hypersurface_data D := and_congr_right' ⟨fun ⟨C, e, h⟩ => ⟨|C|, e, abs_nonneg C,
  fun y => (h y y.2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩, fun ⟨C, e, _, h⟩ => ⟨C, e, fun y m => h ⟨y, m⟩⟩⟩
theorem mem_of_norm_sq_le {φ : D.X → ℂ} {ψ : D.X → ℝ} (a : (fun y => (ψ y : ℂ)) ∈ hypersurface_data D) (h : ∀ y, ‖φ y‖ ^ 2 ≤ ψ y) : φ ∈ hypersurface_data D :=
  let ⟨C, e, c, k⟩ := add_mem (one_mem (hypersurface_data D)) a
  ⟨C, e, c, fun y => le_trans (by
    refine le_trans ?_ (re_le_norm _)
    simp only [Pi.add_apply, Pi.one_apply, add_re, one_re, ofReal_re]
    nlinarith [h y]) (k y)⟩
theorem affine_entry_abs_le_linear_growth {ι κ : Type} [Fintype ι] [Fintype κ] (F : complex_coordinate_condition D.n ℝ →ₗ[ℝ] ι → κ → ℝ) (c : ι → κ → ℝ) :
    ∃ C > 0, ∀ y i j, |(F y + c) i j| ≤ C * (1 + ‖y‖) := ⟨‖LinearMap.toContinuousLinearMap F‖ + ‖c‖ + 1, by positivity, fun y i j =>
  ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (norm_add_le_of_le ((LinearMap.toContinuousLinearMap F).le_opNorm y) le_rfl))).trans
    (by nlinarith [norm_nonneg (LinearMap.toContinuousLinearMap F), norm_nonneg y, mul_nonneg (norm_nonneg c) (norm_nonneg y)])⟩
theorem norm_eval_homogeneous_le {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) : ∃ C, ∀ v, ‖MvPolynomial.eval v P‖ ≤ C * ‖v‖ ^ k :=
  ⟨∑ μ ∈ P.support, ‖P.coeff μ‖, fun v => by
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine norm_sum_le_of_le _ fun μ m => ?_
    rw [norm_mul, norm_prod, ← h (MvPolynomial.mem_support_iff.1 m), Finsupp.weight_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [norm_pow, Pi.one_apply, smul_eq_mul, mul_one]
    gcongr
    exact norm_le_pi_norm v _⟩

theorem exists_uniform_action_norm_bound (a : D.CompactDomainData) (R : Finset (matrix_transformation_group D.n)) : ∃ ρ, ∀ δ ∈ R, ∀ c, ‖c‖ ≤ 6 → ∀ x ∈ a.K, ‖arithmeticAction_1 δ (coordinate_matrix_linear_map_2 ((1 : ℝ) • upper_half_plane_quadruple a c) *ᵥ x)‖ ≤ ρ := by
  have weierstrass_coordinate_data : Continuous (upper_half_plane_quadruple a) := continuous_finset_sum _ fun j _ => (continuous_apply j).smul continuous_const
  have isa_101 : Continuous (ad D.L ℝ) := (finite_scale_index.L.matrix_to_derivation_polynomial D.L ℝ).continuous_of_finiteDimensional
  have block_matrix_complexity_bound : Continuous (coordinate_matrix_linear_map_2 (D := D)) := (continuous_const.add isa_101).add ((isa_101.pow 2).const_smul (2⁻¹ : ℝ))
  obtain ⟨ρ, h⟩ := ((isCompact_closedBall (0 : complex_coordinate_condition a.m ℝ) 6).prod a.exists_finite_valuation_cover_2.1).exists_bound_of_continuousOn
    (f := fun u (δ : R) => arithmeticAction_1 δ.1 (coordinate_matrix_linear_map_2 ((1 : ℝ) • upper_half_plane_quadruple a u.1) *ᵥ u.2)) (continuous_pi fun δ => continuous_const.matrix_mulVec
      ((block_matrix_complexity_bound.comp ((weierstrass_coordinate_data.comp continuous_fst).const_smul (1 : ℝ))).matrix_mulVec continuous_snd)).continuousOn
  exact ⟨ρ, fun δ d c l x m => (norm_le_pi_norm (fun δ : R => arithmeticAction_1 δ.1 (coordinate_matrix_linear_map_2 ((1 : ℝ) • upper_half_plane_quadruple a c) *ᵥ x)) ⟨δ, d⟩).trans
    (h (c, x) ⟨mem_closedBall_zero_iff.2 l, m⟩)⟩
theorem integral_test_bound_of_pair_transform (L : Sig_100 D Γ Y) (hf : FilteredRationalSection D Γ 1 k f) (a : D.CompactDomainData) : ∃ C, ∀ x ∈ a.K, ∀ c (s : ℝ) y, real_pair_transform_condition D (G a c s) x y → isi_100 D k f y ≤ C := by
  obtain ⟨R, -, hR⟩ := factorial_cardinality_bound L
  obtain ⟨ρ, hρ⟩ := exists_uniform_action_norm_bound a R
  obtain ⟨A, e, a0, hA⟩ := (differentiable_germ_and_valuation.1 (filtered_section_one_iff.1 hf).1).2
  refine ⟨A * (1 + ρ) ^ e, fun x m c s y t₀ => ?_⟩
  have hx := a.exists_finite_valuation_cover_2.2 m
  obtain ⟨γ, g1, g2, lift_compatibility_of_intertwining⟩ := recursive_weight_bound weighted_projectors_mul_inverse a 3 fun j => ⌊s * c j / 6⌋
  have t := H.trace_eq_sum_real_embeddings a (fun j => s * c j - ⌊s * c j / 6⌋ * 6) hx 1
  have t' := (action_iff_mul_action weighted_projectors_mul_inverse hx (H.product_automorphism_of_fixed_vectors _ _ _) t (local_parameter_action_1 g2).1).1 ((local_parameter_action_1 g2).2.2 _ t.1)
  rw [show local_parameter D γ * G a _ _ = G a c s by
    rw [lift_compatibility_of_intertwining, G, G, ← (weighted_projectors_mul_inverse D).2.1]
    exact congrArg (fun z => D.e2 (a.complex_linear_combination_1 z)) (funext fun j => by
      simp only [block_mem_lie_algebra_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)] at t'
  obtain ⟨δ, d1, d2, d3⟩ := hR _ (inv_mem g1)
  have m' := analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap d2) t.1
  rw [← is_adjoint_weight_basis.PolynomialRelations_8.weighted_value_action_invariant H.common_zero_iff_of_span_eq (L.1 d3) t₀.1 ((filtered_section_one_iff.1 hf).2 _ d3 _ t₀.1), ← symplectic_transform_formula weighted_projectors_mul_inverse hx (H.product_automorphism_of_fixed_vectors _ _ _) t₀,
    symplectic_transform_formula weighted_projectors_mul_inverse hx (H.product_automorphism_of_fixed_vectors _ _ _) t', ← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right]
  refine (H.exists_uniform_weight_power_bound m').trans ((hA ⟨_, m'⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
    (hρ δ d1 _ ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_) x m)) e) a0))
  exact (abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ (by norm_num))).trans_le (Int.sub_floor_div_mul_lt _ (by norm_num)).le

variable (h : IterateGrowthBounds D 1 r τ B q)
include h
theorem commutator_eq_image_bracket (u v : complex_coordinate_condition D.n ℝ) : PlaceSpecialization (real_linear_combination r u) ∧ real_linear_combination r u * real_linear_combination r v - real_linear_combination r v * real_linear_combination r u = real_linear_combination r ⁅u, v⁆ := h.lie u v (rho_single u) (rho_single v)
theorem exists_linear_matrix_bound {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι (power_series_order_ideal g) ℝ) (E : Matrix (power_series_order_ideal g) κ ℝ) :
    ∃ C > 0, ∀ y ∈ D.X, ∀ i j, |(A * complex_of_rooted_direction_system (τ y) * E) i j| ≤ C * (1 + ‖y‖) := by
  obtain ⟨ζ, -, -, -, e⟩ := h.exists_common_valuation_denominator
  refine (affine_entry_abs_le_linear_growth ⟨⟨fun y => A * (2 : ℝ) • real_linear_combination r y * E, fun u v => by rw [map_add, smul_add, Matrix.mul_add, Matrix.add_mul]; rfl⟩,
    fun c u => show A * (2 : ℝ) • real_linear_combination r (c • u) * E = c • (A * (2 : ℝ) • real_linear_combination r u * E) by
      rw [map_smul, smul_comm, Matrix.mul_smul, Matrix.smul_mul]⟩ (A * ζ * E)).imp fun C => And.imp_right fun k y m i j => ?_
  rw [(e y (eventual_integrality_after_extension m)).2, Matrix.mul_add, Matrix.add_mul]
  exact k y i j
theorem permutation_order_mem_growth_class (S : Matrix (power_series_order_ideal g) (Fin g) ℝ) : (fun y : D.X => (configuration_permutation_subgroup (τ y) S : ℂ)) ∈ hypersurface_data D := by
  obtain ⟨C, c0, k⟩ := exists_linear_matrix_bound h (-(Sᵀ * J (Fin g) ℝ)) S
  refine ⟨g.factorial * C ^ g, g, by positivity, fun y => ?_⟩
  have := det_le (abv := AbsoluteValue.abs) (k y y.2)
  rwa [Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc, Matrix.neg_mul, Matrix.mul_assoc Sᵀ, ← Matrix.mul_neg, AbsoluteValue.abs_apply,
    ← Real.norm_eq_abs, ← norm_real] at this

theorem linear_combination_mul_eq_zero (a : D.CompactDomainData) (m : x ∈ a.K) (i j : Fin a.m) : real_linear_combination r (projective_line_zero_count (a.N i)) * real_linear_combination r (projective_line_zero_count (a.N j)) = 0 := by
  obtain ⟨ζ, -, -, -, e⟩ := h.exists_common_valuation_denominator
  obtain ⟨R, hR⟩ := a.norm_sq_mul_pow_le_sum_of_squares
  have k : ∀ c : complex_coordinate_condition a.m ℝ, (∀ j, 0 ≤ c j) → real_linear_combination r (upper_half_plane_quadruple a c) * real_linear_combination r (upper_half_plane_quadruple a c) = 0 := fun c c0 => Matrix.ext fun u v => by
    have matrix_reduction_of_auxiliary_bounds := (real_linear_combination r).continuous_of_finiteDimensional
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : complex_coordinate_condition D.n ℝ) R).exists_bound_of_continuousOn (f := fun w =>
      ((((2 : ℝ) • real_linear_combination r w + ζ) * real_linear_combination r (upper_half_plane_quadruple a c) + real_linear_combination r (upper_half_plane_quadruple a c) * ((2 : ℝ) • real_linear_combination r w + ζ)) u v,
        (((2 : ℝ) • real_linear_combination r w + ζ) * ((2 : ℝ) • real_linear_combination r w + ζ) + 1) u v)) (Continuous.continuousOn (by fun_prop))
    by_contra z
    have z0 := abs_pos.2 z
    obtain ⟨t, t1, t2⟩ : ∃ t : ℝ, 1 ≤ t ∧ 2 * |C| < t * |(real_linear_combination r (upper_half_plane_quadruple a c) * real_linear_combination r (upper_half_plane_quadruple a c)) u v| :=
      ⟨2 * |C| / _ + 1, le_add_of_nonneg_left (by positivity), by rw [add_mul, div_mul_cancel₀ _ z0.ne']; linarith⟩
    have p : ∀ j, 0 ≤ t * c j := fun j => mul_nonneg (by linarith) (c0 j)
    obtain ⟨y, hy⟩ := a.pos (fun j => I * (t * c j : ℝ)) (fun j => by simpa using p j) x (a.exists_finite_valuation_cover_2.2 m)
    have shifted_commutator_sandwich_eq_zero := norm_prod_le_iff.1 ((hC _ (mem_closedBall_zero_iff.2 (hR _ p x m y hy))).trans (le_abs_self C))
    have mul_106 := ((coefficient_norm_estimate g).1 _ (rat_cast_single_one h hy.1)).1
    rw [show (∑ j, (t * c j / 2) • fun i => (a.N j i : ℝ)) = (t / 2) • upper_half_plane_quadruple a c by
      simp only [upper_half_plane_quadruple, Finset.smul_sum, smul_smul, H.graph_coordinates_eq_rational_trace, div_mul_eq_mul_div], show (2 : ℝ) • real_linear_combination r (y + (t / 2) • upper_half_plane_quadruple a c) + ζ =
        complex_of_rooted_direction_system (τ y) + t • real_linear_combination r (upper_half_plane_quadruple a c) by rw [(e y (eventual_integrality_after_extension hy.1)).2, map_add, map_smul, coordinate_map_eq_sum]; module] at shifted_commutator_sandwich_eq_zero
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_106, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_le] at shifted_commutator_sandwich_eq_zero
    rcases abs_cases ((real_linear_combination r (upper_half_plane_quadruple a c) * real_linear_combination r (upper_half_plane_quadruple a c)) u v) with ⟨w, -⟩ | ⟨w, -⟩ <;> rw [w] at t2 <;>
      nlinarith [shifted_commutator_sandwich_eq_zero.1.1, shifted_commutator_sandwich_eq_zero.1.2, shifted_commutator_sandwich_eq_zero.2.1, shifted_commutator_sandwich_eq_zero.2.2, abs_nonneg C]
  have s : ∀ i j : Fin a.m, (0 : ℝ) ≤ (Pi.single i 1 : complex_coordinate_condition a.m ℝ) j := fun i j => by by_cases e : j = i <;> simp [e]
  have shifted_commutator_sandwich_eq_zero := fun i => k _ (s i)
  have mul_106 := k (Pi.single i 1 + Pi.single j 1) fun l => add_nonneg (s i l) (s j l)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (commutator_eq_image_bracket h (projective_line_zero_count (a.N i)) (projective_line_zero_count (a.N j))).2
  rw [show upper_half_plane_quadruple a _ = upper_half_plane_quadruple a (Pi.single i 1) + upper_half_plane_quadruple a (Pi.single j 1) by simp only [upper_half_plane_quadruple, Pi.add_apply, add_smul, Finset.sum_add_distrib],
    map_add, add_mul, mul_add, mul_add, shifted_commutator_sandwich_eq_zero, shifted_commutator_sandwich_eq_zero, H.linear_combination_single, H.linear_combination_single] at mul_106
  rw [bracket_eq_image_ad, (a.adjoint_commutator_estimate i j i).1, show projective_line_zero_count 0 = 0 from map_zero (int_coordinate_cast _), map_zero] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  linear_combination (norm := module) (2 : ℝ)⁻¹ • mul_106 + (2 : ℝ)⁻¹ • ad_mul_vec_eq_inclusion_mul_ad_mul_projection

theorem configuration_subgroup_eq (a : D.CompactDomainData) : ∃ S, RationalMatrixFamilyBounds S ∧ ∀ x ∈ a.K, ∀ c (s : ℝ) y, real_pair_transform_condition D (G a c s) x y → configuration_permutation_subgroup (τ y) S = configuration_permutation_subgroup (τ x) S := by
  have e : ∀ j, toR (∑ k, (a.N j k : ℚ) • r k) = real_linear_combination r (projective_line_zero_count (a.N j)) := fun j => Matrix.ext fun u v => by
    simp [toR, real_linear_combination, Fintype.linearCombination_apply, Matrix.sum_apply]
  let ι : upper_half_plane_relation g ℚ →+* upper_half_plane_relation g ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  obtain ⟨S, s1, s2⟩ := polynomial_growth_and_local_extension (n := fun j : a.K × Fin a.m => ∑ k, (a.N j.2 k : ℚ) • r k) (fun j => inj (by
    rw [map_add, map_mul, map_mul, map_zero, show ι (J (Fin g) ℚ) = J (Fin g) ℝ by ext (i | i) (j | j) <;> simp [ι, J, one_apply, apply_ite]]
    exact (e j.2 ▸ (commutator_eq_image_bracket h _ 0).1 : PlaceSpecialization (toR _)))) fun i j => inj ((map_mul ι _ _).trans
      ((congrArg₂ _ (e _) (e _)).trans ((linear_combination_mul_eq_zero h a i.1.2 _ _).trans (map_zero ι).symm)))
  refine ⟨S, s1, fun x m c s y t => congrArg det (sub_eq_zero.1 ?_)⟩
  have z : real_linear_combination r (s • upper_half_plane_quadruple a c) * S = 0 := by
    simp only [upper_half_plane_quadruple, map_smul, map_sum, Matrix.smul_mul, Matrix.sum_mul, ← e, fun j => s2 (⟨x, m⟩, j), smul_zero, Finset.sum_const_zero]
  have k : ∀ v : complex_coordinate_condition D.n ℝ, Sᵀ * (J (Fin g) ℝ * real_linear_combination r ⁅s • upper_half_plane_quadruple a c, v⁆) * S = 0 := fun v => by
    rw [← (commutator_eq_image_bracket h _ v).2, mul_sub, ← mul_assoc, eq_neg_of_add_eq_zero_right (commutator_eq_image_bracket h _ v).1]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, z, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg]
    rw [← Matrix.mul_assoc, ← transpose_mul, z, transpose_zero, Matrix.zero_mul, neg_zero, sub_zero]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, finite_type_of_open_fiber_point, finite_type_of_open_fiber_point, neg_sub_neg, ← neg_sub, ← mul_sub, R.abs_val_form_le h (eventual_integrality_after_extension t.1) (eventual_integrality_after_extension (a.exists_finite_valuation_cover_2.2 m)),
    analytic_on_complex_ball.Y.eq_mul_vec_of_real_pair (H.curve_eq_complexified_matrix a c s ▸ t :), H.coordinate_matrix_mul_vec_expansion, add_assoc, add_sub_cancel_left]
  simp only [map_add, map_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, k,
    smul_zero, add_zero, neg_zero]

variable (exists_rational_intertwiner_of_weight_vanishing : EvenAutomorphicFunctionConditions D 1 τ p b 𝒥)
include exists_rational_intertwiner_of_weight_vanishing
theorem exists_uniform_congruence_of_span {𝒯 : _} (L : SiegelGeometry.Sig_100 g M 𝒯) {P : MvPolynomial _ ℂ} (a : P.IsHomogeneous (2 * b)) :
    (fun y => 𝒥 y * MvPolynomial.eval (number_field_evaluation_estimate M (τ y)) P) ∈ D.affine_pullback_mem := by
  obtain ⟨C₀, c0, e⟩ := exists_rational_intertwiner_of_weight_vanishing.isi_100
  obtain ⟨_, -, C, c1, k⟩ := exists_uniform_matrix_bounds L
  obtain ⟨C₁, c2, shifted_commutator_sandwich_eq_zero⟩ := exists_linear_matrix_bound h (1 : upper_half_plane_relation g ℝ) (J (Fin g) ℝ)
  obtain ⟨C₂, mul_106⟩ := norm_eval_homogeneous_le a
  obtain ⟨C₃, c, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -⟩ := (H.common_zero_iff_of_span_eq D).2.2.2.2
  simp only [Matrix.one_mul] at shifted_commutator_sandwich_eq_zero
  refine differentiable_germ_and_valuation.2 ⟨(RationalBoxApproximation.integral_of_derivation_valuation_bounds D).mul_mem exists_rational_intertwiner_of_weight_vanishing.integral_of_derivation_valuation_bounds.1 (differentiable_germ_witt_comp h exists_rational_intertwiner_of_weight_vanishing ((SiegelGeometry.binary_map_spec g M 𝒯 L).2.2.2.2.2.2.2 _ P a).integral_of_derivation_valuation_bounds),
    mem_of_norm_sq_le (ψ := fun y => C₀ * C₂ ^ 2 * (C * C₁ ^ g) ^ b * |C₃| ^ p * (1 + ‖y.1‖) ^ (g * b + c * p))
      ⟨_, _, by positivity, fun y => ((norm_real _).trans (abs_of_nonneg (by positivity))).le⟩ fun y => ?_⟩
  have n0 := (rat_cast_single_one h y.2).2.det_pos
  have symmetric_shear_conjugation := inner_product_bound_pos_2 y.2
  have n1 : 0 ≤ exists_fixed_tripotent_of_idempotent M (τ y) := by rw [exists_fixed_tripotent_of_idempotent]; positivity
  calc _ = ‖𝒥 y‖ ^ 2 * ‖MvPolynomial.eval (number_field_evaluation_estimate M (τ y)) P‖ ^ 2 * 1 ^ p := by rw [one_pow, mul_one, ← mul_pow, ← norm_mul]
    _ ≤ ‖𝒥 y‖ ^ 2 * (C₂ * ‖number_field_evaluation_estimate M (τ y)‖ ^ (2 * b)) ^ 2 * (|C₃| * (1 + ‖y.1‖) ^ c * sum_100 D y) ^ p := by
      gcongr
      exacts [mul_106 _, (ad_mul_vec_eq_inclusion_mul_ad_mul_projection y y.2).2.2.2.1.trans (by gcongr; exact le_abs_self _)]
    _ = C₀ * C₂ ^ 2 * exists_fixed_tripotent_of_idempotent M (τ y) ^ b * (|C₃| * (1 + ‖y.1‖) ^ c) ^ p := by
      rw [mul_pow _ (sum_100 D y), mul_comm _ (sum_100 D y ^ p), mul_mul_mul_comm, e y (eventual_integrality_after_extension y.2), exists_fixed_tripotent_of_idempotent]
      ring
    _ ≤ C₀ * C₂ ^ 2 * (C * (C₁ * (1 + ‖y.1‖)) ^ g) ^ b * (|C₃| * (1 + ‖y.1‖) ^    c) ^ p := by
      gcongr
      exact (k _ (rat_cast_single_one h y.2)).2 _ (by positivity) (shifted_commutator_sandwich_eq_zero y y.2)
    _ = _ := by
      beta_reduce
      generalize 1 + ‖y.1‖ = t
      ring

theorem exists_chart_for_parameter_fiber (L : Sig_100 D Γ Y) (hf : FilteredRationalSection D Γ 1 (p * k) f) (a : D.CompactDomainData) : ∃ S C, RationalMatrixFamilyBounds S ∧ ∀ y ∈ a.set,
    isi_100 D (p * k) f y ^ 2 * configuration_permutation_subgroup (τ y) S ^ (b * k) ≤ C := by
  obtain ⟨C₀, c0, e⟩ := exists_rational_intertwiner_of_weight_vanishing.isi_100
  obtain ⟨S, s1, s2⟩ := configuration_subgroup_eq h a
  obtain ⟨C, shifted_commutator_sandwich_eq_zero⟩ := integral_test_bound_of_pair_transform L hf a
  obtain ⟨A, c, a0, mul_106⟩ := permutation_order_mem_growth_class h S
  obtain ⟨ρ, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := a.exists_finite_valuation_cover_2.1.isBounded.exists_norm_le
  have n := fun y m => R.derivation_criterion_of_generators h c0 e (eventual_integrality_after_extension (y := y) m)
  have e1 : ∀ y ∈ D.X, ‖dependent_pair_germ_bound (τ y) S ^ b / 𝒥 y ^ 1‖ ^ 2 = C₀⁻¹ * configuration_permutation_subgroup (τ y) S ^ b * sum_100 D y ^ p := fun y m => by
    rw [norm_div, div_pow, pow_one, div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.2 (n y m))), mul_assoc, mul_comm (sum_100 D y ^ p), e y (eventual_integrality_after_extension m),
      norm_pow, pow_right_comm, ← integral_and_residue_independent (rat_cast_single_one h m) s1.1, mul_mul_mul_comm, inv_mul_cancel₀ c0.ne', one_mul, mul_pow]
  have m1 : (fun y => dependent_pair_germ_bound (τ y) S ^ b / 𝒥 y ^ 1) ∈ D.affine_pullback_mem := differentiable_germ_and_valuation.2 ⟨analytic_on_complex_ball.P.differentiable_germ_div_pow ((RationalBoxApproximation.integral_of_derivation_valuation_bounds D).pow_mem (differentiable_germ_witt_comp h exists_rational_intertwiner_of_weight_vanishing (u := (dependent_pair_germ_bound · S))
    (R.differentiable_det fun i j => by
      simp only [mul_apply, derivation_to_triples, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr, Matrix.neg_apply, of_apply]
      fun_prop).differentiableOn) b) exists_rational_intertwiner_of_weight_vanishing.integral_of_derivation_valuation_bounds.1 n 1, mem_of_norm_sq_le (ψ := fun y => C₀⁻¹ * configuration_permutation_subgroup (τ y) S ^ b) (by
        simp only [ofReal_mul, ofReal_pow]
        exact (hypersurface_data D).smul_mem ((hypersurface_data D).pow_mem (permutation_order_mem_growth_class h S) b) (C₀⁻¹ : ℝ)) fun y => (e1 y y.2).trans_le
          (mul_le_of_le_one_right (mul_nonneg (inv_pos.2 c0).le (pow_pos (configuration_subgroup_pos (rat_cast_single_one h y.2) s1) b).le)
            (pow_le_one₀ (inner_product_bound_pos_2 y.2).le (inner_product_bound_le_one y.2)))⟩
  have dot_product_singleton_words : f * (fun y => dependent_pair_germ_bound (τ y) S ^ b / 𝒥 y ^ 1) ^ k ∈ D.affine_pullback_mem := (analytic_on_complex_ball.P.intertwining_condition D).mul_mem (filtered_section_one_iff.1 hf).1 ((analytic_on_complex_ball.P.intertwining_condition D).pow_mem m1 k)
  refine ⟨S, C ^ 2 * (A * (1 + ρ) ^ c) ^ (b * k), s1, fun y ⟨t, t0, x, m, tr⟩ => ?_⟩
  have hx := a.exists_finite_valuation_cover_2.2 m
  have u : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, real_pair_transform_condition D (G a t ζ) x y := fun ζ z =>
    a.pos (ζ • block_mem_lie_algebra_iff t) (fun j => by simpa [block_mem_lie_algebra_iff] using mul_nonneg z (t0 j)) x hx
  have e2 : ∀ ζ y, real_pair_transform_condition D (G a t ζ) x y → ‖complex_line_coefficient a t 0 (f * (fun y => dependent_pair_germ_bound (τ y) S ^ b / 𝒥 y ^ 1) ^ k) x ζ‖ ^ 2 =
      C₀⁻¹ ^ k * (isi_100 D (p * k) f y ^ 2 * configuration_permutation_subgroup (τ y) S ^ (b * k)) := fun ζ y v => by
    rw [complex_line_coefficient, pow_zero, div_one, symplectic_transform_formula weighted_projectors_mul_inverse hx (H.product_automorphism_of_fixed_vectors _ _ _) v, Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, mul_pow, pow_right_comm,
      e1 y v.1, H.norm_sq_eq_step_sum]
    ring
  obtain ⟨A', e', transfer_invariant_valuation_predicate⟩ := H.complex_line_polynomial_growth (k := 0) hx u dot_product_singleton_words
  have local_pair_relation := (norm_nonneg _).trans (ad_mul_vec_eq_inclusion_mul_ad_mul_projection x m)
  have := pow_le_pow_left₀ (norm_nonneg _) (H.norm_at_i_le (M := √(C₀⁻¹ ^ k * (C ^ 2 * (A * (1 + ρ) ^ c) ^ (b * k))))
    (fun ζ z => (u ζ z).elim fun _ v => (H.analytic_at_complex_line_coefficient hx v dot_product_singleton_words.1).differentiableAt) transfer_invariant_valuation_predicate fun s => Real.le_sqrt_of_sq_le (by
      have v := H.trace_eq_sum_real_embeddings a t hx s
      have := (configuration_subgroup_pos (rat_cast_single_one h hx) s1).le
      rw [e2 _ _ v, s2 x m _ _ _ v]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ H.form_weight_nonneg (shifted_commutator_sandwich_eq_zero x m _ _ _ v) 2) (pow_le_pow_left₀ this
        ((re_le_norm (configuration_permutation_subgroup (τ x) S : ℝ)).trans ((mul_106 ⟨x, hx⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (add_le_add le_rfl (ad_mul_vec_eq_inclusion_mul_ad_mul_projection x m)) c) a0))) _) (by positivity) (sq_nonneg C)) (by positivity))) 2
  rw [Real.sq_sqrt (by positivity), e2 I y tr] at this
  exact le_of_mul_le_mul_left this (by positivity)

omit h exists_rational_intertwiner_of_weight_vanishing
theorem exists_uniform_lattice_bound_1 (bounded_aeval_int : SiegelGeometry.absolute_value_hypothesis) (pow_100 : SiegelGeometry.valuation_reduction_principle) (red : valuation_reduction_principle) (sg : analytic_differentiability_condition_2) (up : signed_level_equivariance) : theta_stabilizer_action_norm_bound := fun g => (field_tower_polynomial_criterion bounded_aeval_int pow_100 g).imp fun M₀ =>
    And.imp_right fun lv M M0 d D r τ B q p b 𝒥 s h exists_rational_intertwiner_of_weight_vanishing => ⟨fun N n P => (lv _ (Nat.mul_pos M0 n) (d.mul_right N)).elim fun _ L =>
      exists_uniform_congruence_of_span h exists_rational_intertwiner_of_weight_vanishing L, fun Γ Y k f L hf => by
  obtain ⟨𝒯, L₀⟩ := lv M M0 d
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := period_map_equivariant up s h one_pos
  obtain ⟨R, -, hR⟩ := factorial_cardinality_bound (signed_level_realization_mul L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using exists_chart_for_parameter_fiber h exists_rational_intertwiner_of_weight_vanishing L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.norm_kronecker_eq_mul 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (transform_compact_domain weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, com_109⟩ := exists_uniform_matrix_bounds L₀
  obtain ⟨C₀, c1, e⟩ := exists_rational_intertwiner_of_weight_vanishing.isi_100
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, lift_compatibility_of_intertwining⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ lift_compatibility_of_intertwining
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, analytic_complexity_bound⟩ := u _ d3.2
  have shifted_commutator_sandwich_eq_zero := (s2 (transform_compact_domain weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap d2) a) (arithmeticAction_1 δ (arithmeticAction_1 γ y)) ⟨t, t0, arithmeticAction_1 δ x, Set.mem_image_of_mem _ a2, (analytic_on_complex_ball.Y.linear_combination_equivariant weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap d2) a _).symm.subst
    (motive := fun Z => D.PeriodUniformization Z _ _) (analytic_on_complex_ball.Y.period_uniformization_of_local_parameter weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap d2) a _ (a.exists_finite_valuation_cover_2.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have mul_106 := (com_109 _ (germ_mem_adjoin ε' (rat_cast_single_one h m))).1 _ (s1 (transform_compact_domain weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap d2) a))
  rw [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, is_adjoint_weight_basis.PolynomialRelations_8.weighted_value_action_invariant H.common_zero_iff_of_span_eq (L.1 d3.1) m ((filtered_section_one_iff.1 hf).2 _ d3.1 _ m), analytic_complexity_bound y m, H.norm_sq_eq_step_sum] at shifted_commutator_sandwich_eq_zero
  rw [weighted_theta_norm_invariant L₀ _ (rat_cast_single_one h m)] at mul_106
  generalize configuration_permutation_subgroup (SiegelGeometry.arithmeticAction_1 ε'.1 (τ y)) (S (transform_compact_domain weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap d2) a)) = w at shifted_commutator_sandwich_eq_zero mul_106
  haveI : Nonempty (SiegelGeometry.FiniteRelationWitnesses g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have symmetric_shear_conjugation := inner_product_bound_pos_2 m
  have n0 := (rat_cast_single_one h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (compare_scaled_points (number_field_evaluation_estimate M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos symmetric_shear_conjugation (p * k))
  calc _ = ‖f y‖ ^ 2 * sum_100 D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * sum_100 D y ^ (p * k) * (exists_fixed_tripotent_of_idempotent M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * sum_100 D y ^ (p * k) * w ^ (b * k) * (exists_fixed_tripotent_of_idempotent M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (exists_fixed_tripotent_of_idempotent M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero (by rw [exists_fixed_tripotent_of_idempotent]; positivity)
    _ = |C'| * ‖number_field_evaluation_estimate M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [exists_fixed_tripotent_of_idempotent]; ring
    _ = _ := by rw [← e y (eventual_integrality_after_extension m)]; ring⟩

end finite_scale_index.polynomial_differentiation_condition_1.U
