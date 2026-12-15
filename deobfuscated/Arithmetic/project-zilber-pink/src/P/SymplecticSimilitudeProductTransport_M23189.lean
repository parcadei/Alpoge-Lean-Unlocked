import P.SeparatingLevelsOfArithmeticBounds_M78849
import P.ExistsUniformEventualBound_M75365

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor
open Matrix Set finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (complex_polynomial_ideal_degree_condition)
open finite_scale_index.analytic_on_complex_ball (local_parameter has_normalized_inverse_data)
variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {ι : Type} [Fintype ι] {u : complex_coordinate_condition D.n ℝ → ι → ℂ} {k : ℕ}

theorem add_two_pow_le_double_pow {K d} {x : ι → ℂ} (h : RationalAndLocalMatrixData K d x) (e : ℕ) : (d + 2) ^ e ≤ (d + 1) ^ (2 * e) := by
  obtain ⟨Q, a, b⟩ := h
  obtain ⟨w, c, -⟩ := b (RingEquiv.refl ℂ) fun _ _ => rfl
  have := (Finset.card_pos.2 ⟨w, c⟩).trans_le a
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) e
theorem local_matrix_data_mul_1 {K d} {x y : ι → ℂ} (h : RationalAndLocalMatrixData K d x) (h' : RationalAndLocalMatrixData K d y) : RationalAndLocalMatrixData K (d * d) fun p : ι × ι => x p.1 * y p.2 := by
  classical
  obtain ⟨Q, a, b⟩ := h
  obtain ⟨R, a', b'⟩ := h'
  refine ⟨(Q ×ˢ R).image fun w p => w.1 p.1 * w.2 p.2, Finset.card_image_le.trans ((Finset.card_product _ _).le.trans
    (Nat.mul_le_mul a a')), fun σ f => ?_⟩
  obtain ⟨_, c, s, s0, rfl⟩ := b σ f
  obtain ⟨_, c', t, t0, rfl⟩ := b' σ f
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product c c'), s * t, mul_ne_zero s0 t0, funext fun p => by
    simp [mul_mul_mul_comm]⟩
variable (v : RationalMatrixAlgebraConditions)
include v
omit [Fintype ι] in
theorem valuation_tuple_equivalent_of_bounds {E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : analytic_polynomial_principle e) {Δ} (g : subgroup_correspondence e Γ Γ Δ) (c : SeparatingLiftFamily D Γ k u) :
    SeparatingLiftFamily E Δ k (exists_generators_with_coordinate_ratios e u u) := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ dyadic_quadratic_valuation_bound E from left_coordinate_pullback_mem h v.ch (c.dyadic_quadratic_valuation_bound p.1).1) (right_coordinate_pullback_mem h v.ch (c.dyadic_quadratic_valuation_bound p.2).1),
    fun γ m z a => ?_⟩, fun z a o => ?_, fun z a z' a' ⟨s, s0, o⟩ => ?_⟩ <;> obtain ⟨x, y, rfl⟩ := exists_split_fin_vector e z <;>
    obtain ⟨a, b⟩ := (mem_product_domain_iff h x y).1 a
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    simp only [arithmetic_action_block_sum, product_coordinate_apply, local_parameter, integral_matrix_pair_condition_2, automorphy_factor_prod_eq_mul h v.ch a b]
    exact (congrArg₂ _ ((c.dyadic_quadratic_valuation_bound p.1).2 α i x a) ((c.dyadic_quadratic_valuation_bound p.2).2 β j y b)).trans (by rw [mul_pow, mul_mul_mul_comm]; rfl)
  · obtain ⟨i, p⟩ := Function.ne_iff.1 (c.ne x a)
    obtain ⟨j, q⟩ := Function.ne_iff.1 (c.ne y b)
    exact mul_ne_zero p q ((product_coordinate_apply u u (i, j)).symm.trans (congrFun o _))
  · obtain ⟨x', y', rfl⟩ := exists_split_fin_vector e z'
    obtain ⟨a', b'⟩ := (mem_product_domain_iff h x' y').1 a'
    have o : ∀ i j, u x' i * u y' j = s * (u x i * u y j) := fun i j => by simpa only [product_coordinate_apply, Pi.smul_apply, smul_eq_mul] using congrFun o (i, j)
    obtain ⟨i₀, p⟩ := Function.ne_iff.1 (c.ne x' a')
    obtain ⟨j₀, q⟩ := Function.ne_iff.1 (c.ne y' b')
    obtain ⟨α, i, _, rfl, rfl⟩ := c.sep x a x' a' (homogeneous_relation_of_cross_products_eq (c.ne x a) (c.ne x' a') fun i j => mul_right_cancel₀ q (by
      linear_combination u x i * o j j₀ - u x j * o i j₀))
    obtain ⟨β, j, _, rfl, rfl⟩ := c.sep y b y' b' (homogeneous_relation_of_cross_products_eq (c.ne y b) (c.ne y' b') fun i j => mul_right_cancel₀ p (by
      linear_combination u y i * o i₀ j - u y j * o i₀ i))
    exact ⟨_, (g _).2 ⟨α, i, β, j, rfl⟩, _, rfl, (arithmetic_action_block_sum _ _ _ _).symm⟩
theorem symplectic_similitude_product_transport (galois_valuation_estimate : matrix_descent_1) (ms : finite_index_condition) (invariant_eq_prod_one_sub_sq : graded_vanishing_filtration_bound_1) {S : DerivationEmbeddingInvariance} (complex_of_rooted_direction_system : theta_relations_field_condition S) (ar : is_arithmetic_subgroup D.L D.y₀ Γ) (c : SeparatingLiftFamily D Γ k u)
    (s : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ x ∈ D.X, ∀ φ, rational_subspace_matrix_condition D.L D.L (D.subobject_of_weighted_submodule x) φ → exists_positive_trace_ratio φ *ᵥ x ∈ D.X → RationalAndLocalMatrixData s d (u x) →
      RationalAndLocalMatrixData s d (u (exists_positive_trace_ratio φ *ᵥ x)) → ∃ N : ℕ, 0 < N ∧ N ≤ (d + 2) ^ e ∧ ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ D.subobject_of_weighted_submodule x → ∃ b, (N : ℚ) • φ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b := by
  obtain ⟨E, e, h⟩ := deriv_eval_eq_sum_linear_coeff_mul_deriv D D
  obtain ⟨Δ, g, b⟩ := exists_compatible_arithmetic_subgroup h v ar ar
  obtain ⟨m, ga⟩ := exists_independent_descent v galois_valuation_estimate b (valuation_tuple_equivalent_of_bounds v h g c) ms complex_of_rooted_direction_system s
  obtain ⟨l, invariant_eq_prod_one_sub_sq⟩ := invariant_eq_prod_one_sub_sq D D E e h
  obtain ⟨r, hr⟩ := bounded_integral_flat_relation.exists_simple_lie_algebra_realization (((Polynomial.X * Polynomial.X + 2) ^ m + 2) ^ l)
  refine ⟨r, fun d x i φ p j q q' => ?_⟩
  have z := (mem_product_domain_iff h _ _).2 ⟨i, j⟩
  obtain ⟨γ, o, t⟩ := ga (d * d) _ z ((funext (product_coordinate_apply u u)).symm ▸ local_matrix_data_mul_1 q q')
  rw [small_range_action v (mem_unit_bound_of_transformation v.lv (b.1 γ o)) z] at t
  obtain ⟨α, -, β, -, rfl⟩ := (g γ).1 o
  have shifted_commutator_sandwich_eq_zero : E.subobject_of_weighted_submodule (bound_succ_of_transfer e x (exists_positive_trace_ratio φ *ᵥ x)) ≤ (D.subobject_of_weighted_submodule x).map ((append_linear_map ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := transform_subobject_le_lie ⟨z, by
    rintro _ ⟨a, w, rfl⟩ _ ⟨a', w', rfl⟩
    exact ⟨_, (L.small_range_sequence_of_det i).2.1 a w a' w', (congrArg (bound_succ_of_transfer e _) (p a w a' w')).trans (ad_pair_apply h _ _ _ _).symm⟩,
    L.mem_real_span_of_rational_duals.2 fun ψ => ⟨_, L.mem_real_span_of_rational_duals.1 (L.small_range_sequence_of_det i).2.2 ψ, (congrArg (bound_succ_of_transfer e _) (L.linear_map_comp_rat_mul_vec ψ φ x).symm).trans (linear_map_transfer ψ).symm⟩⟩
  have mul_106 : ∀ a b, inv_height_bound_iff_mul_mem (exi_114 e α β) *ᵥ bound_succ_of_transfer e a b = bound_succ_of_transfer e (inv_height_bound_iff_mul_mem α *ᵥ a) (inv_height_bound_iff_mul_mem β *ᵥ b) := fun a b => by rw [inv_height_bound_iff_mul_mem, integral_matrix_pair_condition_2, block_mul_vec_pair]; rfl
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ (γ : matrix_transformation_group D.n) a, inv_height_bound_iff_mul_mem γ⁻¹ *ᵥ inv_height_bound_iff_mul_mem γ *ᵥ a = a := fun γ a => by
    rw [mulVec_mulVec, show inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
      rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]), one_mulVec]
  have scaled_product_le_scaled_sq : ∀ b, thi_100 e 0 b ∈ (E.subobject_of_weighted_submodule (bound_succ_of_transfer e x (exists_positive_trace_ratio φ *ᵥ x))).map (inv_height_bound_iff_mul_mem (exi_114 e α β)).mulVecLin → b = 0 := fun b ⟨w, tez_100, twm_100⟩ => by
    obtain ⟨a, -, rfl⟩ := shifted_commutator_sandwich_eq_zero tez_100
    obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := (pair_eq_pair_iff_1 _ _ _ _).1 ((mul_106 a (φ *ᵥ a)).symm.trans twm_100)
    rw [← y2, ← ad_mul_vec_eq_inclusion_mul_ad_mul_projection α a, mixed_anticommutator_eq_scaled_delta, mulVec_zero, mulVec_zero, mulVec_zero]
  obtain ⟨N, n0, n1, power_growth_estimate_of_le_pow⟩ := invariant_eq_prod_one_sub_sq _ _ t fun b w _ => scaled_product_le_scaled_sq b w
  refine ⟨N, n0, n1.trans (by simpa using hr d), fun a w => ?_⟩
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta⟩ := mem_place_image_iff.1 (transform_subobject_le_lie (small_range_sequence_restrict h (L.small_range_sequence_of_det z)) w)
  obtain ⟨a', -, y2⟩ := shifted_commutator_sandwich_eq_zero mixed_anticommutator_eq_scaled_delta
  obtain ⟨rfl, rfl⟩ : a' = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∧ φ *ᵥ a' = y := (pair_eq_pair_iff_1 _ _ _ _).1 y2
  obtain ⟨f, h_le_4472⟩ := power_growth_estimate_of_le_pow (α.1 *ᵥ a) (inv_height_bound_iff_mul_mem β *ᵥ φ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ⟨_, mixed_anticommutator_eq_scaled_delta, (mul_106 _ _).trans (congrArg (bound_succ_of_transfer e · _) (local_approximation_bound.int_mul_vec_cast_rat _ a).symm)⟩
    fun b w => by simp [scaled_product_le_scaled_sq b w, killing_pairing_ne_zero]
  exact ⟨β⁻¹.1 *ᵥ f, by rw [local_approximation_bound.int_mul_vec_cast_rat, ← h_le_4472, mulVec_smul]; exact congrArg _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection β _).symm⟩

theorem coordinate_extensionality (bounded_polynomial_projection : form_zero_locus_characterization) (g : Γ ≤ D.norm_kronecker_eq_mul 1) (c : uniform_derivation_property D.L D.y₀ Γ) : ∃ u : complex_coordinate_condition D.n ℝ → Fin c.r → ℂ, SeparatingLiftFamily D Γ c.k u ∧
    ∀ s d y, c.PolynomialGrowthFiltration s d y ↔ y ∈ D.X ∧ complex_polynomial_ideal_degree_condition (Subfield.closure (s : Set ℂ)) d (u y) := by
  obtain ⟨B, d1, d2, d3⟩ := bounded_polynomial_projection D
  refine ⟨fun y i => c.f i (B y), ⟨fun i => let ⟨a, b, t⟩ := (d3 Γ g _).1 _ (c.form i); ⟨dyadic_bound_of_normalized_inverse v.nu a t, b⟩,
    fun y m z => (c.ne y _ (d1 y m)).elim fun i w => w (congrFun z i), fun x m y m' ⟨s, _, e⟩ =>
      (c.sep x _ y _ (d1 x m) (d1 y m') fun i j => ?_).imp fun _ t => ⟨t.1, x, rfl, t.2⟩⟩, fun s d y => and_congr_right fun m =>
    exists_congr fun K => and_congr_right fun _ => and_congr_right fun _ => ⟨fun t i j => t _ (d1 y m) j i, fun t F f i j => ?_⟩⟩
  · rw [show c.f j (B y) = s * c.f j (B x) from congrFun e j, show c.f i (B y) = s * c.f i (B x) from congrFun e i]
    ring
  · obtain ⟨r, tendsto_inv_pow_at_top_zero, e⟩ := d2 y F f
    rw [e Γ _ _ (c.form i), e Γ _ _ (c.form j), mul_div_mul_left _ _ (pow_ne_zero _ tendsto_inv_pow_at_top_zero)]
    exact t j i
theorem uniform_bound_of_projective_generators_1 (galois_valuation_estimate : matrix_descent_1) (bounded_polynomial_projection : form_zero_locus_characterization) (cr : dedekind_number_field_condition_21) (S : DerivationEmbeddingInvariance) (ar : is_arithmetic_subgroup D.L D.y₀ Γ) : zilber_pink_height_condition_1 D.L D.y₀ Γ := by
  have h := field_tower_polynomial_criterion v ar
  refine ⟨?_, fun c => ?_⟩
  · obtain ⟨r, k, u, c, b⟩ := cr D Γ ar
    obtain ⟨B, -, d2, d3⟩ := bounded_polynomial_projection D
    choose f f1 f2 using fun i => (d3 Γ h.g1 k).2 _ (c.dyadic_quadratic_valuation_bound i).1.1 (c.dyadic_quadratic_valuation_bound i).2 (b i)
    have q : ∀ y F, IntegralDifferentialBasis D.L D.y₀ y F → HomogeneousEliminationData (u y) fun i => f i F := fun y F t => let ⟨s, s0, e⟩ := d2 y F t
      ⟨_, pow_ne_zero k s0, funext fun i => (e Γ k _ (f1 i)).trans (congrArg _ (f2 i y t.1))⟩
    have n : ∀ y F, IntegralDifferentialBasis D.L D.y₀ y F → (fun i => f i F) ≠ 0 := fun y F t => let ⟨_, s0, e⟩ := q y F t
      e ▸ smul_ne_zero s0 (c.ne y t.1)
    exact ⟨⟨r, k, f, f1, fun y F t => Function.ne_iff.1 (n y F t), fun x F y G t t' m => (c.sep x t.1 y t'.1 (div_eq_of_homogeneous_elimination_1 (q x F t)
      (div_eq_of_homogeneous_elimination_1 (homogeneous_relation_of_cross_products_eq (n x F t) (n y G t') m) (polarization_symm (q y G t'))))).imp fun _ ⟨a, _, i, j⟩ => ⟨a, i ▸ j⟩⟩⟩
  · obtain ⟨u, a, b⟩ := coordinate_extensionality v bounded_polynomial_projection h.g1 c
    obtain ⟨s, t⟩ := theta_ratio_algebraic v galois_valuation_estimate ar a S
    unfold dim exists_convex_interpolation_data matrix_domain_condition
    rw [h.e]
    exact ⟨s, fun T i d J j => have m := differential_continuity_condition.ControlledDifferentialFactorization.closed_subset_cone ((h.snd v).1 T i).1 j
      (t J m (Nat.le_zero.1 ((h.linearized_chart_bound v i j).trans_eq d))).imp fun d w => (b s d J).2 ⟨m, w⟩⟩
omit v in
theorem is_least_trace_realization {y} (m : y ∈ D.X) : IsLeast {U | PolynomialTraceRealization D.L U y} (D.subobject_of_weighted_submodule y) := ⟨(L.small_range_sequence_of_det m).2, fun _ a => transform_subobject_le_lie ⟨m, a⟩⟩

theorem all (fb : analytic_continuation_hypothesis_1) (sc : field_valuation_compatibility) (commuting_span_involution_bound : matrix_growth_condition_1) (galois_valuation_estimate : matrix_descent_1) (bounded_polynomial_projection : form_zero_locus_characterization) (invariant_eq_prod_one_sub_sq : graded_vanishing_filtration_bound_1) (ms : finite_index_condition) (cr : dedekind_number_field_condition_21) (dg : height_bound_condition_3) (c2 : finite_group_action_condition)
    (eval_eq_zero_of_aeval_eq_zero_of_indep : finite_group_orbit_condition) (zp : matrix_differential_hypothesis_1) (complex_of_rooted_direction_system : ∃ S, theta_relations_field_condition S) : integral_extension_absolute_height_bound := fun n L J Γ m ar => by
  obtain ⟨S, complex_of_rooted_direction_system⟩ := complex_of_rooted_direction_system
  have h := field_tower_polynomial_criterion v (D := ⟨n, L, J, m⟩) ar
  refine ⟨(separating_levels_of_arithmetic_bounds v zp h).1, (separating_levels_of_arithmetic_bounds v zp h).2, intermediate_bound_of_arithmetic v zp h, exists_uniform_eventual_bound v zp fb sc commuting_span_involution_bound galois_valuation_estimate bounded_polynomial_projection dg c2 eval_eq_zero_of_aeval_eq_zero_of_indep S h.ar, uniform_bound_of_projective_generators_1 v galois_valuation_estimate bounded_polynomial_projection cr S h.ar,
    fun c s => ?_, fun c s => ?_⟩ <;> obtain ⟨u, a, b⟩ := coordinate_extensionality v bounded_polynomial_projection h.g1 c
  · obtain ⟨e, t⟩ := exists_independent_descent v galois_valuation_estimate h.ar a ms complex_of_rooted_direction_system s
    refine ⟨2 * e, fun d y w => ?_⟩
    obtain ⟨i, j⟩ := (b s d y).1 w
    have q := level_monodromy_comparison (a.ne y i) j
    obtain ⟨γ, g, o⟩ := t d y i q
    have z := matrix_action_mem_of_maps_le v.lv (h.g1 g) i
    obtain ⟨⟨l1, exists_square_decomposition_of_quartic⟩, exi_119⟩ := h.exists_local_analytic_factorization v z
    refine ⟨γ, g, _, is_least_trace_realization z, bounded_integral_flat_relation.mono o (add_two_pow_le_double_pow q e), (congrFun (congrFun (conjugate_projector_eq (D := ⟨n, L, J, m⟩)) _) _).symm ▸
      ⟨⟨l1, (congrArg (· ∈ _) (inverse_action_action γ y)).mp (h.exi_104 ((h.snd v).1 _ l1).1 (inv_mem g) exists_square_decomposition_of_quartic)⟩, fun T w =>
        exi_119 ⟨w.1, h.exi_104 ((h.snd v).1 T w.1).1 g w.2⟩⟩⟩
  · obtain ⟨e, t⟩ := symplectic_similitude_product_transport v galois_valuation_estimate ms invariant_eq_prod_one_sub_sq complex_of_rooted_direction_system h.ar a s
    refine ⟨2 * e, fun d y U φ l p w w' => ?_⟩
    obtain ⟨i, j⟩ := (b s d y).1 w
    obtain ⟨i', j'⟩ := (b s d _).1 w'
    obtain rfl := l.unique (is_least_trace_realization i)
    exact (t d y i φ p i' (level_monodromy_comparison (a.ne y i) j) (level_monodromy_comparison (a.ne _ i') j')).imp fun N o =>
      ⟨o.1, o.2.1.trans (add_two_pow_le_double_pow (level_monodromy_comparison (a.ne y i) j) e), o.2.2⟩

end finite_scale_index.WeightedAutomorphyFactor
