import P.ExistsRingMapsWithNilpotentImages_M22643
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ValuedPolynomialHypothesis_M93128
import P.IdealRepresentationCondition_M79009
import P.BoundedProductCondition_M94339
import P.PrimeIntegralCondition_M23623
import P.BoundedCoeffFamilyTransfer_M09274
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation
open Lie (ProductFieldAutomorphism)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over permutation_support_condition)
open Ideal (mem_span_singleton)
open finite_scale_index.SelfAdjointLieProjection (differential_transition_mul)
variable {p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {α β : transform_compatible D.n ℚ} {L L' N : ℕ}
  {a a' c : OrthogonalParitySystem e L} {b : OrthogonalParitySystem e L'} {κ κ' : transform_compatible D.n (EventuallyRingHom p)} {y y' : complex_coordinate_condition D.n ℝ} {U V : weighted_degree e} {γ : matrix_transformation_group D.n}
def prime_ideal_decomposition_condition : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e _ => ∀ L, ∀ a ∈ e.𝒜 L, ∀ (A : Type) [CommRing A] φ (x : a.R →+* A) G ψ, comm_ring_condition p A → Lift p φ →
  integral_matrix_polynomial_bound.Lift a ψ → transform_compatible_at e a φ x G → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) → IsUnit (exists_open_root_multiplicity_bound e.H e.μ ((e.Φ a ψ).map x))
theorem ring_condition_of_base_change (ty : matrix_ideal_condition_2) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_2) : prime_ideal_decomposition_condition := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction ty)) <| bounded_coeff_family_transfer arithmetic_analytic_parametrization_base_change <| prime_reduction_of_matrix_case fun D C p _ e _ h3 _ arithmetic_analytic_parametrization_base_change _ ty L a m A _ φ x G ψ pa l l' ⟨χ, k, f⟩ u => by
  obtain ⟨Y, t, rfl⟩ := ((arithmetic_analytic_parametrization_base_change L a m).2 χ k).2 ψ l' A φ x G pa l f
  have := ((ty _ _ _ ((arithmetic_analytic_parametrization_base_change L a m).2 ψ l').1 A _ _ _ _ (finite_scale_index.SelfAdjointLieProjection.bounded_matrix_comparison_of_odd_prime prod_vars_is_homogeneous (by omega) pa) (finite_scale_index.SelfAdjointLieProjection.frobenius_lifts_congruent l l')).2 Y t).2.1
  refine is_unit_of_congruent pa.2 u (mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← polynomial_expression_map, ← polynomial_expression_map, Matrix.map_mul, show Y.map (Ideal.Quotient.mk (differential_lie_comparison_reindex p A)) = (1 : transform_compatible _ A).map (Ideal.Quotient.mk (differential_lie_comparison_reindex p A)) from
    Matrix.ext fun i j => Ideal.Quotient.eq.2 (this i j), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl)
def prime_ideal_condition_58 : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 8)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => padic_specialization_property e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, IsQuasiperiodicLift a N a' κ U x x' Γ → FilteredCoefficientConditions a a' x x' Γ ∧
  ∀ φ, integral_matrix_polynomial_bound.Lift a' φ → IsUnit (exists_open_root_multiplicity_bound e.H e.μ ((e.Φ a' φ).map x'))
theorem prime_ideal_of_coordinate_estimates (w : automorphic_norm_condition_1) (sum_range_double_even_odd : translation_integral_polynomial_condition) (h : prime_ideal_decomposition_condition) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_2) (fb : ideal_condition) (cn : ideal_representation_condition) (cm : compatible_matrix_locus_of_controlled_fiber_maps_1) (definable_coordinate_bounds : valued_polynomial_hypothesis_1) : prime_ideal_condition_58 := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up (
  bounded_coeff_family_transfer h <| bounded_coeff_family_transfer arithmetic_analytic_parametrization_base_change <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction fb)) <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction cn)) <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction cm)) <| bounded_coeff_family_transfer definable_coordinate_bounds <|
    prime_reduction_of_matrix_case fun D C p _ e _ h3 _ ⟨E₀, definable_coordinate_bounds⟩ _ cm _ cn _ fb _ arithmetic_analytic_parametrization_base_change _ h M c a m a' m' N κ U x x' Γ F => by
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := arithmetic_analytic_parametrization_base_change _ a m
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := arithmetic_analytic_parametrization_base_change _ a' m'
  obtain ⟨-, exists_uniform_valuation_bound_of_is_algebraic, -, h_le_7245, -⟩ := w.2 p e.toLoc
  have ok := (k₀ _ l₀).1
  have h_loc_15063 := (k₁ _ l₁).1
  obtain ⟨c1, c2⟩ := cn _ _ _ ok e.W rfl e.valuation_ring_endomorphism U (exists_nonarchimedean_approximation w _) h_le_7245
  obtain ⟨I, rfl⟩ := c1 x F.nb.1.1 (F.nb.2 _ l₀)
  obtain ⟨⟨⟨u, -⟩, -⟩, -, ite_102, G, g1, g2⟩ := I.fr
  obtain ⟨⟨G', lift_compatibility_of_intertwining, -⟩, level_subgroup_of_matrix_and_polynomial⟩ := fb _ _ _ h_loc_15063 U.S I.c.φ x' U.pad I.ok.1.pad.2
  have exi_145 : U.polynomial_ideal_point_set_condition {z | (G' * Γ).map z = (Γ.map I.c.φ * G).map z ∧ RingBifiltration e.H e.μ (G'.map z)} := F.exi_145.mono fun z s ⟨α, y, o, t⟩ => by
    obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, spe_100, ⟨a1, a2, a3⟩, evr_100, blm_100, def_100⟩ := exists_indicator_witnesses definable_coordinate_bounds c m m' o t
    obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => loc_embedding_injective _ (DFunLike.congr_fun e1 f)
    obtain rfl : z.comp x' = x₁ := RingHom.ext fun f => loc_embedding_injective _ (DFunLike.congr_fun e2 f)
    obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.valuation_ring_endomorphism (z.comp I.x) exists_uniform_valuation_bound_of_is_algebraic h_le_7245
    have v := ((c2 0 I).2 _ _ z Z exists_uniform_valuation_bound_of_is_algebraic h_le_7245 q).1 (bifiltration_of_compatible a1.1 a2 (ring_bifiltration_diagonal_1 _) (a3 _ ⟨_, l₀, q⟩))
    have v' := def_100 _ ⟨_, l₁, map_eval_specialization lift_compatibility_of_intertwining v⟩
    have := comparison_trans (comparison_trans (a3 _ ⟨_, l₀, map_eval_specialization g1 v⟩) (integral_exponent_product_bound (N := N) (ν := ν) hr)) (relation_inv evr_100.1 v')
    rw [← show Γ.map z = _ from Matrix.map_injective (loc_embedding_injective e.toLoc) spe_100] at this
    refine ⟨?_, bifiltration_of_compatible evr_100.1 blm_100 (ring_bifiltration_diagonal_1 _) v'⟩
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, v]
    exact this
  refine ⟨fun B _ φ z G₁ G₂ pb l ⟨_, l1, f1⟩ ⟨_, exists_square_decomposition_of_quartic, f2⟩ => ?_, fun φ l => h _ a' m' _ _ _ G' φ U.pad I.ok.1.pad.2 l ⟨_, l₁, lift_compatibility_of_intertwining⟩
    (is_unit_of_bifiltration_1 (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit) U.pad.1 (level_subgroup_of_matrix_and_polynomial _ lift_compatibility_of_intertwining).1 fun i j r => dynamical_setting_of_local_bounds (exists_nonarchimedean_approximation w _) sum_range_double_even_odd exi_145 fun z _ o => (o.2 i j r).trans (map_zero z).symm)⟩
  obtain ⟨⟨G₀, symmetric_shear_conjugation, -⟩, -⟩ := fb _ _ _ I.ok.1 B φ z pb l
  have u' : IsUnit (I.e⁻¹.map z) := (isUnit_nonsing_inv_iff.2 u).map z.mapMatrix
  have := comparison_trans (relation_inv u' (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ ok (fun i => differential_transform_inverse u (ite_102 _)) g1 (relation_inv u g2) φ z _ _ pb l symmetric_shear_conjugation
    ((k₀ _ l1).2 _ l₀ B φ _ _ pb l f1))) (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ h_loc_15063 (fun i => differential_transition_mul (differential_transform_inverse u (ite_102 _)) (F.fl _ _ _)) lift_compatibility_of_intertwining
      (comparison_trans (relation_inv u g2) (matrix_ext_of_eval_eq_1 (exists_nonarchimedean_approximation w _) sum_range_double_even_odd exi_145 fun _ _ o => o.1)) φ z _ _ pb l symmetric_shear_conjugation ((k₁ _ exists_square_decomposition_of_quartic).2 _ l₁ B φ _ _ pb l f2))
  rwa [Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ (dyadic_weighted_fiber_estimate u')] at this)
def ring_hom_condition_of_over : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 8)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => padic_specialization_property e fun a => padic_specialization_property e fun b => ∀ η g β, int_102 D p β → Over a b η g β → ring_hom_condition_1 p η
theorem prime_ideal_of_polynomial_bound (nb : valuation_polynomial_hypothesis_2) (sp : exists_compatible_power_series_amalgamation) : ring_hom_condition_of_over := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( bounded_coeff_family_transfer nb <| bounded_coeff_family_transfer sp <| prime_reduction_of_matrix_case fun _ _ _ _ _ _ _ _ sp _ nb M c a m M' c' b m' η g β k o =>
  let (.intro (b := _) _ ⟨⟨U, x, n, _⟩, _⟩) := nb M c a m
  ((sp M c a m M' c' b m').1 η g β U x k o n).1)
theorem ring_condition_of_prime_ideal (w : automorphic_norm_condition_1) (sum_range_double_even_odd : translation_integral_polynomial_condition) (eval_sum_smul_basis : mv_polynomial_integrality) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_2) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_7) (f1 : prime_ideal_condition_58) (definable_coordinate_bounds : valued_polynomial_hypothesis_1) (hc : polynomial_valuation_compatibility_2) (exists_unique_adic_variable_lift : ring_hom_condition_of_over) (up : uniform_local_section_family_condition) : valuation_polynomial_compatibility := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up (
  bounded_coeff_family_transfer arithmetic_analytic_parametrization_base_change <| bounded_coeff_family_transfer zero_free_polydisc_iff_ring_bifiltration <| bounded_coeff_family_transfer f1 <| bounded_coeff_family_transfer definable_coordinate_bounds <| bounded_coeff_family_transfer hc <| bounded_coeff_family_transfer exists_unique_adic_variable_lift <| bounded_coeff_family_transfer up <|
    prime_reduction_of_matrix_case fun D C p _ e _ h3 _ up _ exists_unique_adic_variable_lift _ hc _ ⟨E₀, definable_coordinate_bounds⟩ _ f1 _ zero_free_polydisc_iff_ring_bifiltration _ arithmetic_analytic_parametrization_base_change M scaled_observable_family a m a' m' N κ U x x' Γ F => by
  have P := subspace_weight_of_specializations w sum_range_double_even_odd F.exi_145
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨P, (((zero_free_polydisc_iff_ring_bifiltration _ N a m a' m' κ _ _ x x' Γ).2 P).2.1 U.pad).2, (f1 M scaled_observable_family a m a' m' N κ U x x' Γ F).1, (f1 M scaled_observable_family a m a' m' N κ U x x' Γ F).2,
    fun z u => ((hc M scaled_observable_family a m a' m' N κ).1 _ _ _).2 fun f h => ?_, fun V π => F.pull w sum_range_double_even_odd eval_sum_smul_basis,
    fun b combine_algebra_blocks c com_124 γ k η g η' g' o o' A _ z ζ coeff_add_2 specialize_integer_variables => ?_⟩
  · rw [← u, ← val_map_ring_hom, dynamical_setting_of_local_bounds (exists_nonarchimedean_approximation w _) sum_range_double_even_odd F.exi_145 (g := 0) fun v s ⟨α, y, o, t⟩ => loc_embedding_injective _ ((val_map_ring_hom (e.ι.comp v) _ _ _ _ f).trans (by
      rw [section_comp_inclusion s, h α y _ _ _ (exists_indicator_witnesses definable_coordinate_bounds scaled_observable_family m m' o t).1 t, map_zero, map_zero])), map_zero]
  obtain ⟨B, _, i, y, h1, h2, h_loc_24669, h4⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep p _ _ U.S η prod_vars_is_homogeneous ⟨c.aeval_mem_span_of_quotient_span, c.tendsto_of_completion_fixed⟩ (exists_unique_adic_variable_lift M scaled_observable_family c com_124 M scaled_observable_family a' m' η g 1 identity_intertwining o) x' U.pad.1
  obtain ⟨v, ⟨v1, v2⟩, -⟩ := h4 A z ζ coeff_add_2 specialize_integer_variables
  have hm : SurjectiveParabolicLieEndomorphism U (U.up i h1 h2) i := ⟨rfl, fun _ => rfl⟩
  have F' := F.pull w sum_range_double_even_odd eval_sum_smul_basis hm
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := arithmetic_analytic_parametrization_base_change _ c com_124
  have u : IsUnit (g.1.map y) := g.isUnit.map y.mapMatrix
  refine ⟨U.up i h1 h2, i, y, v, hm, v1, v2, h_loc_24669, ?_⟩
  rw [← h_loc_24669] at F'
  rw [Units.val_mul, Matrix.map_mul, coe_units_inv, map_weighted_eval_sum_iff (dyadic_weighted_fiber_estimate g.isUnit), mul_assoc]
  refine ⟨F'.nb, F'.exi_145.mono fun s _ ⟨α, r, q, t⟩ => ⟨inv_height_bound_iff_mul_mem γ * α, r, weight_reflection_orbit_mul k q, ?_⟩, fun φ φ' d => differential_transition_mul (differential_transition_mul (F'.fl φ (.id _) d)
    (differential_transform_inverse u (bounded_lie_filtration_of_prime_base_change (k₀ _ l₀).1 o h1 y φ₀ _ d))) (bounded_lie_filtration_of_prime_base_change (k₀ _ l₀).1 o' h1 y φ₀ φ' d)⟩
  obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c com_124 η g ((e.ι.comp s).comp y) _ _ o t.2.1
  rw [Matrix.map_mul]
  refine weighted_pullback_comparison h3 l k o' (evaluation_congruence h3 l o n ?_)
  rwa [← mul_nonsing_inv_cancel_left _ (Γ.map i) (dyadic_weighted_fiber_estimate u), Matrix.map_mul] at t)
theorem prime_ideal_valuation_reduction (w : automorphic_norm_condition_1) (sum_range_double_even_odd : translation_integral_polynomial_condition) (exists_valuation_comparison_family : valuation_polynomial_compatibility) (on : multivariate_valuation_bound_1) : polynomial_valuation_condition_21 := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( bounded_coeff_family_transfer exists_valuation_comparison_family <| bounded_coeff_family_transfer on <|
    prime_reduction_of_matrix_case fun D C p _ e _ h3 _ on _ exists_valuation_comparison_family M scaled_observable_family a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₁ x₂ Γ g u F₁ F₂ => by
  refine subspace_weight_of_specializations w sum_range_double_even_odd (F₁.exi_145.mono fun z s ⟨α, y, o, t⟩ => ?_)
  obtain ⟨α₂, y₂, -, t₂⟩ := (exists_valuation_comparison_family M scaled_observable_family a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (section_comp_inclusion s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, def_101, -, -, -, cubic_threshold_le⟩ := o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := exists_translated_indicator_decomposition (fun _ => cartier_operator_and_inv k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [power_series_evaluation_unique h3 l v' v, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul, ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _
    ⟨level_equiv_of_indicator_decomposition l k₁ t, M, scaled_observable_family, a, m, a₁, m₁, U, x, x₁, _, F₁.symplectic_similitude_restriction (is_symm_congr t2), z, s, indicator_decomposition_change_index (is_symm_congr t2) t⟩
    ⟨level_equiv_of_indicator_decomposition l k₂ t₂, M, scaled_observable_family, a, m, a₂, m₂, U, x, x₂, _, F₂.symplectic_similitude_restriction (is_symm_congr s2), z, s, indicator_decomposition_change_index (is_symm_congr s2) t₂⟩
    M scaled_observable_family a₁ m₁ M scaled_observable_family a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map (e.ι.comp z).mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [action_iff_mul_action, height_action_comp def_101 cubic_threshold_le] at v₂
  refine ⟨inv_height_bound_iff_mul_mem γ, _, translated_threshold_lie_estimate cd hb' k, exists_intertwining_congruence_element k, ?_, E₁, E₂, height_action_comp def_101 cubic_threshold_le ▸ v₁, v₂, ?_⟩
  · have := conjugate_period_lattice_of_intertwining (unit_condition_iff_cartier.1 k₁.2.2) (conjugate_period_lattice_trans (valuation_relation_mul_left (fun _ => cartier_operator_of_transform γ) (is_symm_congr t2)) (local_matrix_map_mul (p := p) (inv_height_bound_iff_mul_mem γ) α ▸ s2))
    rwa [mul_assoc, mul_inv_of_mem_fiber h3 k₁.1, mul_one] at this
  · have := congrArg (fun z : OrthogonalTripotentDecomposition e => z * intermediate_field_of_polynomial_hypotheses α⁻¹) w₂
    simp only [matrix_lift_mul_2, Matrix.mul_assoc, pullback_factor_mul_inv t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this)
end finite_scale_index.period_coordinate_list
