import P.ExistsBoundedEliminantOfInvariantFamil_M17148
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsWitnessOfSmallValuationRadius_M91968
import P.UnipotentLeGrowthGroup_M49364
import P.UniformPowerMemTransformSet_M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.B
open Matrix IsHypersurfacePresentation K
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (SurjectiveParabolicLieEndomorphism)
open Lie (ProductFieldAutomorphism)
open multivariate_polynomial_analytic_hypothesis (Ari_100 pairing_condition_of_abs_det_le)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open E.ArithmeticCoordinates_2 (eval_two_relation_of_algebraic_coefficients chain_matrix_conditions_iff_descends)
variable {D : IsHypersurfacePresentation} {p d M N : ℕ} {α : transform_compatible D.n ℚ} {a b k τ τ' : transform_compatible D.n (EventuallyRingHom p)} {q q' : prime_matrix_type p} {r : ℝ}
def uniform_good_reduction_at_prime : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} _ _ => good_reduction_at D p
theorem homogeneous_comparison_bound (homogeneous_triple_comparison : polynomial_matrix_condition_1) (norm_lt_one_of_trace_bounds : growth_group_powers_conjugates_and_classes) {C : D.LevelIndexedCoordinateFamily} (g : LocalSubgroupData D C) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds C).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds g))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4) PolynomialMethods.Y.WeightedIrreducibilityBounds fun N => 0 < N ∧ ∀ (p : ℕ) (q : prime_matrix_type p),
    (∀ a, ProductFieldAutomorphism D.L a → a ^ N ∈ grid_data_condition D q) ∧ ∃ cl : transform_compatible D.n (EventuallyRingHom p) → Fin N, ∀ a b, ProductFieldAutomorphism D.L a → ProductFieldAutomorphism D.L b → cl a = cl b → a * b⁻¹ ∈ grid_data_condition D q := by
  obtain ⟨σ, ⟨P, hP⟩, -, e, -⟩ := g.exists_generators_and_derivations
  rw [← hP] at e
  obtain ⟨N, is_compatible_lie_extension, h1, cl, h2⟩ := norm_lt_one_of_trace_bounds _ _ _ σ
  refine ⟨N, is_compatible_lie_extension, fun p q => ?_⟩
  obtain ⟨χ, hχ⟩ := exists_bounded_eliminant_of_invariant_family (D := D) q
  obtain ⟨f, hf⟩ : ∃ f : transform_compatible D.n (EventuallyRingHom p) →+* transform_compatible D.n ℂ, ∀ a, P.1 * f a = χ.mapMatrix a * P.1 :=
    ⟨(exists_alg_equiv_of_fixed_values P.inv_mul P.mul_inv).comp χ.mapMatrix, fun a => (congrArg _ (mul_assoc _ _ _)).trans (P.mul_inv_cancel_left _)⟩
  have a1 : ∀ a, ProductFieldAutomorphism D.L a → ProductFieldAutomorphism g.H₀.L (f a) := fun a h => ⟨h.1.map f, fun x => P.isUnit.mul_left_cancel (by
    rw [← mul_assoc, hf, mul_assoc, e, ← mul_assoc, ← mul_assoc, e, mulVec_mulVec, hf, mul_assoc _ P.1, hf, ← mulVec_mulVec,
      ← mul_assoc]
    exact congrArg (· * _) (map_ad_intertwining χ h.2 _))⟩
  have a2 : ∀ a, f a ∈ growth_subalgebra.G g.H₀ ⊤ ⊤ → a ∈ grid_data_condition D q := fun a h => let ⟨_, m, k⟩ := exists_intertwiner_of_ad_equivariant P.mul_inv e (growth_subalgebra_le_of_standard homogeneous_triple_comparison σ h)
    hχ a (Set.mem_of_eq_of_mem (P.isUnit.mul_right_cancel ((hf a).symm.trans k)) m)
  refine ⟨fun a h => a2 _ (by rw [map_pow]; exact (h1 _ (a1 a h)).1), fun a => cl (f a), fun a b h h' k => a2 _ ?_⟩
  rw [map_mul, ← inv_eq_right_inv (show f b * f b⁻¹ = 1 by
    rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h'.1), map_one])]
  exact h2 _ _ (a1 a h) (a1 b h') k
variable [Fact p.Prime]
theorem exists_intertwining_matrix (norm_lt_one_of_trace_bounds : growth_group_powers_conjugates_and_classes) {C : D.LevelIndexedCoordinateFamily} (e : RationalMatrixAlgebraConditions D C p) (h : intermediate_field_of_polynomial_hypotheses α ∈ U D.L ℂ) {c : integral_matrix_polynomial_bound.AnalyticLocalSection e.w C e.s M} {x y E} (on : c.power_series_evaluation_condition x y E) :
    ∃ g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring ℂ), E * intermediate_field_of_polynomial_hypotheses α = g * E := by
  have g2 : U e.s.L ℂ ≤ growth_subalgebra.G e.H ⊤ ⊤ := e.hH.2.1 ▸ unipotent_le_growth_group norm_lt_one_of_trace_bounds e.hH.1
  obtain ⟨f1, f2, -⟩ := (c.fr x y E on).2.1
  obtain ⟨S, s1, -⟩ := exists_etale_factorization_1 (L.killing_det_ne_zero D.mem) (e.hH.2.1 ▸ e.hH.1.scaled_mul_mem_filtration) f1 f2
  exact (exists_intertwiner_of_ad_equivariant s1 f2 h).imp fun _ v => ⟨g2 v.1, v.2⟩
variable (h3 : 3 < p)
include h3
omit h3 in
theorem matrix_finset_condition_1 : exists_representative_for_sigma_power := fun D C _ _ => ⟨3, three_pos, fun p _ e _ h3 f => by
  induction f with
  | zero =>
    intro y y' u h
    obtain ⟨γ, g, -, k⟩ := (C.one y (C.wf _ _ _ _ h).1 y' u).1 h
    exact ⟨_, mem_third_level_of_subspace_divisor h3 (adjoint_mem_divisor_data g), fun M m _ => hermitian_contraction_identity prod_vars_is_homogeneous (k M m)⟩
  | succ f ih =>
    intro y y' u h
    obtain ⟨y₁, v, m, -⟩ := theta_homogeneous_elimination e (C.wf _ _ _ _ h).1
    obtain ⟨v', m', k⟩ := C.inv _ _ _ _ m
    have t := C.mul _ _ _ _ _ _ _ m' h
    rw [show e.v.σ.symm.trans (e.v.σ ^ (f + 1)) = e.v.σ ^ f from mul_inv_eq_of_eq_mul (pow_succ _ _)] at t
    obtain ⟨a, a1, a2⟩ := ih _ _ _ t
    obtain ⟨b, evr_100, blm_100⟩ := exists_subgroup_test_function h3 e m
    refine ⟨a * b, mul_mem_matrix_set a1 evr_100, fun M m c => valuation_condition_iff_cartier_1.2 fun q => CartierOperator.trans ?_ ((valuation_condition_iff_cartier_1.1 (a2 M m c) q).coeff_mul_sub_extremes_mem
      (valuation_condition_iff_cartier_1.1 (blm_100 M m c) q) (norm_nonneg _) (cartier_operator_of_integer_matrix _) (cartier_operator_and_inv evr_100))⟩
    have := (valuation_condition_iff_cartier_1.1 (hermitian_contraction_identity prod_vars_is_homogeneous (L.congruent_mul_left (u M) (k M m))) q).symm
    rwa [mul_one, ← mul_assoc, coordinate_map_mul_vec, local_matrix_map_mul] at this⟩
variable (wei_130 : growth_subalgebra.witt_coordinate_lift_condition) (homogeneous_triple_comparison : polynomial_matrix_condition_1)
include wei_130 homogeneous_triple_comparison
theorem grid_mem_of_congruence (h : a ∈ fib_100 D p) {j : ℕ} (l : 1 < j * (q.1.1 - 1)) (e : CartierOperator q (‖(q.1.1 : ℚ_[q.1.1])‖ ^ j) (a - 1)) : a ∈ grid_data_condition D q := by
  have n1 := Padic.norm_p_lt_one (p := q.1.1)
  refine automorphism_radius_estimate wei_130 homogeneous_triple_comparison (L.killing_det_ne_zero D.mem) (product_field_automorphism_map (ψ q) (field_automorphism_of_fiber h3 h)) (pow_nonneg (padic_norm_nat_cast_pos q q.1.2.pos).le j) (fun s t => ?_) fun i j => ?_
  · rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ_[q.1.1] (PadicAlgCl q.1.1)), norm_algebraMap', ← pow_mul]
    by_cases c : q.1.1 = s + 1
    · obtain rfl := Nat.sub_eq_of_eq_add c
      exact (pow_lt_self_of_lt_one₀ (padic_norm_nat_cast_pos q q.1.2.pos) n1 l).trans_eq (congrArg (fun m : ℕ => ‖(m : ℚ_[q.1.1])‖) c)
    · exact (pow_lt_one₀ (norm_nonneg _) n1 (mul_ne_zero (left_ne_zero_of_mul l.ne_bot)
        (Nat.succ_ne_succ_iff.1 t.ne_one))).trans_eq (valuation_eq_uniformizer_pow_2 t ⟨q.1, c⟩).symm
  · rw [← map_one (ψ q).mapMatrix]
    exact ((congrArg norm (map_sub (algebraMap ℚ_[q.1.1] _) _ _).symm).trans (norm_algebraMap' _ _)).trans_le (e i j)
theorem subgroup_mem_grid_at_three (h : k ∈ exists_subgroup_matrix_decomposition D p 3) : k ∈ grid_data_condition D ⟨⟨3, Nat.prime_three⟩, h3.ne⟩ :=
  grid_mem_of_congruence h3 wei_130 homogeneous_triple_comparison h.1 (j := 1) one_lt_two (by rw [pow_one]; exact valuation_condition_iff_cartier_1.1 h.2.1 _)
theorem mem_grid_of_divisor (h : k ∈ SubspaceDivisorData D p) : k ∈ grid_data_condition D q := by
  obtain ⟨γ, g, e⟩ := h _ (pow_pos q.1.2.pos 2) (eventually_distance_bound_of_rationality prod_vars_is_homogeneous q 2)
  have := mul_mem (mem_fixed_span_iff.2 (mem_fixed_span_iff.1 (subgroup_mem_grid_at_three h3 wei_130 homogeneous_triple_comparison (mem_third_level_of_subspace_divisor h3 (adjoint_mem_divisor_data g))))) (grid_mem_of_congruence h3 wei_130 homogeneous_triple_comparison (q := q) (j := 2)
    (mul_mem_fiber_index (skew_adjoint_mem_fiber (exists_left_inverse_pullback (exists_intertwining_congruence_element g))) (fiber_mem_of_subspace_divisor h)) (by have := q.1.2.two_le; omega) (by
      rw [← pullback_factor_inv_mul (exists_intertwining_congruence_element g), ← mul_sub, ← norm_pow, ← Nat.cast_pow, matrix_mul_inv_and_inv_mul, ← one_mul ‖_‖]
      exact (cartier_operator_of_transform _).mul (valuation_condition_iff_cartier_1.1 e q).symm one_pos.le (norm_nonneg _)))
  rwa [← mul_assoc, matrix_transform_mul_inverse (exists_intertwining_congruence_element g), one_mul] at this
theorem mem_grid_of_matrix_decomposition (h : k ∈ exists_subgroup_matrix_decomposition D p 3) : k ∈ grid_data_condition D q := by
  have := subgroup_mem_grid_at_three h3 wei_130 homogeneous_triple_comparison h
  obtain ⟨_, α, k, -, rfl, h2⟩ := h.1
  exact mul_mem (mem_fixed_span_iff.2 (mem_fixed_span_iff.1 (grid_mem_of_mul_mem (mem_grid_of_divisor h3 wei_130 homogeneous_triple_comparison h2) this))) (mem_grid_of_divisor h3 wei_130 homogeneous_triple_comparison h2)
theorem mem_transform_set_iff (norm_lt_one_of_trace_bounds : growth_group_powers_conjugates_and_classes) (not_countable_image_ball : E.UnitRatioConditions D) {C : D.LevelIndexedCoordinateFamily} (e : RationalMatrixAlgebraConditions D C p) (q : prime_matrix_type p) : a ∈ e.eventual_transform_set ↔ a ∈ fib_100 D p ∧ a ∈ grid_data_condition D q := by
  have hk : (scaled_mul_mem_filtration e.s.L ℚ).det ≠ 0 := e.hH.2.1 ▸ e.hH.1.scaled_mul_mem_filtration
  have g1 : growth_subalgebra.G e.H ⊤ ⊤ ≤ U e.s.L ℂ := e.hH.2.1 ▸ growth_subalgebra_le_of_standard homogeneous_triple_comparison e.hH.1
  constructor
  · rintro ⟨d, α, k, shifted_commutator_sandwich_eq_zero, a1, rfl, h⟩
    refine ⟨mul_mem_fiber_index (skew_adjoint_mem_fiber a1) shifted_commutator_sandwich_eq_zero.1, mul_mem (mem_fixed_span_iff.2 ?_) (mem_grid_of_matrix_decomposition h3 wei_130 homogeneous_triple_comparison shifted_commutator_sandwich_eq_zero)⟩
    obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := e.weighted_monomial_mem.symplectic_phase_eq.2
    obtain ⟨c, m, x, E, on⟩ := e.integral_matrix_bound_data.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
    obtain ⟨g, m', eg⟩ := h c m x _ E on
    obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, -⟩ := (c.fr x _ E on).2.1
    obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_etale_factorization_1 (L.killing_det_ne_zero D.mem) hk f1 f2
    have determinant_product_equations_of_pos : ∀ x, S * ad e.s.L ℂ x = ad D.L ℂ (S *ᵥ x) * S := fun x => by rw [mul_vec_eq_zero_of_det_ne_zero, Matrix.mul_assoc, s1, Matrix.mul_one]
    obtain ⟨v, v1, v2⟩ := exists_intertwining_element (W := S) (fun x ⟨k, z⟩ => ⟨⟨k + 1, by
      rw [pow_succ, congrArg (_ * ·) (mul_vec_eq_zero_of_det_ne_zero x), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← intertwines_pow_1 (determinant_product_equations_of_pos x), z, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul]⟩, determinant_product_equations_of_pos x⟩) (g1 m')
    have c1 : S * E ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ := chain_matrix_conditions_iff_descends.2 fun x => by rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc]
    have z : E * (1 - S * E) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, s1, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact exists_idempotent_decomposition not_countable_image_ball (h_loc_230 := 1 - S * E) (fun x => (map_ring_bifiltration_exp_mul_exp _).1 (by rw [mulVec_mulVec, z, zero_mulVec])) ⟨sub_mem (one_mem _) c1, by
      rw [sub_mul, one_mul, Matrix.mul_assoc, z, Matrix.mul_zero, sub_zero], v, v1, by
      rw [sub_sub_cancel, central_matrix_commutes c1 v1, Matrix.mul_assoc, eg, ← Matrix.mul_assoc, v2, Matrix.mul_assoc]⟩
  · rintro ⟨⟨d, α, k, a1, rfl, shifted_commutator_sandwich_eq_zero⟩, h⟩
    exact ⟨d, α, k, mem_third_level_of_subspace_divisor h3 shifted_commutator_sandwich_eq_zero, a1, rfl, fun _ _ _ _ _ => exists_intertwining_matrix norm_lt_one_of_trace_bounds e (mem_fixed_span_iff.1 (grid_mem_of_mul_mem (mem_grid_of_divisor h3 wei_130 homogeneous_triple_comparison shifted_commutator_sandwich_eq_zero) h))⟩
omit h3
theorem uniform_prime_matrix_of_trace_bounds (norm_lt_one_of_trace_bounds : growth_group_powers_conjugates_and_classes) : uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 7)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => ∀ d α, WeightedPullbackData D D d α → skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.power_series_evaluation_condition x y E →
    ∃ g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring ℂ), E * intermediate_field_of_polynomial_hypotheses α = g * E := fun _ _ _ _ =>
  ⟨3, three_pos, fun _ _ e _ h3 _ _ _ m _ _ _ _ _ => exists_intertwining_matrix norm_lt_one_of_trace_bounds e (mem_fixed_span_iff.1 (subgroup_mem_grid_at_three h3 wei_130 homogeneous_triple_comparison m))⟩
theorem theta_embedding_of_mem (norm_lt_one_of_trace_bounds : growth_group_powers_conjugates_and_classes) (exists_generators_and_derivations : exists_compatible_level_operators) : uniform_power_mem_transform_set := fun D _ g s => by
  obtain ⟨N, is_compatible_lie_extension, h⟩ := homogeneous_comparison_bound homogeneous_triple_comparison norm_lt_one_of_trace_bounds g
  refine ⟨N * 3, by positivity, fun p _ e _ l => ?_⟩
  have h3 : 3 < p := by omega
  have k := fun q a => mem_transform_set_iff (a := a) h3 wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds (exists_generators_and_derivations D _ s g.exi_138).1 e q
  exact ⟨fun a m q => ((k q a).1 m).2, fun a m => ⟨field_automorphism_of_fiber h3 m, (k (exists_rational_functional_and_solution p).some _).2 ⟨pow_mem_fiber_index m _, by
    rw [pow_mul]; exact pow_mem ((h p _).1 a (field_automorphism_of_fiber h3 m)) 3⟩⟩⟩
theorem prime_nat_bound_of_matrix_criterion (norm_lt_one_of_trace_bounds : growth_group_powers_conjugates_and_classes) (exists_generators_and_derivations : exists_compatible_level_operators) (analytic_polynomial_of_matrix_bounds : E.graded_fraction_analytic_polynomial_bound) (prime_matrix_of_intermediate_field : uniform_good_reduction_at_prime) : integral_prime_condition := fun D C g s => by
  obtain ⟨c, c0, hc⟩ := homogeneous_triple_comparison _ D.L (L.killing_det_ne_zero D.mem)
  obtain ⟨c', -, prime_matrix_of_intermediate_field⟩ := prime_matrix_of_intermediate_field D C g s
  have not_countable_image_ball := (exists_generators_and_derivations D _ s g.exi_138).1
  refine ⟨(c' + 3) * c, by positivity, fun p _ e eg l => ?_⟩
  replace l := (Nat.le_mul_of_pos_right _ c0).trans_lt l
  have h3 : 3 < p := by omega
  have gi := fun q a => mem_transform_set_iff (a := a) h3 wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds not_countable_image_ball e q
  obtain ⟨q⟩ := exists_rational_functional_and_solution p
  refine ⟨?_, fun a m => ((gi q a).1 m).1, fun a m => ⟨?_, ?_⟩, fun _ _ _ => exists_subgroup_test_function h3 e, fun q h z => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨M, rfl⟩)
    · exact ⟨fiber_mem_of_subspace_divisor one_add_sqrt_le_two, fun a m => ⟨(field_automorphism_of_fiber h3 m).1, (fiber_mul_inv_and_mem h3 m).2, fun _ => mul_mem_fiber_index m⟩⟩
    · simp only [gi q]
      exact ⟨⟨fiber_mem_of_subspace_divisor one_add_sqrt_le_two, one_mem _⟩, fun a m => ⟨(field_automorphism_of_fiber h3 m.1).1, ⟨(fiber_mul_inv_and_mem h3 m.1).2, grid_mem_of_mul_mem m.2 (by
        rw [inv_mul_of_mem_fiber h3 m.1]; exact one_mem _)⟩, fun _ m' => ⟨mul_mem_fiber_index m.1 m'.1, mul_mem m.2 m'.2⟩⟩⟩
    · exact ⟨one_mem_matrix_set, fun a m => ⟨(field_automorphism_of_fiber h3 m.1).1, inv_mem_matrix_set h3 m, fun _ => mul_mem_matrix_set m⟩⟩
  · have u := (field_automorphism_of_fiber h3 m).1
    obtain ⟨d, α, k, a1, rfl, shifted_commutator_sandwich_eq_zero⟩ := m
    refine ⟨d, a1.1, u, (ideal_point_iff_norm_bounds a1.1).2 fun q => ?_, (ideal_point_iff_norm_bounds a1.1).2 fun q => ?_⟩
    · simpa only [mul_one] using (cartier_of_period_data a1).mul (weighted_homogeneous_integral_criterion shifted_commutator_sandwich_eq_zero) (by positivity) one_pos.le
    · rw [Matrix.mul_inv_rev, inv_skew_adjoint_eq a1]
      simpa only [one_mul] using (unit_condition_iff_cartier.1 (mem_third_level_of_subspace_divisor h3 shifted_commutator_sandwich_eq_zero).2.2 q).mul (cartier_of_period_data (exists_left_inverse_pullback a1)) one_pos.le (by positivity)
  · obtain ⟨d, α, a1, a2, a3⟩ := exists_extension_matrix_data h3 (prime_matrix_of_intermediate_field p e eg (by omega)) m
    exact ⟨d, _, a1, exists_left_inverse_pullback a2, by rwa [inv_eq_left_inv (matrix_transform_mul_inverse a2)]⟩
  · obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := hc _ h ((q.1.1 : ℚ_[q.1.1]) ^ (c' + 3)) (pow_ne_zero _ (Nat.cast_ne_zero.2 q.1.2.ne_zero)) z
    obtain ⟨τ, t1, rfl, t2⟩ := fiber_transform_compatibility h3 analytic_polynomial_of_matrix_bounds not_countable_image_ball u1
    exact ⟨τ, (gi q τ).2 ⟨t1, map_mem_unipotent (algebraMap _ _) u1⟩, t2, fun x i k => by
      rw [mem_subfield_of_algebraic_sequence x i k, ← _root_.zpow_natCast, ← _root_.zpow_mul, Nat.cast_mul, mul_assoc]⟩
end finite_scale_index.RankedValueSpace.B
