import P.ThetaRelationOfHeightHypotheses_M97743
import P.DifferentialBoundAtInfinitePlaces_M04547
import P.HomogeneousBoundProdPow_M07551
import P.DistLeOfRareResidueError_M28198

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open SiegelGeometry SiegelGeometry.holds_for_admissible_forms
theorem _root_.AlgebraicPolynomials.valuation_cover_of_finite_family {infinite_place_bounds_1 : ℕ} (r : ObservableFiltrationHypotheses) (e : Ext) (go : arithmetic_level_condition infinite_place_bounds_1) : analytic_place_condition infinite_place_bounds_1 :=
  have multivariate_polynomial_condition_20 : analytic_differential_condition_12 := r.multivariate_polynomial_condition_20
  have analytic_differentiability_14 : coordinate_lift_compatibility := r.analytic_differentiability_14 e.complex_real_data e.matrix_vector_submodule
  have finite_analytic_condition_1 : special_linear_derivative_condition := r.finite_analytic_condition_1
  have analytic_differentiability_13 : siegel_domain_cover_and_ideal_condition := r.analytic_differentiability_13 e.hL2 e.group_field_condition e.continuous_group_condition e.analytic_matrix_condition_20 e.module_condition_1 e.analyticity e.adm_100 e.intermediate_field_matrix_2 finite_analytic_condition_1 multivariate_polynomial_condition_20 analytic_differentiability_14
  have polynomial_derivative_condition_2 : continuous_differential_condition := r.polynomial_derivative_condition_2
  have analytic_derivative_condition_47 : rational_coefficient_differential_condition := r.analytic_derivative_condition_47 e.analyticity e.analytic_polynomial_condition_51
  have analytic_derivative_condition_11 : theta_valuation_condition := r.analytic_derivative_condition_11 e.coordinate_polynomial_condition_10
  have matrix_differential_condition_7 : analytic_differentiation_hypothesis := r.matrix_differential_condition_7 e.analyticity e.coordinate_polynomial_condition_10 analytic_derivative_condition_47 analytic_derivative_condition_11
  have analytic_differential_relation_2 : analytic_extension_condition_21 := r.analytic_differential_relation_2 e.finite_index_condition_14 e.multivariate_polynomial_condition_85 e.finite_analytic_condition_5 e.box_dimension_divisibility e.dimension_eq e.dimension_eq_1 e.polynomial_data_16 polynomial_derivative_condition_2 matrix_differential_condition_7
  have finite_analytic_family_1 : differential_family_condition_1 := r.finite_analytic_family_1
  have differential_compat : analytic_derivative_condition_77 := r.differential_compat e.polynomial_differential_condition_4 e.finite_analytic_condition_5 e.dimension_eq_1
  have analytic_differential_compatibility : analytic_differential_condition_19 := r.analytic_differential_compatibility e.binary_map_property_2 e.hJ2 e.analyticity
  have analytic_differential_condition_20 : analytic_differential_condition_52 := r.analytic_differential_condition_20 e.hJ1 e.hJ2 e.complex_real_data e.ring_differential_condition
  have analytic_regular_condition_2 : number_field_prime_condition_58 := r.analytic_regular_condition_2 e.continuous_group_condition analytic_differential_condition_20
  have analytic_derivative_compatibility : analytic_family_condition_8 := r.analytic_derivative_compatibility e.matrix_vector_submodule finite_analytic_condition_1 analytic_differentiability_14 analytic_differential_compatibility analytic_regular_condition_2 analytic_differential_relation_2
  have differentiability_condition_29 : lifted_coordinate_det_and_transformation := r.differentiability_condition_29 e.integral_polynomial_condition_33 e.analytic_matrix_condition_8 e.coordinate_independence e.family_independence_1
  have analytic_condition_9 : analytic_differentiability_hypothesis_1 := r.analytic_condition_9 e.hL2 e.group_field_condition e.continuous_group_condition e.analyticity e.analytic_family_independence_2 e.matrix_vector_submodule e.adm_100 analytic_differentiability_14 differentiability_condition_29
  have h_loc_2687 : invariant_form_derivative_condition := analytic_polynomial_differentiation e.analyticity e.analytic_family_independence_2 e.lie_103
  have analytic_differential_condition_95 : analytic_growth_condition_19 := r.analytic_differential_condition_95 e.lie_103 finite_analytic_family_1
  differential_bound_at_infinite_places go e.matrix_vector_submodule e.adm_100 e.analytic_family_independence analytic_differentiability_14 analytic_differentiability_13 analytic_derivative_compatibility differentiability_condition_29 analytic_condition_9 h_loc_2687 analytic_differential_condition_95 differential_compat
end is_admissible_matrix.holds_for_admissible_forms
namespace AlgebraicPolynomials
open MvPolynomial differentiable_function_integral_estimate Filter
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding)
variable {k : ℕ}
theorem number_field_of_growth (l : is_admissible_matrix.ComplexMatrixIdentities) (h : ∀ g, arithmetic_index_condition k g (is_admissible_matrix.galois_equivariant_correspondence_growth.level_condition_1 g)) : infinite_place_condition_1 k := fun g => arithmetic_index_condition.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p =>
  (h T k y p).elim fun N u => ⟨_, N, (is_admissible_matrix.galois_equivariant_correspondence_growth.witt_lift_le_arithmetic_lift l is_admissible_matrix.galois_equivariant_correspondence_growth.orthogonal_splitting_bot p.1).1, le_rfl, u⟩
theorem valuation_bound_of_eight_le (h : square_corner_number_field_condition) (hk : 8 ≤ k) : infinite_place_bound_1 k := fun g M l r => by
  obtain ⟨c, -, h⟩ := h g M (l.mono hk le_rfl) r (PolynomialMatrix_4.E 95 M + (g + r)) ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  refine ⟨c, fun A a => ⟨_, fun 𝔲 T T' k _ y y' s p p' => by
    simpa only [and_true, true_and] using h A a (_ + ⌈A⌉₊) (Nat.le_add_right _ _)
      ((Nat.le_ceil A).trans (Nat.cast_le.2 (Nat.le_add_left _ _))) 𝔲 T T' k y y' s p p'⟩⟩
theorem eventually_closed_projective_embedding {σ : Type} (f : MvPolynomial σ ℤ) : ∀ᶠ b in atTop, ClosedProjectiveEmbedding f b (2 ^ b) := by
  have up : ∀ {P : ℕ → Prop}, (∀ᶠ b in atTop, P (b + 1)) → ∀ᶠ b in atTop, P b := fun h => by
    rwa [← map_add_atTop_eq_nat 1, eventually_map]
  induction f using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_ge_atTop a.natAbs] with b hb t ρ h _
    have : |(a : ℝ)| ≤ 2 ^ b := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hb.trans Nat.lt_two_pow_self.le
    simpa using this.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))
  | add p q hp hq =>
    refine up ?_
    filter_upwards [hp, hq] with b hp hq t ρ h u
    have : 0 ≤ (2 : ℝ) ^ b * ρ ^ b := by positivity
    rw [map_add, pow_succ, pow_succ]
    nlinarith [norm_add_le (aeval t p) (aeval t q), hp t ρ h u, hq t ρ h u]
  | mul_X p i hp =>
    refine up ?_
    filter_upwards [hp] with b hp t ρ h u
    have : 0 ≤ (2 : ℝ) ^ b * ρ ^ b := by positivity
    rw [map_mul, aeval_X, norm_mul, pow_succ, pow_succ]
    nlinarith [mul_le_mul (hp t ρ h u) (u i) (norm_nonneg _) this]
theorem eventually_encoding_size_bounds {g r M : ℕ} {𝔲 : is_admissible_matrix.Sub r} (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) : ∀ᶠ R in atTop, EncodingSizeBounds D R := by
  obtain ⟨N, h⟩ := is_admissible_matrix.period_coordinate_list.exists_finite_index_span 𝔲
  filter_upwards [eventually_ge_atTop (PolynomialMatrix_4.E 95 M), eventually_ge_atTop (g + r), eventually_ge_atTop D.n,
    eventually_all.2 fun i => eventually_ge_atTop (D.α i).degree, eventually_ge_atTop N] with R a b c d e
  exact ⟨⟨a, b⟩, c, d, h.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 e), c⟩)⟩
theorem polynomial_estimate_of_embedding_weights (h : differential_data_point_height_bound) (hk : 7 ≤ k) : arithmetic_coefficient_bound_at_level k := fun g M l r 𝔲 D μ _ 𝒢 hG => by
  let e := Fintype.equivFin μ
  obtain ⟨R, exists_common_period_mod_ideal, le, zero_free_polydisc_iff_ring_bifiltration⟩ := ((eventually_encoding_size_bounds D).and ((eventually_ge_atTop (Fintype.card μ)).and
    ((eventually_all_finset 𝒢).2 fun F _ => eventually_closed_projective_embedding (rename (Sum.map e id) F)))).exists
  refine ⟨PolynomialMatrix_4.E 30 R, fun k k₁ _ _ a V hV T hT y t a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack => ?_⟩
  have polynomial_eval_at_point : V = EquivariantFiltrationFamily (is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) D.θ (rename (Sum.map e id) '' 𝒢) fun i => (a (e.symm i) : ℂ) := by
    refine hV.trans (Set.ext fun p => and_congr_right fun _ => ?_)
    have : Sum.elim (fun i => (a (e.symm i) : ℂ)) (D.θ p) ∘ Sum.map e id = Sum.elim (fun i => (a i : ℂ)) (D.θ p) :=
      funext fun i => by cases i <;> simp
    exact (Set.forall_mem_image.trans (forall₂_congr fun F _ => by rw [aeval_rename, this])).symm
  have common_divisor_coordinates : is_admissible_matrix.galois_equivariant_correspondence_growth.ht (a ∘ e.symm) = is_admissible_matrix.galois_equivariant_correspondence_growth.ht a := congrArg (· / _) (e.symm.sum_comp fun i => Height.logHeight₁ (a i))
  refine common_divisor_coordinates ▸ h g M (l.mono hk le_rfl) r 𝔲 D R exists_common_period_mod_ideal _ le _ ?_ k k₁ (a ∘ e.symm) T (polynomial_eval_at_point ▸ hT) y t a1 a2 a3 le_one_sub_inv_mul (polynomial_eval_at_point ▸ iterate_two_pow_le_ack) iterate_ack_le_higher_ack
  rintro _ ⟨F, u, rfl⟩
  refine ⟨zero_free_polydisc_iff_ring_bifiltration F u, (hG F u).imp fun n w d hd => ?_⟩
  obtain ⟨v, rfl, wed_100⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← w wed_100, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  exact Finsupp.sum_congr fun i _ => by cases i <;> rfl
end AlgebraicPolynomials
