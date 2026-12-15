import P.CurvePointVanishingOfFiberHypotheses_M69088
import P.WeightLtOfBoundaryBound_M52827

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.A
open Matrix IsHypersurfacePresentation K
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses GermExpressionBound admissible_real_coordinates AnalyticLocalSection)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p M M' d d' : ℕ} {y y' y'' z z' : complex_coordinate_condition D.n ℝ} {α β : transform_compatible D.n ℚ} {γ γ' : matrix_transformation_group D.n}
  {a a' a'' b k k' η : transform_compatible D.n (EventuallyRingHom p)}
def exists_group_element_intertwining : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ d α, WeightedPullbackData D D d α → skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.power_series_evaluation_condition x y E →
  ∃ g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring ℂ), E * intermediate_field_of_polynomial_hypotheses α = g * E
theorem conjugate_period_lattice_refl : matrix_congruent_at_level M a a := valuation_condition_iff_cartier_1.2 fun _ => cartier_sub_self (norm_nonneg _)
theorem is_symm_congr (h : matrix_congruent_at_level M a b) : matrix_congruent_at_level M b a := valuation_condition_iff_cartier_1.2 fun q => (valuation_condition_iff_cartier_1.1 h q).symm
theorem conjugate_period_lattice_trans (h : matrix_congruent_at_level M a b) (h' : matrix_congruent_at_level M b k) : matrix_congruent_at_level M a k := valuation_condition_iff_cartier_1.2 fun q => (valuation_condition_iff_cartier_1.1 h q).trans (valuation_condition_iff_cartier_1.1 h' q)
theorem conjugate_lattice_of_inclusion (l : M ∣ M') (h : matrix_congruent_at_level M' a b) : matrix_congruent_at_level M a b := valuation_condition_iff_cartier_1.2 fun q => (valuation_condition_iff_cartier_1.1 h q).mono (padic_norm_le_of_dvd q l)
theorem valuation_relation_mul_left (i : ∀ q, CartierOperator q 1 k) (h : matrix_congruent_at_level M a b) : matrix_congruent_at_level M (k * a) (k * b) := valuation_condition_iff_cartier_1.2 fun q => by
  rw [← mul_sub]; exact ((i q).mul (valuation_condition_iff_cartier_1.1 h q) zero_le_one (norm_nonneg _)).mono (one_mul _).le
theorem conjugate_period_lattice_of_intertwining (i : ∀ q, CartierOperator q 1 k) (h : matrix_congruent_at_level M a b) : matrix_congruent_at_level M (a * k) (b * k) := valuation_condition_iff_cartier_1.2 fun q => by
  rw [← sub_mul]; exact ((valuation_condition_iff_cartier_1.1 h q).mul (i q) (norm_nonneg _) zero_le_one).mono (mul_one _).le
theorem matrix_congruent_mul (d0 : 0 < d) (d1 : 0 < d') (i : ∀ q : prime_matrix_type p, CartierOperator q ‖(d : ℚ_[q.1.1])‖⁻¹ k) (j : ∀ q : prime_matrix_type p, CartierOperator q ‖(d' : ℚ_[q.1.1])‖⁻¹ η)
    (h : matrix_congruent_at_level (M * (d * d')) a b) : matrix_congruent_at_level M (k * (a * η)) (k * (b * η)) := valuation_condition_iff_cartier_1.2 fun q => by
  have := (padic_norm_nat_cast_pos q d0).ne'
  have := (padic_norm_nat_cast_pos q d1).ne'
  rw [← mul_sub, ← sub_mul]
  exact ((i q).mul ((valuation_condition_iff_cartier_1.1 h q).mul (j q) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).mono
    (le_of_eq (by rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul]; field_simp))
theorem matrix_mul_action_eq_comp_apply (γ γ' : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 (γ * γ') y = arithmeticAction_1 γ (arithmeticAction_1 γ' y) := by
  rw [← matrix_action_eq_arithmetic_action, ← matrix_action_eq_arithmetic_action, ← matrix_action_eq_arithmetic_action, matrix_cast_mul_1, action_iff_mul_action]
theorem factor_mul_inv : inv_height_bound_iff_mul_mem (1 : matrix_transformation_group D.n) = 1 := L.matrix_lift_one
theorem one_matrix_action (y : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 (1 : matrix_transformation_group D.n) y = y := by rw [← matrix_action_eq_arithmetic_action, factor_mul_inv, trace_one_ne_zero_of_finite_extension]
theorem inverse_action_action (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 γ⁻¹ (arithmeticAction_1 γ y) = y := by rw [← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action]
theorem inv_transform_mul_transform_mul_cancel (γ : matrix_transformation_group D.n) (a : transform_compatible D.n (EventuallyRingHom p)) : skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ⁻¹) * (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * a) = a := by
  rw [← mul_assoc, ← local_matrix_map_mul, ← matrix_cast_mul_1, inv_mul_cancel, factor_mul_inv, endpoint_order_one, one_mul]
theorem pullback_factor_mul_inv (h : WeightedPullbackData D D d α) : intermediate_field_of_polynomial_hypotheses α * intermediate_field_of_polynomial_hypotheses α⁻¹ = 1 := by rw [← matrix_lift_mul_2, mul_inv_eq_one_of_weighted_pullback h, transform_single_one]
theorem pullback_inverse_mul (h : WeightedPullbackData D D d α) : intermediate_field_of_polynomial_hypotheses α⁻¹ * intermediate_field_of_polynomial_hypotheses α = 1 := by rw [← matrix_lift_mul_2, inv_mul_of_weighted_pullback h, transform_single_one]
def BoundedThetaHom (y : complex_coordinate_condition D.n ℝ) (a : transform_compatible D.n (EventuallyRingHom p)) (y' : complex_coordinate_condition D.n ℝ) (a' : transform_compatible D.n (EventuallyRingHom p)) : Prop :=
  ∃ d α, Nat.Coprime d p ∧ WeightedPullbackData D D d α ∧ y' = trdeg_of_independent_coordinate_polynomials α y ∧ a' = skew_adjoint_of_hermitian_contraction p α * a
theorem BoundedThetaHom.exists_root_reflection_matrix : BoundedThetaHom y a y a := ⟨1, 1, Nat.coprime_one_left p, orbit_approximation_even_scale, (trace_one_ne_zero_of_finite_extension y).symm, by rw [endpoint_order_one, one_mul]⟩
theorem BoundedThetaHom.symm (h : BoundedThetaHom y a y' a') : BoundedThetaHom y' a' y a := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  exact ⟨d, α⁻¹, c, exists_left_inverse_pullback h, by rw [← action_iff_mul_action, inv_mul_of_weighted_pullback h, trace_one_ne_zero_of_finite_extension], by rw [← mul_assoc, pullback_factor_inv_mul h, one_mul]⟩
theorem BoundedThetaHom.trans (h : BoundedThetaHom y a y' a') (h' : BoundedThetaHom y' a' y'' a'') : BoundedThetaHom y a y'' a'' := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  obtain ⟨d', β, c', h', rfl, rfl⟩ := h'
  exact ⟨_, _, c'.mul_left c, weighted_pullback_comp h' h, (action_iff_mul_action _ _ _).symm, by rw [local_matrix_map_mul, mul_assoc]⟩
theorem BoundedThetaHom.exists_congruent_factor (h : BoundedThetaHom y a y' a') (η) : BoundedThetaHom y (a * η) y' (a' * η) :=
  let ⟨d, α, c, h, u, w⟩ := h; ⟨d, α, c, h, u, by rw [w, mul_assoc]⟩
section
variable {v : integral_matrix_polynomial_bound.PadicComplexValuation p}
theorem germ_expression_refl (h : admissible_real_coordinates v C y) : GermExpressionBound v C M 0 y y :=
  let ⟨i, h⟩ := h; ⟨i, h, h, fun _ _ _ => by rw [sub_self, map_zero]; exact zero_lt_one⟩
theorem germ_expression_bound_transport (h : GermExpressionBound v C M 0 y y') : GermExpressionBound v C M 0 y' y :=
  let ⟨i, a, b, h⟩ := h; ⟨i, b, a, fun f u w => by rw [Valuation.map_sub_swap]; exact h f u w⟩
theorem admissible_of_germ_bound_zero (h : GermExpressionBound v C M 0 y y') : admissible_real_coordinates v C y := let ⟨i, a, _⟩ := h; ⟨i, a⟩
theorem mem_domain_of_admissible (h : admissible_real_coordinates v C y) : y ∈ D.X := let ⟨_, a⟩ := h; a.1
theorem germ_bound_of_dvd (h3 : 3 ∣ M) (l : M ∣ M') (m : 0 < M') (h : GermExpressionBound v C M' 0 y y') : GermExpressionBound v C M 0 y y' := by
  obtain ⟨i, a, b, h⟩ := h
  refine ⟨i, a, b, fun f u w => h f ?_ fun γ g => w γ ⟨generated_le_of_subset l g.1, g.2⟩⟩
  rw [pow_zero, mul_one] at u ⊢
  obtain ⟨k, -, hk⟩ := (C.base M (Nat.pos_of_dvd_of_pos l m) h3).1.full
  obtain ⟨k', shifted_commutator_sandwich_eq_zero, hk'⟩ := (C.base M' m (h3.trans l)).1.full
  have t : ∀ j (P : MvPolynomial (Fin (C.r M)) ℂ), P.IsHomogeneous (j * k') → ∃ P' : MvPolynomial (Fin (C.r M')) ℂ,
      P'.IsHomogeneous (k * j) ∧ ∀ y ∈ D.X, MvPolynomial.eval (C.θ M y) P = MvPolynomial.eval (C.θ M' y) P' := fun j P hP => by
    have := (hk _ fun y => MvPolynomial.eval (C.θ M y) P).2 ⟨P, hP, fun _ _ => rfl⟩
    refine (hk' _ _).1 ⟨this.1, fun γ g y hy => (this.2 γ (generated_le_of_subset l g) y hy).trans ?_⟩
    rw [show k * (j * k') = k' * (k * j) by ring]
  refine ⟨u.1, fun y₀ h₀ n₀ => ?_⟩
  obtain ⟨j, P, Q, hP, hQ, nz, e⟩ := u.2 y₀ h₀ n₀
  obtain ⟨k'', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero shifted_commutator_sandwich_eq_zero.ne'
  obtain ⟨P', p1, p2⟩ := t j (Q ^ k'' * P) (by rw [mul_add, mul_one]; exact (hQ.pow k'').mul hP)
  obtain ⟨Q', bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := t j (Q ^ (k'' + 1)) (hQ.pow _)
  exact ⟨_, P', Q', p1, bracket_quadratic_form_le, by rw [← definable_formula_exists_arrays _ h₀, map_pow]; exact pow_ne_zero _ nz, fun y hy n => by
    rw [← definable_formula_exists_arrays y hy, ← p2 y hy, map_mul, map_pow, map_pow, ← e y hy n]; ring⟩
def IsBoundedIndependentPresentation {R : Type} [CommRing R] (x x' : R →+* v.V) : Prop := ∀ f, v.V.valuation (x f - x' f : ℂ) < 1
variable {R : Type} [CommRing R] {x x' x'' : R →+* v.V} in
theorem IsBoundedIndependentPresentation.bounded_correspondence_of_common_source (h : IsBoundedIndependentPresentation x x') (h' : IsBoundedIndependentPresentation x x'') : IsBoundedIndependentPresentation x' x'' := fun f => by
  rw [← sub_sub_sub_cancel_left _ _ (x f : ℂ)]; exact Valuation.map_sub_lt _ (h' f) (h f)
variable {R : Type} [CommRing R] {x : R →+* v.V} in
theorem IsBoundedIndependentPresentation.exists_root_reflection_matrix : IsBoundedIndependentPresentation x x := fun _ => by rw [sub_self, map_zero]; exact zero_lt_one
variable [Fact p.Prime] {s : integral_matrix_polynomial_bound.ValuativeRankOneBounds} {c : AnalyticLocalSection v C s M} {x x' : c.R →+* v.V} {E E' : Matrix (Fin s.N) (Fin D.n) ℂ}
theorem integral_condition_of_series_eval (h : c.power_series_evaluation_condition x y E) : admissible_real_coordinates v C y := (c.fr _ _ _ h).1
theorem theta_level_comparison (h : c.power_series_evaluation_condition x y E) (h' : c.power_series_evaluation_condition x' y' E') (n : IsBoundedIndependentPresentation x x') : GermExpressionBound v C M 0 y y' :=
  (c.scaled_ball_mean_le_integral x y E h y').2 ⟨x', ⟨⟨E', h'⟩, n⟩, fun _ u =>
    ((c.scaled_ball_mean_le_integral x' y' E' h' y').1 (germ_expression_refl (integral_condition_of_series_eval h'))).unique ⟨u.1, n.bounded_correspondence_of_common_source u.2⟩ ⟨⟨E', h'⟩, IsBoundedIndependentPresentation.exists_root_reflection_matrix⟩⟩
theorem exists_independent_evaluation (h : c.power_series_evaluation_condition x y E) (n : GermExpressionBound v C M 0 y y') : ∃ x' E', c.power_series_evaluation_condition x' y' E' ∧ IsBoundedIndependentPresentation x x' :=
  let ⟨x', ⟨⟨E', a⟩, b⟩, _⟩ := (c.scaled_ball_mean_le_integral x y E h y').1 n; ⟨x', E', a, b⟩
theorem evaluation_condition_mul_transform (g : γ ∈ D.norm_kronecker_eq_mul M) (h : c.power_series_evaluation_condition x (arithmeticAction_1 γ y) E) : c.power_series_evaluation_condition x y (E * intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ)) :=
  ((c.fr _ _ _ h).2.2 _ _).2 ⟨γ⁻¹, inv_mem g, (inverse_action_action γ y).symm, by
    rw [← complex_matrix_eq_int_cast, ← matrix_mul_inv_and_inv_mul, Matrix.mul_assoc, pullback_factor_mul_inv (exists_intertwining_congruence_element g), Matrix.mul_one]⟩
theorem evaluation_action (g : γ ∈ D.norm_kronecker_eq_mul M) (h : c.power_series_evaluation_condition x y E) : c.power_series_evaluation_condition x (arithmeticAction_1 γ y) (E * intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ⁻¹)) :=
  evaluation_condition_mul_transform (inv_mem g) ((inverse_action_action γ y).symm ▸ h)
theorem mul_right_cancel_of_evaluation (h : c.power_series_evaluation_condition x y E) {g g' : transform_compatible s.N ℂ} (u : g * E = g' * E) : g = g' := mulVec_injective (funext fun z => by
  obtain ⟨z', rfl⟩ : z ∈ LinearMap.range E.mulVecLin := by
    rw [Submodule.eq_top_of_finrank_eq ((c.fr _ _ _ h).2.1.1.trans (Module.finrank_fin_fun ℂ).symm)]
    trivial
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, u])
variable (v) in
def Bou_100 (E E' : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop := ∃ k : transform_compatible s.N v.V, IsUnit k ∧ integral_matrix_polynomial_bound.RingBifiltration k ∧ E' = k.map v.V.subtype * E
omit [Fact p.Prime] in
theorem Bou_100.bounded_correspondence_of_common_source {E''} (h : Bou_100 v E E') (h' : Bou_100 v E E'') : Bou_100 v E' E'' := by
  obtain ⟨k, u, f, rfl⟩ := h
  obtain ⟨k', u', f', rfl⟩ := h'
  have i := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u)
  letI := u.invertible
  exact ⟨k' * k⁻¹, u'.mul (.of_mul_eq_one _ i), fun i j l => BlockTriangular.mul (b := fun i => OrderDual.toDual (s.w i))
    (fun i j l => f' i j l) (blockTriangular_inv_of_blockTriangular fun i j l => f i j l) l, by
      rw [← Matrix.mul_assoc, ← Matrix.map_mul, mul_assoc, i, mul_one]⟩
omit [Fact p.Prime] in
theorem Bou_100.symm (h : Bou_100 v E E') : Bou_100 v E' E := h.bounded_correspondence_of_common_source ⟨1, isUnit_one, fun i j l => one_apply_ne fun u => l.ne (u ▸ rfl), by
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]⟩
end
variable [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p)
theorem germ_expression_trans (c : M.Coprime p) (h : GermExpressionBound e.w C (3 * M) 0 y y') (h' : GermExpressionBound e.w C (3 * M) 0 y' y'') : GermExpressionBound e.w C (3 * M) 0 y y'' := by
  obtain ⟨a, -, x, E, o⟩ := e.integral_matrix_bound_data.cover M y' c (admissible_of_germ_bound_zero h')
  obtain ⟨_, _, def_101, n1⟩ := exists_independent_evaluation o (germ_expression_bound_transport h)
  obtain ⟨_, _, ist_100, power_growth_estimate_of_le_pow⟩ := exists_independent_evaluation o h'
  exact theta_level_comparison def_101 ist_100 (n1.bounded_correspondence_of_common_source power_growth_estimate_of_le_pow)
theorem germ_bound_arithmetic_action (c : M.Coprime p) (g : γ ∈ D.norm_kronecker_eq_mul 3) (h : GermExpressionBound e.w C (3 * M) 0 y y') : GermExpressionBound e.w C (3 * M) 0 (arithmeticAction_1 γ y) (arithmeticAction_1 γ y') := by
  rw [← matrix_action_eq_arithmetic_action, ← matrix_action_eq_arithmetic_action]
  exact (e.weighted_monomial_mem.tower_1 M 0 c).2.2 1 (Nat.coprime_one_left p) _ y y' (exists_intertwining_congruence_element g) (by rwa [one_pow, mul_one])
theorem inertia_action_of_finite_order (c : M.Coprime p) (g : γ ∈ D.norm_kronecker_eq_mul 3) (g' : γ' ∈ D.norm_kronecker_eq_mul 3) (h : GermExpressionBound e.w C (3 * M) 0 (arithmeticAction_1 γ y) (arithmeticAction_1 γ' y)) :
    matrix_congruent_at_level (3 * M) (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ)) (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ')) := by
  have := germ_bound_arithmetic_action e c (inv_mem g') h
  rw [inverse_action_action, ← matrix_mul_action_eq_comp_apply] at this
  have := valuation_relation_mul_left (fun _ => cartier_operator_of_transform γ') (lift_congruent_one (((e.weighted_monomial_mem.tower_1 M 0 c).1 y y (germ_expression_refl (admissible_of_germ_bound_zero (germ_expression_bound_transport this)))).2 _
    (mul_mem (inv_mem g') g) this).1 (prod_vars_is_homogeneous (p := p)))
  rwa [← local_matrix_map_mul, ← matrix_cast_mul_1, mul_inv_cancel_left, mul_one] at this
def local_pair_relation (y : complex_coordinate_condition D.n ℝ) (a : transform_compatible D.n (EventuallyRingHom p)) (y' : complex_coordinate_condition D.n ℝ) (a' : transform_compatible D.n (EventuallyRingHom p)) : Prop := ∀ M, 0 < M → M.Coprime p →
  ∃ γ ∈ D.norm_kronecker_eq_mul 3, GermExpressionBound e.w C (3 * M) 0 (arithmeticAction_1 γ y) y' ∧ matrix_congruent_at_level (3 * M) (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * a) a'
variable {e}
theorem local_pair_relation.exists_root_reflection_matrix (h : admissible_real_coordinates e.w C y) : local_pair_relation e y a y a := fun _ _ _ =>
  ⟨1, one_mem _, by rw [one_matrix_action]; exact germ_expression_refl h, by rw [factor_mul_inv, endpoint_order_one, one_mul]; exact conjugate_period_lattice_refl⟩
theorem local_pair_relation.symm (h : local_pair_relation e y a y' a') : local_pair_relation e y' a' y a := fun M m c => by
  obtain ⟨γ, g, s, u⟩ := h M m c
  exact ⟨γ⁻¹, inv_mem g, by simpa only [inverse_action_action] using germ_bound_arithmetic_action e c (inv_mem g) (germ_expression_bound_transport s),
    by simpa only [inv_transform_mul_transform_mul_cancel] using valuation_relation_mul_left (fun _ => cartier_operator_of_transform γ⁻¹) (is_symm_congr u)⟩
theorem local_pair_relation.trans (h : local_pair_relation e y a y' a') (h' : local_pair_relation e y' a' y'' a'') : local_pair_relation e y a y'' a'' := fun M m c => by
  obtain ⟨γ, g, s, u⟩ := h M m c
  obtain ⟨γ', g', s', u'⟩ := h' M m c
  exact ⟨γ' * γ, mul_mem g' g, by rw [matrix_mul_action_eq_comp_apply]; exact germ_expression_trans e c (germ_bound_arithmetic_action e c g' s) s',
    by rw [matrix_cast_mul_1, local_matrix_map_mul, mul_assoc]; exact conjugate_period_lattice_trans (valuation_relation_mul_left (fun _ => cartier_operator_of_transform γ') u) u'⟩
theorem BoundedThetaHom.compatible_lift_of_unit_eval (h : BoundedThetaHom y a y' a') (i : admissible_real_coordinates e.w C y) : admissible_real_coordinates e.w C y' := let ⟨d, α, _, h, u, _⟩ := h; u ▸ e.norm_sq_mul_pow_le_sum_of_squares d α y h i
theorem BoundedThetaHom.gaussian_twist_jet (h : BoundedThetaHom y a y' a') (i : a ∈ fib_100 D p) : a' ∈ fib_100 D p := let ⟨_, _, _, h, _, u⟩ := h; u ▸ mul_mem_fiber_index (skew_adjoint_mem_fiber h) i
variable (h3 : 3 < p)
include h3
theorem eq_of_congruent_coprime_levels (h : ∀ M, 0 < M → M.Coprime p → matrix_congruent_at_level (3 * M) a b) : a = b :=
  eq_of_all_level_congruences prod_vars_is_homogeneous h3 fun M l => conjugate_lattice_of_inclusion (Dvd.intro_left 3 rfl) (h M l.1 l.2.2)
theorem mem_level_three_decomposition (u : a ∈ exists_subgroup_matrix_decomposition D p 3) (u' : b * a ∈ exists_subgroup_matrix_decomposition D p 3) : b ∈ exists_subgroup_matrix_decomposition D p 3 := by
  simpa only [mul_assoc, mul_inv_of_mem_fiber h3 u.1, mul_one] using mul_mem_matrix_set u' (inv_mem_matrix_set h3 u)
theorem mul_right_cancel_of_mem_fiber (u : k ∈ fib_100 D p) (h : a * k = b * k) : a = b := by
  simpa only [mul_assoc, mul_inv_of_mem_fiber h3 u, mul_one] using congrArg (· * k⁻¹) h
theorem BoundedThetaHom.norm_kronecker_eq_mul (h : BoundedThetaHom y a y' a') (u : a ∈ exists_subgroup_matrix_decomposition D p 3) (u' : a' ∈ exists_subgroup_matrix_decomposition D p 3) : ∃ γ ∈ D.norm_kronecker_eq_mul 3, y' = arithmeticAction_1 γ y ∧ a' = skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * a := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  obtain ⟨γ, g, rfl⟩ := exists_witness_of_equiv_pullbacks h c three_pos (curve_point_vanishing_of_fiber_hypotheses h3) (mem_level_three_decomposition h3 u u')
  exact ⟨γ, g, matrix_action_eq_arithmetic_action γ y, rfl⟩
theorem local_pair_relation.mem_level_three_of_related (h : local_pair_relation e y a y' a') (u : a ∈ exists_subgroup_matrix_decomposition D p 3) : a' ∈ exists_subgroup_matrix_decomposition D p 3 := by
  have : a' * a⁻¹ ∈ SubspaceDivisorData D p := fun M m c => let ⟨γ, g, _, w⟩ := h M m c; ⟨γ, g, by
    simpa only [mul_assoc, mul_inv_of_mem_fiber h3 u.1, mul_one] using conjugate_period_lattice_of_intertwining (unit_condition_iff_cartier.1 u.2.2) (conjugate_lattice_of_inclusion (Dvd.intro_left 3 rfl) w)⟩
  simpa only [mul_assoc, inv_mul_of_mem_fiber h3 u.1, mul_one] using mul_mem_matrix_set (mem_third_level_of_subspace_divisor h3 this) u
theorem mem_matrix_subgroup_of_mutual_congruence (g : b ∈ fib_100 D p) (u : k ∈ exists_subgroup_matrix_decomposition D p 3) (u' : k' ∈ exists_subgroup_matrix_decomposition D p 3) (h : matrix_congruent_at_level 3 (b * k) k') (h' : matrix_congruent_at_level 1 (b⁻¹ * k') k) :
    b ∈ exists_subgroup_matrix_decomposition D p 3 := by
  have := conjugate_period_lattice_of_intertwining (unit_condition_iff_cartier.1 u.2.2) h
  have t := conjugate_period_lattice_of_intertwining (unit_condition_iff_cartier.1 u'.2.2) h'
  rw [mul_assoc, mul_inv_of_mem_fiber h3 u.1, mul_one] at this
  rw [mul_assoc, mul_inv_of_mem_fiber h3 u'.1, mul_one] at t
  exact ⟨g, conjugate_period_lattice_trans this (mul_mem_matrix_set u' (inv_mem_matrix_set h3 u)).2.1, conjugate_period_lattice_trans t (unit_condition_iff_cartier.2 fun _ => cartier_operator_and_inv (mul_mem_matrix_set u (inv_mem_matrix_set h3 u')))⟩
theorem local_pair_relation.exists_congruent_factor (h : local_pair_relation e y a y' a') (u : a ∈ exists_subgroup_matrix_decomposition D p 3) (h1 : BoundedThetaHom y (a * η) z k) (h2 : BoundedThetaHom y' (a' * η) z' k') (v : k ∈ exists_subgroup_matrix_decomposition D p 3)
    (v' : k' ∈ exists_subgroup_matrix_decomposition D p 3) : local_pair_relation e z k z' k' := fun M m c => by
  obtain ⟨d, α, c1, h1, rfl, rfl⟩ := h1
  obtain ⟨d', β, c2, h2, rfl, rfl⟩ := h2
  have := h1.1
  have := h2.1
  obtain ⟨γ, g, s, w⟩ := h (M * (d * d') ^ 2) (by positivity) (c.mul_left ((c1.mul_left c2).pow_left 2))
  have i : ∀ q : prime_matrix_type p, CartierOperator q ‖(d : ℚ_[q.1.1])‖⁻¹ η := fun q => by
    have := (unit_condition_iff_cartier.1 u.2.2 q).mul ((cartier_of_period_data (exists_left_inverse_pullback h1)).mul (cartier_operator_and_inv v) (by positivity) zero_le_one) zero_le_one (by positivity)
    rwa [one_mul, mul_one, ← mul_assoc (skew_adjoint_of_hermitian_contraction p _), pullback_factor_inv_mul h1, one_mul, ← mul_assoc, inv_mul_of_mem_fiber h3 u.1, one_mul] at this
  have hk := weighted_pullback_comp (weighted_pullback_comp h2 (exists_intertwining_congruence_element g)) (exists_left_inverse_pullback h1)
  have A : matrix_congruent_at_level (3 * M) (skew_adjoint_of_hermitian_contraction p (β * inv_height_bound_iff_mul_mem γ * α⁻¹) * (skew_adjoint_of_hermitian_contraction p α * (a * η))) (skew_adjoint_of_hermitian_contraction p β * (a' * η)) := by
    rw [local_matrix_map_mul, mul_assoc, ← mul_assoc (skew_adjoint_of_hermitian_contraction p α⁻¹), pullback_factor_inv_mul h1, one_mul, local_matrix_map_mul, mul_assoc, ← mul_assoc _ a]
    exact matrix_congruent_mul h2.1 h1.1 (fun _ => cartier_of_period_data h2) i (conjugate_lattice_of_inclusion ⟨d * d', by ring⟩ w)
  have B : matrix_congruent_at_level 1 ((skew_adjoint_of_hermitian_contraction p (β * inv_height_bound_iff_mul_mem γ * α⁻¹))⁻¹ * (skew_adjoint_of_hermitian_contraction p β * (a' * η))) (skew_adjoint_of_hermitian_contraction p α * (a * η)) := by
    rw [inv_skew_adjoint_eq hk, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (mul_inv_eq_one_of_weighted_pullback h1), matrix_mul_inv_and_inv_mul, local_matrix_map_mul, local_matrix_map_mul, mul_assoc, mul_assoc,
      ← mul_assoc (skew_adjoint_of_hermitian_contraction p β⁻¹), pullback_factor_inv_mul h2, one_mul, ← mul_assoc _ a']
    exact matrix_congruent_mul h1.1 h1.1 (fun _ => cartier_of_period_data h1) i (conjugate_lattice_of_inclusion ⟨3 * M * d' ^ 2, by ring⟩ (inv_transform_mul_transform_mul_cancel γ a ▸ valuation_relation_mul_left (fun _ => cartier_operator_of_transform γ⁻¹) (is_symm_congr w) :
      matrix_congruent_at_level (3 * (M * (d * d') ^ 2)) _ _))
  obtain ⟨γ', g', t⟩ := exists_witness_of_equiv_pullbacks hk ((c2.mul_left (Nat.coprime_one_left p)).mul_left c1) three_pos (curve_point_vanishing_of_fiber_hypotheses h3)
    (mem_matrix_subgroup_of_mutual_congruence h3 (skew_adjoint_mem_fiber hk) v v' (conjugate_lattice_of_inclusion (Dvd.intro M rfl) A) B)
  refine ⟨γ', g', ?_, t ▸ A⟩
  rw [← matrix_action_eq_arithmetic_action, ← t, ← action_iff_mul_action, mul_assoc, inv_mul_of_weighted_pullback h1, mul_one, action_iff_mul_action, matrix_action_eq_arithmetic_action]
  exact (e.weighted_monomial_mem.tower_1 M 0 c).2.2 d' c2 _ _ _ h2 (germ_bound_of_dvd ⟨M * d' ^ 2, by ring⟩ ⟨d ^ 2, by ring⟩ (by positivity) s)
theorem exists_local_pair (s : GermExpressionBound e.w C 3 0 y y') (u : a ∈ exists_subgroup_matrix_decomposition D p 3) : ∃ a', local_pair_relation e y a y' a' := by
  choose! γ g t using fun M (c : Nat.Coprime M p) => ((e.weighted_monomial_mem.tower_1 M 0 c).1 y y' s).1
  have k : ∀ M M', 0 < M' → M'.Coprime p → M ∣ M' → matrix_congruent_at_level (3 * M) (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem (γ M)) * a) (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem (γ M')) * a) := fun M M' m c l =>
    have c' := c.coprime_dvd_left l
    conjugate_period_lattice_of_intertwining (fun _ => cartier_operator_and_inv u) (inertia_action_of_finite_order e c' (g M c') (g M' c) (germ_expression_trans e c' (t M c')
      (germ_expression_bound_transport (germ_bound_of_dvd (Dvd.intro M rfl) (mul_dvd_mul_left 3 l) (by positivity) (t M' c)))))
  obtain ⟨a', h⟩ := uniform_bound_of_projective_generators prod_vars_is_homogeneous (fun M => skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem (γ M)) * a) fun M M' m c l => conjugate_lattice_of_inclusion (Dvd.intro_left 3 rfl) (k M M' m c l)
  exact ⟨a', fun M m c => have c' := (curve_point_vanishing_of_fiber_hypotheses h3).mul_left c
    ⟨γ M, g M c, t M c, conjugate_period_lattice_trans (k M _ (by positivity) c' (Dvd.intro_left 3 rfl)) (h (3 * M) (by positivity) c')⟩⟩
theorem power_series_evaluation_unique (l : 3 ∣ M) {c : AnalyticLocalSection e.w C e.s M} {x E E'} (h : c.power_series_evaluation_condition x y E) (h' : c.power_series_evaluation_condition x y E') : E = E' := by
  obtain ⟨γ, g, u, rfl⟩ := ((c.fr _ _ _ h).2.2 _ _).1 h'
  rw [← complex_matrix_eq_int_cast, modulus_inj (eq_of_congruent_coprime_levels h3 fun N _ c => inertia_action_of_finite_order e c (generated_le_of_subset l g) (one_mem _) (by
    rw [← u, one_matrix_action]; exact germ_expression_refl (integral_condition_of_series_eval h'))), factor_mul_inv, transform_single_one, Matrix.mul_one]
theorem local_section_correspondence (l : 3 ∣ M) (l' : 3 ∣ M') {c : AnalyticLocalSection e.w C e.s M} {c' : AnalyticLocalSection e.w C e.s M'} {φ g x E E'} (o : integral_matrix_polynomial_bound.Over c c' φ g α)
    (h : c.power_series_evaluation_condition x y E) (h' : c'.power_series_evaluation_condition (x.comp φ) (trdeg_of_independent_coordinate_polynomials α y) E') : Bou_100 e.w E (E' * intermediate_field_of_polynomial_hypotheses α) := by
  obtain ⟨F, F', u, u', w⟩ := o.2.2.2 x y E h
  rw [power_series_evaluation_unique h3 l u h, power_series_evaluation_unique h3 l' u' h', Nat.cast_one, one_smul] at w
  exact ⟨g.1.map x, g.isUnit.map x.mapMatrix, fun i j t => (congrArg x (o.2.1 i j t)).trans (map_zero x), w⟩
theorem bounded_correspondence_mul {c c' : AnalyticLocalSection e.w C e.s 3} (m : c ∈ e.𝒜 3) (m' : c' ∈ e.𝒜 3) {x x' E E'} (cd : d.Coprime p) (hk : WeightedPullbackData D D d α)
    (h : c.power_series_evaluation_condition x y E) (h' : c'.power_series_evaluation_condition x' (trdeg_of_independent_coordinate_polynomials α y) E') : Bou_100 e.w E (E' * intermediate_field_of_polynomial_hypotheses α) := by
  have X := mem_domain_of_admissible (integral_condition_of_series_eval h)
  have o := Nat.coprime_one_left p
  have l : 3 ∣ 3 * 1 * d ^ 2 := ⟨d ^ 2, by ring⟩
  have t := trace_one_ne_zero_of_finite_extension y
  obtain ⟨a, map_tensor_action_1, ξ, φ, g, ⟨F, u⟩, rfl, w⟩ := e.integral_matrix_bound_data.exists_pullback_evaluation 1 d α y c' m' x' E' o cd hk X h'
  obtain ⟨b, combine_algebra_blocks, coordinate_values, φ', g', ⟨F', u'⟩, rfl, w'⟩ := e.integral_matrix_bound_data.exists_pullback_evaluation 1 d 1 y c m x E o cd (weighted_pullback_self hk.1) X (t.symm ▸ h)
  obtain ⟨f, -, ψ, ψ', j, j', ζ, v, v', rfl, rfl, F'', u''⟩ := e.integral_matrix_bound_data.meet _ a map_tensor_action_1 b combine_algebra_blocks ξ coordinate_values y F F' u u'
  have A := local_section_correspondence h3 l l v u'' (t.symm ▸ u)
  have B := local_section_correspondence h3 l l v' u'' (t.symm ▸ u')
  have B' := local_section_correspondence h3 l dvd_rfl w' u' (t.symm ▸ h)
  rw [transform_single_one, Matrix.mul_one] at A B B'
  exact ((B.bounded_correspondence_of_common_source A).bounded_correspondence_of_common_source B').bounded_correspondence_of_common_source (local_section_correspondence h3 l dvd_rfl w u h')

end finite_scale_index.RankedValueSpace.A
