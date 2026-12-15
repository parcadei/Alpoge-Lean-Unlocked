import P.ExistsBoundedEliminantOfInvariantFamil_M17148
import P.AevalPreservesCongruence_M95820

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.B
open Matrix IsHypersurfacePresentation K
open multivariate_polynomial_analytic_hypothesis (Ari_100 pairing_condition_of_abs_det_le)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open SiegelGeometry (HomogeneousEliminationData)
variable {D : IsHypersurfacePresentation} {p d M N m : ℕ} {a b k t t' κ γ η : transform_compatible D.n (EventuallyRingHom p)} {q : prime_matrix_type p}

theorem exists_rat_approx_aeval_of_unit_deriv (h : m ≠ 0) : ∀ x : EventuallyRingHom p, (∀ q, ‖x q‖ ≤ 1) → ∃ z : ℤ, ∀ q : prime_matrix_type p, ‖(z : ℚ_[q.1.1]) - x q‖ ≤ ‖(m : ℚ_[q.1.1])‖ := by
  have i : ∀ (z : ℤ) (x : EventuallyRingHom p) (q : prime_matrix_type p), ‖x q‖ ≤ 1 → ‖(z : ℚ_[q.1.1]) - x q‖ ≤ 1 := fun z x q h => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_intCast_le_one _ _) ((norm_neg _).trans_le h))
  induction m using induction_on_primes with
  | zero => exact (h rfl).elim
  | one => exact fun x h => ⟨0, fun q => (i 0 x q (h q)).trans_eq (by rw [Nat.cast_one, norm_one])⟩
  | prime_mul l m hl ih =>
    intro x hx
    have o := fun q : prime_matrix_type p => padic_norm_nat_cast_pos q (Nat.pos_of_ne_zero (right_ne_zero_of_mul h))
    obtain ⟨z, hz⟩ := ih (right_ne_zero_of_mul h) x hx
    obtain ⟨y, hy, mixed_anticommutator_eq_scaled_delta⟩ : ∃ y : EventuallyRingHom p, (∀ q, x q = z + m * y q) ∧ ∀ q, ‖y q‖ ≤ 1 := ⟨fun q => (x q - z) / m, fun q => by
      rw [mul_div_cancel₀ _ (norm_pos_iff.1 (o q)), add_sub_cancel], fun q => by
      rw [norm_div, div_le_one (o q), norm_sub_rev]; exact hz q⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℤ, ∀ q : prime_matrix_type p, q.1.1 = l → ‖(z' : ℚ_[q.1.1]) - y q‖ ≤ ‖(l : ℚ_[q.1.1])‖ := by
      by_cases c : ∃ q : prime_matrix_type p, q.1.1 = l
      · obtain ⟨q, rfl⟩ := c
        obtain ⟨z', e⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨y q, mixed_anticommutator_eq_scaled_delta q⟩ : ℤ_[q.1.1]) (padic_norm_nat_cast_pos q hl.pos)
        refine ⟨z', fun q' c => ?_⟩
        obtain rfl : q' = q := Subtype.ext (Subtype.ext c)
        exact ((dist_eq_norm' _ _).symm.trans_lt e).le
      · exact ⟨0, fun q e => (c ⟨q, e⟩).elim⟩
    refine ⟨z + m * z', fun q => ?_⟩
    rw [hy, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_add_left_eq_sub, ← mul_sub, Nat.cast_mul, norm_mul, norm_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases c : q.1.1 = l
    exacts [hz' q c, (i z' y q (mixed_anticommutator_eq_scaled_delta q)).trans_eq (valuation_eq_uniformizer_pow_2 hl ⟨q.1, c⟩).symm]
theorem subgroup_mem_of_dvd (h : M ∣ N) (u : k ∈ exists_subgroup_matrix_decomposition D p N) : k ∈ exists_subgroup_matrix_decomposition D p M := ⟨u.1, valuation_condition_iff_cartier_1.2 fun q => (valuation_condition_iff_cartier_1.1 u.2.1 q).mono (padic_norm_le_of_dvd q h), u.2.2⟩
theorem conjugate_pow_3 (h : a * a⁻¹ = 1) (j : ℕ) : (a⁻¹ * γ * a) ^ j = a⁻¹ * γ ^ j * a := (map_pow (exists_alg_equiv_of_fixed_values (mul_eq_one_comm.1 h) h) γ j).symm
theorem level_conjugate_pow (h : matrix_level_condition 1 (a⁻¹ * γ * a)) (j : ℕ) : matrix_level_condition 1 (a⁻¹ * γ ^ j * a) := by
  obtain ⟨o, u, h1, h2⟩ := h
  rw [← conjugate_pow_3 (mul_nonsing_inv _ (isUnit_of_mul_isUnit_right (det_mul (a⁻¹ * γ) a ▸ (isUnit_iff_isUnit_det _).1 u))), matrix_level_condition,
    ← Matrix.inv_pow']
  simp only [Nat.cast_one, one_smul, unit_condition_iff_cartier] at h1 h2 ⊢
  exact ⟨o, u.pow j, fun q => (h1 q).pow j, fun q => (h2 q).pow j⟩

variable [Fact p.Prime]
variable (D p) in
theorem exists_multiple_of_eigenvalue_mem (h : m ≠ 0) : ∃ cl : transform_compatible D.n (EventuallyRingHom p) → transform_compatible D.n (ZMod m), ∀ a b, matrix_congruent_at_level 1 a 0 → matrix_congruent_at_level 1 b 0 → cl a = cl b → matrix_congruent_at_level m a b := by
  choose! z hz using exists_rat_approx_aeval_of_unit_deriv (p := p) h
  have k : ∀ a : transform_compatible D.n (EventuallyRingHom p), matrix_congruent_at_level 1 a 0 → matrix_congruent_at_level m (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le (a.map z))) a := fun a u i j q =>
    (congrArg (fun x => ‖x - a i j q‖) (Rat.cast_intCast _)).trans_le (hz _ (fun q => unit_condition_iff_cartier.1 u q i j) q)
  exact ⟨fun a => (a.map z).map Int.cast, fun a b u v e => valuation_condition_iff_cartier_1.2 fun q => ((valuation_condition_iff_cartier_1.1 (k a u) q).symm.trans (valuation_condition_iff_cartier_1.1 (hermitian_contraction_identity prod_vars_is_homogeneous
    fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j).symm) q)).trans (valuation_condition_iff_cartier_1.1 (k b v) q)⟩
theorem pow_mem_matrix_subgroup (h : k ∈ exists_subgroup_matrix_decomposition D p M) (j : ℕ) : k ^ j ∈ exists_subgroup_matrix_decomposition D p M := by
  induction j with
  | zero => rw [pow_zero]; exact one_mem_matrix_set
  | succ j ih => rw [pow_succ]; exact mul_mem_matrix_set ih h

variable {C : D.LevelIndexedCoordinateFamily} {e : RationalMatrixAlgebraConditions D C p} {P Q T P' Q' : WittCoordinateLift e}
def witt_lift_relation (P Q : WittCoordinateLift e) : Prop := ∃ d α, Nat.Coprime d p ∧ WeightedPullbackData D D d α ∧ Q.y = trdeg_of_independent_coordinate_polynomials α P.y ∧ Q.a = skew_adjoint_of_hermitian_contraction p α * P.a
theorem eq' (h : Eq P Q) : witt_lift_relation P Q := let ⟨d, c, α, a, b, f, _⟩ := h; ⟨d, α, c, a, b, f⟩
theorem witt_lift_of_coordinates_eq (h : Q.y = P.y) (h' : Q.a = P.a) : witt_lift_relation P Q :=
  ⟨1, 1, Nat.coprime_one_left p, orbit_approximation_even_scale, h.trans (trace_one_ne_zero_of_finite_extension _).symm, by rw [endpoint_order_one, one_mul, h']⟩
theorem witt_lift_relation.symm (h : witt_lift_relation P Q) : witt_lift_relation Q P := let ⟨d, _, c, a, b, f⟩ := h
  ⟨d, _, c, exists_left_inverse_pullback a, by rw [b, ← action_iff_mul_action, inv_mul_of_weighted_pullback a, trace_one_ne_zero_of_finite_extension], by rw [f, ← mul_assoc, pullback_factor_inv_mul a, one_mul]⟩
theorem witt_lift_relation.trans (h : witt_lift_relation P Q) (h' : witt_lift_relation Q T) : witt_lift_relation P T := let ⟨_, _, c, a, b, f⟩ := h; let ⟨_, _, c', a', b', f'⟩ := h'
  ⟨_, _, c'.mul_left c, weighted_pullback_comp a' a, by rw [b', b, action_iff_mul_action], by rw [f', f, local_matrix_map_mul, mul_assoc]⟩
theorem witt_lift_relation.exists_congruent_factor (h : witt_lift_relation P Q) (η) : witt_lift_relation (P.exists_congruent_factor η) (Q.exists_congruent_factor η) := let ⟨d, α, c, a, b, f⟩ := h
  ⟨d, α, c, a, b, (congrArg (· * η) f).trans (mul_assoc _ _ _)⟩
theorem witt_lift_relation.eq (h : witt_lift_relation P Q) : ∃ E, Eq P ⟨Q.y, Q.a, E⟩ := let ⟨d, α, c, a, b, f⟩ := h
  ⟨P.E * intermediate_field_of_polynomial_hypotheses α⁻¹, d, c, α, a, b, f, by rw [Matrix.mul_assoc, ← matrix_lift_mul_2, inv_mul_of_weighted_pullback a, transform_single_one, Matrix.mul_one]⟩
theorem witt_lift_relation.projective_chart_valuation_estimate (h : witt_lift_relation P Q) (o : P.AffineRelationSystem) : Q.AffineRelationSystem := let ⟨_, _, _, a, b, f⟩ := h
  ⟨by rw [b]; exact e.norm_sq_mul_pow_le_sum_of_squares _ _ _ a o.1, by rw [f]; exact mul_mem_fiber_index (skew_adjoint_mem_fiber a) o.2⟩
theorem witt_lift_of_level_action {δ : matrix_transformation_group D.n} (g : δ ∈ D.norm_kronecker_eq_mul 3) (h : Q.y = arithmeticAction_1 δ P.y) (h' : Q.a = skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem δ) * P.a) : witt_lift_relation P Q :=
  ⟨1, _, Nat.coprime_one_left p, exists_intertwining_congruence_element g, h.trans (matrix_action_eq_arithmetic_action _ _).symm, h'⟩
theorem residue_map_eq_of_prime (h : witt_lift_relation P P') (h' : witt_lift_relation Q Q') (r : CompatibleValuationFamily P' Q') : CompatibleValuationFamily P Q :=
  let ⟨_, _, a, b, c⟩ := r; let ⟨_, a'⟩ := (h.trans (eq' a)).eq; let ⟨_, b'⟩ := (h'.trans (eq' b)).eq
  ⟨_, _, a', b', c⟩
theorem affine_relations_of_valuations (r : CompatibleValuationFamily P Q) : P.AffineRelationSystem := by
  obtain ⟨P', Q', a, -, c, h⟩ := r
  obtain ⟨δ, g, ⟨i, s, -⟩, -⟩ := h 1 one_pos (Nat.coprime_one_left p)
  exact ((eq' a).trans (witt_lift_of_level_action (Q := ⟨_, _, P.E⟩) g rfl rfl)).symm.projective_chart_valuation_estimate ⟨⟨i, s⟩, mul_mem_fiber_index (skew_adjoint_mem_fiber (exists_intertwining_congruence_element g)) c.1⟩
theorem point_mem_of_affine_relations (o : P.AffineRelationSystem) : P.y ∈ D.X := let ⟨_, c⟩ := o.1; c.1
theorem witt_lift_action_mul (P : WittCoordinateLift e) (a b) : (P.exists_congruent_factor a).exists_congruent_factor b = P.exists_congruent_factor (a * b) := congrArg (WittCoordinateLift.mk P.y · P.E) (mul_assoc _ _ _)
theorem witt_lift_one_apply (P : WittCoordinateLift e) : P.exists_congruent_factor 1 = P := congrArg (WittCoordinateLift.mk P.y · P.E) (mul_one _)
theorem tangent_minor_cross_identity {κ : Type} {x x' : κ → ℂ} (h : HomogeneousEliminationData x x') (j i) : x' j / x' i = x j / x i :=
  let ⟨_, z, e⟩ := h; e ▸ mul_div_mul_left _ _ z
theorem germ_expression_bound {δ δ' : matrix_transformation_group D.n} (g : δ ∈ D.norm_kronecker_eq_mul 3) (g' : δ' ∈ D.norm_kronecker_eq_mul 3) {y y'} (m : y ∈ D.X) (m' : y' ∈ D.X)
    (h : integral_matrix_polynomial_bound.GermExpressionBound e.w C 3 0 (arithmeticAction_1 δ y) (arithmeticAction_1 δ' y')) : integral_matrix_polynomial_bound.GermExpressionBound e.w C 3 0 y y' := by
  have k : ∀ δ ∈ D.norm_kronecker_eq_mul 3, ∀ y ∈ D.X, ∀ i, integral_matrix_polynomial_bound.ScaledLaurentMonomialData e.w C i (arithmeticAction_1 δ y) → integral_matrix_polynomial_bound.ScaledLaurentMonomialData e.w C i y ∧
      ∀ j, C.θ 3 (arithmeticAction_1 δ y) j / C.θ 3 (arithmeticAction_1 δ y) i = C.θ 3 y j / C.θ 3 y i := fun δ g y m i ⟨a, b, c, f⟩ => by
    have r := fun j => tangent_minor_cross_identity (((C.base 3 three_pos dvd_rfl).1.sep y m _ a).2 ⟨δ, g, rfl⟩) j i
    simp only [r] at c f
    exact ⟨⟨m, fun z => one_ne_zero ((div_self b).symm.trans ((r i).trans (by rw [z, zero_div]))), c, f⟩, r⟩
  obtain ⟨i, a, b, c⟩ := (e.weighted_monomial_mem.red _ _).1 h
  simp only [(k δ g y m i a).2, (k δ' g' y' m' i b).2] at c
  exact (e.weighted_monomial_mem.red _ _).2 ⟨i, (k δ g y m i a).1, (k δ' g' y' m' i b).1, c⟩
def DifferentialGeneratingSystem (P P' : WittCoordinateLift e) : Prop := ∃ u u', C.GaloisLevelCompatibility e.v.σ P.y P'.y u ∧ TwoPointTestFunction u u' ∧ P'.a = u' * P.a
theorem DifferentialGeneratingSystem.exists_congruent_factor (h : DifferentialGeneratingSystem P P') (η) : DifferentialGeneratingSystem (P.exists_congruent_factor η) (P'.exists_congruent_factor η) := let ⟨u, u', a, b, c⟩ := h
  ⟨u, u', a, b, (congrArg (· * η) c).trans (mul_assoc _ _ _)⟩
theorem frame_reciprocal_identity {V : ValuationSubring ℂ} (x y : V) : IsLocalRing.residue V x = IsLocalRing.residue V y ↔ V.valuation (x - y : ℂ) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]; rfl
omit [Fact p.Prime] in
theorem residue_frobenius_iterate (e : Loc p) (x : e.w.V) (j : ℕ) : ∃ m : (e.v.σ ^ j) x ∈ e.w.V,
    IsLocalRing.residue _ (⟨_, m⟩ : e.w.V) = IsLocalRing.residue _ x ^ p ^ j := by
  induction j with
  | zero => exact ⟨x.2, (pow_one _).symm⟩
  | succ j ih =>
    obtain ⟨m, h⟩ := ih
    rw [pow_succ', pow_succ p, pow_mul, ← h, ← map_pow]
    exact ⟨(e.valuation_le_pow_of_mem_pow _).2 ((e.v.fr _).1.trans_le ((e.valuation_le_pow_of_mem_pow _).1 m)), (frame_reciprocal_identity _ _).2 (ranked_height_criterion e _ m)⟩

variable (h3 : 3 < p)
include h3
theorem mem_matrix_subgroup_of_mutual_congruence (u : a ∈ exists_subgroup_matrix_decomposition D p 1) (v : b ∈ exists_subgroup_matrix_decomposition D p 1) (h : matrix_congruent_at_level m a b) : a * b⁻¹ ∈ exists_subgroup_matrix_decomposition D p m :=
  have w := mul_mem_matrix_set u (inv_mem_matrix_set h3 v)
  ⟨w.1, valuation_condition_iff_cartier_1.2 fun q => by
    rw [← mul_inv_of_mem_fiber h3 v.1, ← sub_mul, ← mul_one ‖_‖]; exact (valuation_condition_iff_cartier_1.1 h q).mul (unit_condition_iff_cartier.1 v.2.2 q) (norm_nonneg _) one_pos.le, w.2.2⟩
theorem congruent_translate_mem_subgroup (u : t ∈ fib_100 D p) (u' : t' ∈ fib_100 D p) (h : matrix_level_condition N t) (h' : matrix_level_condition N t') (c : matrix_congruent_at_level (3 * N ^ 2) ((N : EventuallyRingHom p) • t) ((N : EventuallyRingHom p) • t'))
    (v : κ ∈ exists_subgroup_matrix_decomposition D p (3 * N ^ 2)) : t * κ * t'⁻¹ ∈ exists_subgroup_matrix_decomposition D p 3 := by
  have k : ∀ t t' κ : transform_compatible D.n (EventuallyRingHom p), t' ∈ fib_100 D p → matrix_level_condition N t → matrix_level_condition N t' → κ ∈ exists_subgroup_matrix_decomposition D p (3 * N ^ 2) → ∀ q : prime_matrix_type p,
      CartierOperator q ‖((3 * N ^ 2 : ℕ) : ℚ_[q.1.1])‖ ((N : EventuallyRingHom p) • t - (N : EventuallyRingHom p) • t') → CartierOperator q ‖((3 : ℕ) : ℚ_[q.1.1])‖ (t * κ * t'⁻¹ - 1) := by
    intro t t' κ u' h h' v q c
    have o := padic_norm_nat_cast_pos q h.1
    have c' : CartierOperator q (‖(N : ℚ_[q.1.1])‖⁻¹ * ‖((3 * N ^ 2 : ℕ) : ℚ_[q.1.1])‖) (t - t') := fun i j => by
      rw [le_inv_mul_iff₀ o, ← norm_mul]
      rw [← smul_sub] at c
      exact c i j
    have := ((((ideal_point_iff_norm_bounds h.1).1 h.2.2.1 q).mul (valuation_condition_iff_cartier_1.1 v.2.1 q) (by positivity) (norm_nonneg _)).add c').mul
      ((ideal_point_iff_norm_bounds h.1).1 h'.2.2.2 q) (by positivity) (by positivity)
    rw [mul_sub, mul_one, sub_add_sub_cancel, sub_mul, mul_inv_of_mem_fiber h3 u'] at this
    exact this.mono (le_of_eq (by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; field_simp))
  refine ⟨mul_mem_fiber_index (mul_mem_fiber_index u v.1) (fiber_mul_inv_and_mem h3 u').2, valuation_condition_iff_cartier_1.2 fun q => k _ _ _ u' h h' v q (valuation_condition_iff_cartier_1.1 c q), unit_condition_iff_cartier.2 fun q => ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (mul_inv_of_mem_fiber h3 u'), ← mul_assoc]
  exact (k _ _ _ u h' h (inv_mem_matrix_set h3 v) q (valuation_condition_iff_cartier_1.1 c q).symm).cartier_of_sub (padic_inv_norm_le_of_dvd q 3) one_out_action_eq_self
theorem factorial_pow_mem_congruence (g : γ ∈ fib_100 D p) (h : ∀ j, matrix_level_condition N (γ ^ j)) : γ ^ ((3 * N ^ 2) ^ (D.n * D.n)).factorial ∈ exists_subgroup_matrix_decomposition D p 3 := by
  haveI : NeZero (3 * N ^ 2) := ⟨(mul_pos three_pos (pow_pos (h 0).1 2)).ne'⟩
  obtain ⟨cl, hc⟩ := exists_multiple_of_eigenvalue_mem D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, n, c⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin ((3 * N ^ 2) ^ (D.n * D.n) + 1) =>
    cl ((N : EventuallyRingHom p) • γ ^ i.1)) (by simp [Matrix, pow_mul])
  generalize (3 * N ^ 2) ^ (D.n * D.n) = K at i j n c
  wlog l : j < i generalizing i j
  · exact this j i n.symm c.symm (n.lt_or_gt.resolve_right l)
  obtain ⟨s, hs⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.2))
  have := congruent_translate_mem_subgroup h3 (pow_mem_fiber_index g _) (pow_mem_fiber_index g _) (h _) (h _) (hc _ _ (h _).2.2.1 (h _).2.2.1 c) one_mem_matrix_set
  rw [mul_one, ← pow_sub_mul_pow γ (le_of_lt l : j.1 ≤ i.1), mul_assoc, mul_inv_of_mem_fiber h3 (pow_mem_fiber_index g _), mul_one] at this
  rw [hs, pow_mul]
  exact pow_mem_matrix_subgroup this s
theorem level_orbit_representative_exists (h : witt_lift_relation P Q) (u : P.a ∈ exists_subgroup_matrix_decomposition D p 3) (v : Q.a ∈ exists_subgroup_matrix_decomposition D p 3) : ∃ δ ∈ D.norm_kronecker_eq_mul 3, Q.y = arithmeticAction_1 δ P.y := by
  obtain ⟨d, α, c, a, b, f⟩ := h
  have := mul_mem_matrix_set v (inv_mem_matrix_set h3 u)
  rw [f, mul_assoc, mul_inv_of_mem_fiber h3 u.1, mul_one] at this
  obtain ⟨δ, g, rfl⟩ := exists_witness_of_equiv_pullbacks a c three_pos (curve_point_vanishing_of_fiber_hypotheses h3) this
  exact ⟨δ, g, b.trans (matrix_action_eq_arithmetic_action _ _)⟩
theorem exists_uniform_reduced_period_bound (r : CompatibleValuationFamily P Q) (u : P.a ∈ exists_subgroup_matrix_decomposition D p 3) (v : Q.a ∈ exists_subgroup_matrix_decomposition D p 3) (m : Q.y ∈ D.X) : integral_matrix_polynomial_bound.GermExpressionBound e.w C 3 0 P.y Q.y := by
  have o := point_mem_of_affine_relations (affine_relations_of_valuations r)
  obtain ⟨P', Q', a, b, c, h⟩ := r
  have := mul_mem_matrix_set (mem_third_level_of_subspace_divisor h3 (k := Q'.a * P'.a⁻¹) fun M m l => (h M m l).imp fun δ g => ⟨g.1, valuation_condition_iff_cartier_1.2 fun q => by
    have := ((valuation_condition_iff_cartier_1.1 g.2.2 q).mono (padic_norm_le_of_dvd q (dvd_mul_left M 3))).mul (unit_condition_iff_cartier.1 c.2.2 q) (norm_nonneg _) one_pos.le
    rwa [mul_one, sub_mul, mul_assoc, mul_inv_of_mem_fiber h3 c.1, mul_one] at this⟩) c
  rw [mul_assoc, inv_mul_of_mem_fiber h3 c.1, mul_one] at this
  obtain ⟨δ, g, s, -⟩ := h 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨δ₁, g₁, e₁⟩ := level_orbit_representative_exists h3 (eq' a) u c
  obtain ⟨δ₂, g₂, e₂⟩ := level_orbit_representative_exists h3 (eq' b) v this
  rw [e₁, e₂, ← matrix_action_eq_arithmetic_action, ← matrix_action_eq_arithmetic_action δ₁, ← action_iff_mul_action, ← matrix_cast_mul_1, matrix_action_eq_arithmetic_action] at s
  exact germ_expression_bound (mul_mem g g₁) g₂ o m s
theorem exists_level_three_elimination (o : P.AffineRelationSystem) : ∃ P', DifferentialGeneratingSystem P P' ∧ (P.a ∈ exists_subgroup_matrix_decomposition D p 3 → P'.a ∈ exists_subgroup_matrix_decomposition D p 3) ∧ HomogeneousEliminationData (fun i => e.v.σ (C.θ 3 P.y i)) (C.θ 3 P'.y) :=
  let ⟨y, u, m, c⟩ := theta_homogeneous_elimination e (point_mem_of_affine_relations o); let ⟨u', a, b⟩ := exists_subgroup_test_function h3 e m
  ⟨⟨y, u' * P.a, P.E⟩, ⟨u, u', m, b, rfl⟩, mul_mem_matrix_set a, c⟩
theorem lift_relation_of_common_system (h : DifferentialGeneratingSystem P P') (h' : DifferentialGeneratingSystem P Q') : witt_lift_relation P' Q' := by
  obtain ⟨u, u', a, b, c⟩ := h
  obtain ⟨v, v', a', b', c'⟩ := h'
  obtain ⟨δ, g, e1, e2⟩ := (fib_100.local_matrix_mul_vec_mem D (fib_100.graded_matrix_ring C) _ _ _ _ a).2.1 1 (one_mem _) _ v (by
    rw [← matrix_action_eq_arithmetic_action, show inv_height_bound_iff_mul_mem (1 : matrix_transformation_group D.n) = 1 from L.matrix_lift_one, trace_one_ne_zero_of_finite_extension]; exact a')
  refine witt_lift_of_level_action g e1 (c'.trans (by
    rw [c, ← mul_assoc]
    refine congrArg (· * _) (eq_of_all_level_congruences prod_vars_is_homogeneous h3 fun M l => valuation_condition_iff_cartier_1.2 fun q => ?_)
    have := valuation_condition_iff_cartier_1.1 (hermitian_contraction_identity prod_vars_is_homogeneous (e2 M l.1)) q
    rw [Units.val_one, mul_one, coordinate_map_mul_vec, local_matrix_map_mul] at this
    exact ((valuation_condition_iff_cartier_1.1 (b' M l.1 l.2.2) q).symm.trans this).trans ((cartier_sub_self (norm_nonneg _)).coeff_mul_sub_extremes_mem (valuation_condition_iff_cartier_1.1 (b M l.1 l.2.2) q)
      (norm_nonneg _) (cartier_operator_of_integer_matrix _) b.int)))

end finite_scale_index.RankedValueSpace.B
