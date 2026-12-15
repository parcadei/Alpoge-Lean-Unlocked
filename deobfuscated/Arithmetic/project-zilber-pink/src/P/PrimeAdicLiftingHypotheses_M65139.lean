import P.DifferentialGeneratingSystem_M87528

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.B
open Matrix IsHypersurfacePresentation K
open multivariate_polynomial_analytic_hypothesis (Ari_100 pairing_condition_of_abs_det_le)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open SiegelGeometry (HomogeneousEliminationData)
variable {D : IsHypersurfacePresentation} {p N : ℕ} {a b t t' κ γ : transform_compatible D.n (EventuallyRingHom p)} [Fact p.Prime] {C : D.LevelIndexedCoordinateFamily}

structure PrimeAdicLiftingHypotheses (e : RationalMatrixAlgebraConditions D C p) : Prop where
  h3 : 3 < p
  refl : ∀ {P : WittCoordinateLift e}, P.AffineRelationSystem → CompatibleValuationFamily P P
  pt : ∀ {P : WittCoordinateLift e}, P.AffineRelationSystem → ∃ E c x, EtaleSolution (⟨P.y, P.a, E⟩ : WittCoordinateLift e) c x 1
  free : ∀ {P : WittCoordinateLift e}, P.AffineRelationSystem → ∀ k ∈ exists_subgroup_matrix_decomposition D p 3, CompatibleValuationFamily P (P.exists_congruent_factor k) → k = 1
  symm : ∀ {P Q : WittCoordinateLift e}, CompatibleValuationFamily P Q → CompatibleValuationFamily Q P
  trans : ∀ {P Q T : WittCoordinateLift e}, CompatibleValuationFamily P Q → CompatibleValuationFamily Q T → CompatibleValuationFamily P T
  hk : ∀ {P Q : WittCoordinateLift e} {η}, η ∈ fib_100 D p → CompatibleValuationFamily P Q → CompatibleValuationFamily (P.exists_congruent_factor η) (Q.exists_congruent_factor η)
  mab_100 : ∀ {P : WittCoordinateLift e} {c x h}, EtaleSolution P c x h → ∀ x', (∀ f, e.v.ν (x' f - x f).1 < 1) → ∀ h', ∃ Q, CompatibleValuationFamily P Q ∧ EtaleSolution Q c x' h'
  exists_alg_equiv_of_fixed_values : ∀ {P : WittCoordinateLift e} {c x h}, EtaleSolution P c x h → ∃ P', RationalAndLocalMatrixData e.v.σ P P'
  matrix_conj_alg_hom : ∀ {P P' Q Q' : WittCoordinateLift e}, RationalAndLocalMatrixData e.v.σ P P' → RationalAndLocalMatrixData e.v.σ Q Q' → CompatibleValuationFamily P Q → CompatibleValuationFamily P' Q'
variable {e : RationalMatrixAlgebraConditions D C p} {P Q P' Q' : WittCoordinateLift e}
def witt_lift_matrix_condition (P : WittCoordinateLift e) (γ : transform_compatible D.n (EventuallyRingHom p)) : Prop := ∀ P', DifferentialGeneratingSystem P P' → CompatibleValuationFamily P' (P.exists_congruent_factor γ)
theorem cusp_norm_bounds : witt_lift_relation P P := witt_lift_of_coordinates_eq rfl rfl
namespace PrimeAdicLiftingHypotheses
variable (k : PrimeAdicLiftingHypotheses e)
include k

theorem compatible_valuation_of_generators (r : CompatibleValuationFamily P Q) (h : DifferentialGeneratingSystem P P') (h' : DifferentialGeneratingSystem Q Q') : CompatibleValuationFamily P' Q' := by
  have l : ∀ P P' : WittCoordinateLift e, P.AffineRelationSystem → DifferentialGeneratingSystem P P' → ∃ P₀ P₁, witt_lift_relation P₀ P ∧ RationalAndLocalMatrixData e.v.σ P₀ P₁ ∧ witt_lift_relation P' P₁ := fun P P' o h => by
    obtain ⟨E, c, x, a⟩ := k.pt o
    obtain ⟨P₁, c⟩ := k.exists_alg_equiv_of_fixed_values a
    obtain ⟨_, _, _, _, -, -, -, y, u, u', E', m, l, q⟩ := id c
    exact ⟨⟨P.y, P.a, E⟩, _, witt_lift_of_coordinates_eq rfl rfl, c, (lift_relation_of_common_system k.h3 h (Q' := ⟨y, u' * P.a, E'⟩) ⟨u, u', m, l, rfl⟩).trans (eq' q)⟩
  obtain ⟨_, _, a1, a2, a3⟩ := l _ _ (affine_relations_of_valuations r) h
  obtain ⟨_, _, evr_100, blm_100, def_100⟩ := l _ _ (affine_relations_of_valuations (k.symm r)) h'
  exact residue_map_eq_of_prime a3 def_100 (k.matrix_conj_alg_hom a2 blm_100 (residue_map_eq_of_prime a1 evr_100 r))

theorem exists_compatible_congruent_factor (u : P.a ∈ exists_subgroup_matrix_decomposition D p 3) (v : Q.a ∈ exists_subgroup_matrix_decomposition D p 3) (s : integral_matrix_polynomial_bound.GermExpressionBound e.w C 3 0 P.y Q.y) : ∃ κ ∈ exists_subgroup_matrix_decomposition D p 3, CompatibleValuationFamily P (Q.exists_congruent_factor κ) := by
  have o : integral_matrix_polynomial_bound.admissible_real_coordinates e.w C P.y := s.imp fun _ h => h.1
  obtain ⟨c, m, x, E, on⟩ : ∃ c ∈ e.𝒜 3, ∃ x E, c.power_series_evaluation_condition x P.y E := e.integral_matrix_bound_data.cover 1 _ (Nat.coprime_one_left p) o
  obtain ⟨x', ⟨E', finset_condition_4⟩, d⟩ := ((c.scaled_ball_mean_le_integral x _ E on _).1 s).exists
  obtain ⟨Q₁, r, -, -, Q₂, bracket_quadratic_form_le, definable_formula_exists_arrays, E₀, eva_104, -⟩ := k.mab_100 (P := ⟨P.y, P.a, E⟩) (h := 1) ⟨m, ⟨o, u.1⟩, ⟨P.y, P.a, E⟩,
    ⟨1, Nat.coprime_one_left p, 1, orbit_approximation_even_scale, (trace_one_ne_zero_of_finite_extension _).symm, by rw [endpoint_order_one, one_mul], by rw [transform_single_one, Matrix.mul_one]⟩, u, E, on,
    (Matrix.one_mul E).symm⟩ x' (fun f => (comap_valuation_lt_one_iff e.toLoc _).2 ((Valuation.map_sub_swap _ _ _).trans_lt (d f))) 1
  obtain ⟨δ, g, e1, -⟩ := ((c.fr x' _ E' finset_condition_4).2.2 _ _).1 eva_104
  have w := mul_mem_matrix_set (mem_third_level_of_subspace_divisor k.h3 (adjoint_mem_divisor_data g)) v
  refine ⟨_, mul_mem_matrix_set (inv_mem_matrix_set k.h3 w) definable_formula_exists_arrays, residue_map_eq_of_prime (P' := ⟨P.y, P.a, E⟩) (witt_lift_of_coordinates_eq rfl rfl) ((witt_lift_of_level_action (P := Q.exists_congruent_factor _) g e1 ?_).trans (eq' bracket_quadratic_form_le).symm) r⟩
  show _ = _ * (_ * _)
  rw [← mul_assoc, ← mul_assoc, mul_inv_of_mem_fiber k.h3 w.1, one_mul]

theorem iterated_finite_family_bound (o : P.AffineRelationSystem) (u : P.a ∈ exists_subgroup_matrix_decomposition D p 3) (g : γ ∈ fib_100 D p) (z : witt_lift_matrix_condition P γ) (j : ℕ) : ∃ Q : WittCoordinateLift e, Q.a ∈ exists_subgroup_matrix_decomposition D p 3 ∧
    CompatibleValuationFamily Q (P.exists_congruent_factor (γ ^ j)) ∧ HomogeneousEliminationData (fun i => (e.v.σ ^ j) (C.θ 3 P.y i)) (C.θ 3 Q.y) := by
  induction j with
  | zero => exact ⟨P, u, by rw [pow_zero, witt_lift_one_apply]; exact k.refl o, 1, one_ne_zero, (one_smul _ _).symm⟩
  | succ j ih =>
    obtain ⟨Q, a, b, s, s0, c⟩ := ih
    obtain ⟨P', f, -⟩ := exists_level_three_elimination k.h3 o
    obtain ⟨Q', f', a', s', s1, c'⟩ := exists_level_three_elimination k.h3 (affine_relations_of_valuations b)
    refine ⟨Q', a' a, ?_, s' * e.v.σ s, mul_ne_zero s1 ((map_ne_zero _).2 s0), funext fun i => ?_⟩
    · rw [pow_succ', ← witt_lift_action_mul]
      exact k.trans (k.compatible_valuation_of_generators b f' (f.exists_congruent_factor _)) (k.hk (pow_mem_fiber_index g j) (z _ f))
    · rw [c', c, pow_succ']
      exact (congrArg (s' * ·) (map_mul e.v.σ _ _)).trans (mul_assoc _ _ _).symm

theorem nor_100 (o : P.AffineRelationSystem) (u : P.a ∈ exists_subgroup_matrix_decomposition D p 3) (g : γ ∈ fib_100 D p) (z : witt_lift_matrix_condition P γ) {f : ℕ} (g' : γ ^ f ∈ exists_subgroup_matrix_decomposition D p 3) :
    ∃ (i : _) (x : _ → e.w.V), integral_matrix_polynomial_bound.ScaledLaurentMonomialData e.w C i P.y ∧ ∀ j, (x j : ℂ) = C.θ 3 P.y j / C.θ 3 P.y i ∧
      IsLocalRing.residue _ (x j) ^ p ^ f = IsLocalRing.residue _ (x j) := by
  obtain ⟨Q, a, b, c⟩ := k.iterated_finite_family_bound o u g z f
  obtain ⟨i, -, ch, h⟩ := (e.weighted_monomial_mem.red _ _).1 (exists_uniform_reduced_period_bound k.h3 b a (mul_mem_matrix_set u g') (point_mem_of_affine_relations o :))
  refine ⟨i, fun j => ⟨_, ch.2.2.1 j⟩, ch, fun j => ⟨rfl, ?_⟩⟩
  obtain ⟨m, r⟩ := residue_frobenius_iterate e.toLoc ⟨_, ch.2.2.1 j⟩ f
  have := h j
  rw [tangent_minor_cross_identity c, ← map_div₀] at this
  exact r.symm.trans ((frame_reciprocal_identity _ _).2 this)

theorem commute_local_parameter_pow (u : t ∈ fib_100 D p) (u' : t' ∈ fib_100 D p) (h : matrix_level_condition N t) (h' : matrix_level_condition N t')
    (c : matrix_congruent_at_level (3 * N ^ 2) ((N : EventuallyRingHom p) • t') ((N : EventuallyRingHom p) • t)) (v : κ ∈ exists_subgroup_matrix_decomposition D p (3 * N ^ 2)) (r : CompatibleValuationFamily (P.exists_congruent_factor κ) Q)
    (a : CompatibleValuationFamily P' (P.exists_congruent_factor t)) (b : CompatibleValuationFamily Q' (Q.exists_congruent_factor t')) (r' : CompatibleValuationFamily (P'.exists_congruent_factor κ) Q') : t * κ = κ * t' := by
  have g := mul_mem_fiber_index u v.1
  have := k.hk (fiber_mul_inv_and_mem k.h3 g).2 (k.trans (k.trans (k.trans (k.symm (k.hk v.1 a)) r') b) (k.symm (k.hk u' r)))
  rw [witt_lift_action_mul, witt_lift_action_mul, witt_lift_action_mul, witt_lift_action_mul, ← mul_assoc, mul_inv_of_mem_fiber k.h3 g, witt_lift_one_apply] at this
  have := k.free (affine_relations_of_valuations this) _ (by
    rw [Matrix.mul_inv_rev, ← mul_assoc t']
    exact mul_mem_matrix_set (subgroup_mem_of_dvd (dvd_mul_right _ _) v) (congruent_translate_mem_subgroup k.h3 u' u h' h c (inv_mem_matrix_set k.h3 v))) this
  rw [← one_mul (t * κ), ← this, mul_assoc, mul_assoc, inv_mul_of_mem_fiber k.h3 g, mul_one]

theorem adjoin_generator_comparison (u : a ∈ fib_100 D p) (v : b ∈ fib_100 D p) (h : a⁻¹ * t * a * κ = κ * (b⁻¹ * t * b)) : a * κ * b⁻¹ * t = t * (a * κ * b⁻¹) := by
  linear_combination (norm := noncomm_ring) mul_inv_of_mem_fiber k.h3 u * t * a * κ * b⁻¹ - a * h * b⁻¹ - a * κ * b⁻¹ * t * mul_inv_of_mem_fiber k.h3 v

theorem norm (g : a ∈ fib_100 D p) (g' : t ∈ fib_100 D p) (z : complex_line_coefficient P γ) (r : CompatibleValuationFamily P (P.exists_congruent_factor t)) : ∃ Q : WittCoordinateLift e, witt_lift_relation (P.exists_congruent_factor a) Q ∧ Q.AffineRelationSystem ∧
    Q.a ∈ exists_subgroup_matrix_decomposition D p 3 ∧ witt_lift_matrix_condition Q (a⁻¹ * γ * a) ∧ CompatibleValuationFamily Q (Q.exists_congruent_factor (a⁻¹ * t * a)) := by
  have o : (P.exists_congruent_factor a).AffineRelationSystem := ⟨(affine_relations_of_valuations r).1, mul_mem_fiber_index (affine_relations_of_valuations r).2 g⟩
  obtain ⟨E, _, _, -, -, Q, q, u, -⟩ := k.pt o
  replace q : witt_lift_relation (P.exists_congruent_factor a) Q := (eq' q :)
  have s : ∀ x, (P.exists_congruent_factor x).exists_congruent_factor a = (P.exists_congruent_factor a).exists_congruent_factor (a⁻¹ * x * a) := fun x => by
    rw [witt_lift_action_mul, witt_lift_action_mul, ← mul_assoc, ← mul_assoc, mul_inv_of_mem_fiber k.h3 g, one_mul]
  obtain ⟨-, y, v, v', E', m, l, z⟩ := z
  replace z := k.hk g z
  replace r := k.hk g r
  rw [s] at z r
  exact ⟨Q, q, q.projective_chart_valuation_estimate o, u, fun _ f => k.trans (k.compatible_valuation_of_generators (residue_map_eq_of_prime q.symm cusp_norm_bounds (k.refl o)) f (DifferentialGeneratingSystem.exists_congruent_factor (P' := ⟨y, v' * P.a, E'⟩)
    ⟨v, v', m, l, rfl⟩ a)) (residue_map_eq_of_prime cusp_norm_bounds (q.symm.exists_congruent_factor _) z), residue_map_eq_of_prime q.symm (q.symm.exists_congruent_factor _) r⟩
end PrimeAdicLiftingHypotheses

variable (e) in
def witt_coordinate_bound_2 (n₀ M N B : ℕ) : Prop := ∀ γ θ (ι : Type) (s : Finset ι) (P : ι → WittCoordinateLift e) (a : ι → transform_compatible D.n (EventuallyRingHom p)),
  Ari_100 p M → B < s.card → θ ∈ fib_100 D p → (∀ i ∈ s, complex_line_coefficient (P i) γ ∧ CompatibleValuationFamily (P i) ((P i).exists_congruent_factor θ) ∧ a i ∈ fib_100 D p ∧
    (∀ k, matrix_level_condition n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ matrix_level_condition N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ exists_subgroup_matrix_decomposition D p M,
    let η := a i * κ * (a j)⁻¹
    η ∈ e.eventual_transform_set ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ CompatibleValuationFamily ((P i).exists_congruent_factor η) (P j)
variable (wei_130 : growth_subalgebra.witt_coordinate_lift_condition) (homogeneous_triple_comparison : local_number_field_condition_2) (norm_lt_one_of_trace_bounds : ring_filtration_prime_polynomial_condition) (exists_generators_and_derivations : exists_compatible_level_operators) (red : valuation_reduction_principle) (integral_prime_of_group_and_rationality : rational_box_prime_integrality)
include wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds exists_generators_and_derivations red integral_prime_of_group_and_rationality
theorem exists_uniform_witt_coordinate_bound (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (g : LocalSubgroupData D C) (s : Top.is_admissible_form D) : ∃ (c : ℕ) (F : ℕ → ℕ), ∀ (p : ℕ) [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p),
    e.toLocalSubgroupData = g → c < p → ∀ n₀ M N, witt_coordinate_bound_2 e n₀ M N ((M * N * p) ^ F n₀) := by
  classical
  obtain ⟨c₁, -, red⟩ := red D C g s
  obtain ⟨c₂, -, integral_prime_of_group_and_rationality⟩ := integral_prime_of_group_and_rationality D C g s
  obtain ⟨N₀, -, reindex_sigma_of_admissible⟩ := exists_common_coordinate_indexing homogeneous_triple_comparison norm_lt_one_of_trace_bounds g
  refine ⟨c₁ + c₂ + 3, fun n₀ => C.r 3 + ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial * C.r 3 + ((2 + n₀ ^ 2) * D.n * D.n +
    (3 * n₀ ^ 2 * D.n * D.n + (2 * D.n * D.n + N₀))), fun p _ e eg l n₀ M N γ θ ι S P a lv card measure_threshold_1 h => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial := ⟨_, rfl⟩
  beta_reduce at card
  rw [← hf] at card
  have h3 : 3 < p := by omega
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := red p e eg (by omega)
  replace integral_prime_of_group_and_rationality := integral_prime_of_group_and_rationality p e eg (by omega) 1
  rw [pow_one] at integral_prime_of_group_and_rationality
  have k : PrimeAdicLiftingHypotheses e := ⟨h3, fun o => (r1 _ o).1, fun o => (r1 _ o).2.1, fun o => (r1 _ o).2.2.2, fun r => ((r2 _ _).2 r).1,
    fun r r' => ((r2 _ _).2 r).2.1 _ (.inl r'), fun m r => ((r2 _ _).2 r).2.2 _ m, fun a => (add_le_mul_add_div _ _ _ _ a).2.2.1,
    fun a => (integral_prime_of_group_and_rationality _).1 _ _ _ a, fun a b => (((integral_prime_of_group_and_rationality _).2 _ a).1 _ _ b).2.1⟩
  obtain ⟨q⟩ := exists_rational_functional_and_solution p
  obtain ⟨-, cl, nonvanishing_on_closed_ball_of_frequently⟩ := reindex_sigma_of_admissible p q
  obtain ⟨i₀, m₀⟩ := Finset.card_pos.1 card.pos
  haveI : Nonempty S := ⟨⟨i₀, m₀⟩⟩
  have is_compatible_lie_extension := (h i₀ m₀).2.2.2.2.1
  have h_loc_24476 := (h i₀ m₀).1.1
  have ga : ∀ i : S, a i ∈ fib_100 D p := fun i => (h i i.2).2.2.1
  have gc : ∀ (i : S), ∀ t ∈ fib_100 D p, (a i)⁻¹ * t * a i ∈ fib_100 D p := fun i t m => mul_mem_fiber_index (mul_mem_fiber_index (fiber_mul_inv_and_mem h3 (ga i)).2 m) (ga i)
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data normal_level_polynomial_bound using fun i : S => k.norm (ga i) measure_threshold_1 (h i i.2).1 (h i i.2).2.1
  choose x0 x x1 deformed_anticommutator cubic_parameter_bound using fun i : S => k.nor_100 (definable_formula_exists_arrays i) (eva_104 i) (gc i _ h_loc_24476) (definable_exists_finite_coefficient_data i) (factorial_pow_mem_congruence h3 (gc i _ h_loc_24476) fun j => by
    rw [conjugate_pow_3 (mul_inv_of_mem_fiber h3 (ga i))]; exact (h i i.2).2.2.2.1 j)
  rw [← hf] at cubic_parameter_bound
  obtain ⟨R, maximal_valuation_difference, has_prescribed_valuation_weights_1⟩ : ∃ R : Finset (IsLocalRing.ResidueField e.w.V), R.card ≤ p ^ f ∧ ∀ z, z ^ p ^ f = z → z ∈ R := by
    have pair_eq_code_of_equality : f ≠ 0 := hf ▸ Nat.factorial_ne_zero _
    exact ⟨_, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
      (FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ pair_eq_code_of_equality (by omega))), fun z e => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero _ pair_eq_code_of_equality (by omega))).2 (by simp [e]))⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : S → Fin (C.r 3) × (Fin (C.r 3) → R), ∀ i j, Φ i = Φ j → ∃ κ ∈ exists_subgroup_matrix_decomposition D p 3, CompatibleValuationFamily (Q i) ((Q j).exists_congruent_factor κ) :=
    ⟨fun i => (x0 i, fun j => ⟨_, has_prescribed_valuation_weights_1 _ (cubic_parameter_bound i j)⟩), fun i j c => k.exists_compatible_congruent_factor (eva_104 i) (eva_104 j) ((e.weighted_monomial_mem.red _ _).2 (by
      obtain ⟨c, c'⟩ := Prod.ext_iff.1 c
      have y := fun l => (frame_reciprocal_identity _ _).1 (congrArg Subtype.val (congrFun c' l))
      simp only [deformed_anticommutator] at c y
      rw [← c] at y
      exact ⟨x0 i, x1 i, c ▸ x1 j, y⟩))⟩
  choose κ shifted_commutator_sandwich_eq_zero mul_106 using fun i => hΦ _ i (Function.invFun_eq ⟨i, rfl⟩)
  have n0 := ((h i₀ m₀).2.2.2.1 0).1
  haveI : NeZero (M * N ^ 2 * n₀ ^ 2) := ⟨(mul_pos (mul_pos lv.1 (pow_pos is_compatible_lie_extension 2)) (pow_pos n0 2)).ne'⟩
  haveI : NeZero (3 * n₀ ^ 2) := ⟨by positivity⟩
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨h_loc_9676, hκ⟩ := exists_multiple_of_eigenvalue_mem D p (NeZero.ne (M * N ^ 2 * n₀ ^ 2))
  obtain ⟨h_loc_7326, hγ⟩ := exists_multiple_of_eigenvalue_mem D p (NeZero.ne (3 * n₀ ^ 2))
  obtain ⟨h_loc_23885, hθ⟩ := exists_multiple_of_eigenvalue_mem D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, ne, E⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : S => (Φ i, h_loc_9676 (κ i),
      h_loc_7326 ((n₀ : EventuallyRingHom p) • ((a i)⁻¹ * γ * a i)), h_loc_23885 ((N : EventuallyRingHom p) • ((a i)⁻¹ * θ * a i)), cl (a i * κ i))) (by
    have lie_word_functional_list := Nat.le_of_dvd lv.1 lv.2.1
    have tez_100 : p ≤ M * N * p := Nat.le_mul_of_pos_left _ (mul_pos lv.1 is_compatible_lie_extension)
    have twm_100 : M * N ^ 2 ≤ (M * N * p) ^ 2 := (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero M)).trans ((mul_pow M N 2).ge.trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) 2))
    have analytic_tensor_entry := (Nat.mul_le_mul_right (N ^ 2) lie_word_functional_list).trans twm_100
    have invariant_period_coefficient := maximal_valuation_difference.trans (Nat.pow_le_pow_left tez_100 f)
    simp only [Fintype.card_prod, Matrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    generalize M * N * p = W at card tez_100 twm_100 analytic_tensor_entry invariant_period_coefficient
    refine lt_of_le_of_lt ?_ card
    have h_le_6298 : ∀ n, n ≤ W ^ n := fun n => (Nat.lt_pow_self (by omega)).le
    have exponent_table := (Nat.mul_le_mul twm_100 (h_le_6298 (n₀ ^ 2))).trans_eq (pow_add _ _ _).symm
    have valuation_seven_and_six_sevenths := fun a b (l : a ≤ W ^ b) => (Nat.pow_le_pow_left (Nat.pow_le_pow_left l D.n) D.n).trans_eq
      (show _ = W ^ (b * D.n * D.n) by rw [pow_mul, pow_mul])
    rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul W f]
    exact Nat.mul_le_mul (Nat.mul_le_mul (h_le_6298 _) (Nat.pow_le_pow_left invariant_period_coefficient _)) (Nat.mul_le_mul (valuation_seven_and_six_sevenths _ _ exponent_table) (Nat.mul_le_mul
      (valuation_seven_and_six_sevenths _ _ (h_le_6298 _)) (Nat.mul_le_mul (valuation_seven_and_six_sevenths _ _ analytic_tensor_entry) (h_le_6298 _)))))
  simp only [Prod.mk.injEq] at E
  obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := E
  have v := mem_matrix_subgroup_of_mutual_congruence h3 (subgroup_mem_of_dvd (one_dvd _) (shifted_commutator_sandwich_eq_zero i)) (subgroup_mem_of_dvd (one_dvd _) (shifted_commutator_sandwich_eq_zero j)) (hκ _ _ (unit_condition_iff_cartier.2 fun _ => cartier_operator_and_inv (shifted_commutator_sandwich_eq_zero i))
    (unit_condition_iff_cartier.2 fun _ => cartier_operator_and_inv (shifted_commutator_sandwich_eq_zero j)) e2)
  have r := k.hk (fiber_mul_inv_and_mem h3 (shifted_commutator_sandwich_eq_zero j).1).2 (k.trans (k.symm (mul_106 i)) (e1 ▸ mul_106 j))
  rw [witt_lift_action_mul, witt_lift_action_mul, mul_inv_of_mem_fiber h3 (shifted_commutator_sandwich_eq_zero j).1, witt_lift_one_apply] at r
  have v' := subgroup_mem_of_dvd ((Nat.mul_dvd_mul_right lv.2.1 _).mul_right _) v
  obtain ⟨A, fa, -⟩ := exists_level_three_elimination h3 (definable_formula_exists_arrays i)
  obtain ⟨B, fb, -⟩ := exists_level_three_elimination h3 (definable_formula_exists_arrays j)
  obtain ⟨-, -, -, d1, d2⟩ := h i i.2
  obtain ⟨-, -, -, d3, analytic_complexity_bound⟩ := h j j.2
  replace d1 := d1 1
  replace d3 := d3 1
  rw [pow_one] at d1 d3
  refine ⟨i, i.2, j, j.2, fun c => ne (Subtype.ext c), _, subgroup_mem_of_dvd ((dvd_mul_right _ _).mul_right _) v, ?_, k.adjoin_generator_comparison (ga i) (ga j) (k.commute_local_parameter_pow (gc i _ h_loc_24476)
    (gc j _ h_loc_24476) d1 d3 (hγ _ _ d3.2.2.1 d1.2.2.1 spe_100.symm) (subgroup_mem_of_dvd (Nat.mul_dvd_mul_right (lv.2.1.mul_right _) _) v) r (definable_exists_finite_coefficient_data i _ fa) (definable_exists_finite_coefficient_data j _ fb)
    (k.compatible_valuation_of_generators r (fa.exists_congruent_factor _) fb)), k.adjoin_generator_comparison (ga i) (ga j) (k.commute_local_parameter_pow (gc i _ measure_threshold_1) (gc j _ measure_threshold_1) d2 analytic_complexity_bound (hθ _ _ analytic_complexity_bound.2.2.1 d2.2.2.1 finite_prime_condition_of_max_valuation_diff.symm) v' r
    (normal_level_polynomial_bound i) (normal_level_polynomial_bound j) r), ?_⟩
  · have := nonvanishing_on_closed_ball_of_frequently _ _ (field_automorphism_of_fiber h3 (mul_mem_fiber_index (ga i) (shifted_commutator_sandwich_eq_zero i).1)) (field_automorphism_of_fiber h3 (mul_mem_fiber_index (ga j) (shifted_commutator_sandwich_eq_zero j).1)) integral_polynomial_hypothesis_of_aux_conditions
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc (a i)] at this
    exact (mem_fiber_grid_iff h3 wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds (exists_generators_and_derivations D _ s g.exi_138).1 e q).2 ⟨mul_mem_fiber_index (mul_mem_fiber_index (ga i) v.1) (fiber_mul_inv_and_mem h3 (ga j)).2, this⟩
  · have := k.hk (fiber_mul_inv_and_mem h3 (ga j)).2 (residue_map_eq_of_prime ((bracket_quadratic_form_le i).exists_congruent_factor _) (bracket_quadratic_form_le j) r)
    rwa [witt_lift_action_mul (P j), mul_inv_of_mem_fiber h3 (ga j), witt_lift_one_apply, witt_lift_action_mul (P i), witt_lift_action_mul] at this

theorem valuation_finset_criterion : finite_matrix_set_condition := fun D C g s => let ⟨c, _, h⟩ := exists_uniform_witt_coordinate_bound wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds exists_generators_and_derivations red integral_prime_of_group_and_rationality D C g s
  ⟨c + 1, c.succ_pos, fun p _ e a b n₀ M N => ⟨_, h p e a (Nat.lt_of_succ_lt b) n₀ M N⟩⟩
theorem exists_uniform_witt_coordinate_exponent (n₀ : ℕ) : uniform_matrix_algebra_condition fun {_ _ p _} e c => ∀ M N, witt_coordinate_bound_2 e n₀ M N ((M * N * p) ^ c) := fun D C g s =>
  let ⟨c, F, h⟩ := exists_uniform_witt_coordinate_bound wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds exists_generators_and_derivations red integral_prime_of_group_and_rationality D C g s
  ⟨c + 1 + F n₀, by positivity, fun p _ e a b M N γ θ ι S P t l k u v => let ⟨i, m⟩ := Finset.card_pos.1 k.pos
    h p e a (by omega) n₀ M N γ θ ι S P t l ((Nat.pow_le_pow_right (mul_pos (mul_pos l.1 (v i m).2.2.2.2.1) prod_vars_is_homogeneous.pos)
      (Nat.le_add_left _ _)).trans_lt k) u v⟩
theorem exists_fiber_sum_ge_div : exists_pair_with_linear_pullback := fun D C g s => (exists_uniform_witt_coordinate_exponent wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds exists_generators_and_derivations red integral_prime_of_group_and_rationality 1 D C g s).imp fun _ h => ⟨h.1, fun p _ e a b M N γ θ ι S P t l c u k =>
  h.2 p e a b M N γ θ ι S P t l c u fun i m => let ⟨x, y, z, v, w⟩ := k i m; ⟨x, y, z, level_conjugate_pow v, w⟩⟩

end finite_scale_index.RankedValueSpace.B
