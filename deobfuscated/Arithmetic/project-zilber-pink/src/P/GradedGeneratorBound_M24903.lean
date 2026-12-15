import P.PrimeAdicLiftingHypotheses_M65139
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsIntertwiningMatrix_M89441
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.B
open Matrix IsHypersurfacePresentation K
open multivariate_polynomial_analytic_hypothesis (Ari_100 pairing_condition_of_abs_det_le)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open SiegelGeometry (HomogeneousEliminationData)
variable {D : IsHypersurfacePresentation} {p N : ℕ} {a b t t' κ γ : transform_compatible D.n (EventuallyRingHom p)} [Fact p.Prime] {C : D.LevelIndexedCoordinateFamily}
variable {e : RationalMatrixAlgebraConditions D C p} {P Q P' Q' : WittCoordinateLift e}
namespace PrimeAdicLiftingHypotheses
variable (k : PrimeAdicLiftingHypotheses e)
include k
end PrimeAdicLiftingHypotheses
variable (wei_130 : growth_subalgebra.witt_coordinate_lift_condition) (homogeneous_triple_comparison : polynomial_matrix_condition_1) (norm_lt_one_of_trace_bounds : growth_group_powers_conjugates_and_classes) (exists_generators_and_derivations : exists_compatible_level_operators) (red : prime_integral_condition) (integral_prime_of_group_and_rationality : level_correspondence_transport_by_sigma_pow)
include wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds exists_generators_and_derivations red integral_prime_of_group_and_rationality
abbrev graded_generator_bound (r n N₀ n₀ : ℕ) : ℕ := r + ((3 * n₀ ^ 2) ^ (n * n)).factorial * r + ((2 + n₀ ^ 2) * n * n + (3 * n₀ ^ 2 * n * n + (2 * n * n + N₀)))
theorem graded_presentation_bound (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (g : LocalSubgroupData D C) (s : Top.is_admissible_form D) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds C).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds g))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 12) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => ∃ F ≤ c, ∀ (p : ℕ) [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p),
    e.toLocalSubgroupData = g → c < p → ∀ n₀ M N, witt_coordinate_bound_2 e n₀ M N ((M * N * p) ^ graded_generator_bound (C.r 3) D.n F n₀) := by
  classical
  obtain ⟨c₁, -, red⟩ := red D C g s
  obtain ⟨c₂, -, integral_prime_of_group_and_rationality⟩ := integral_prime_of_group_and_rationality D C g s
  obtain ⟨N₀, -, reindex_sigma_of_admissible⟩ := homogeneous_comparison_bound homogeneous_triple_comparison norm_lt_one_of_trace_bounds g
  refine ⟨c₁ + c₂ + 3 + N₀, N₀, by omega, fun p _ e eg l n₀ M N γ θ ι S P a lv card measure_threshold_1 h => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial := ⟨_, rfl⟩
  unfold graded_generator_bound at card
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
    exact (mem_transform_set_iff h3 wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds (exists_generators_and_derivations D _ s g.exi_138).1 e q).2 ⟨mul_mem_fiber_index (mul_mem_fiber_index (ga i) v.1) (fiber_mul_inv_and_mem h3 (ga j)).2, this⟩
  · have := k.hk (fiber_mul_inv_and_mem h3 (ga j)).2 (residue_map_eq_of_prime ((bracket_quadratic_form_le i).exists_congruent_factor _) (bracket_quadratic_form_le j) r)
    rwa [witt_lift_action_mul (P j), mul_inv_of_mem_fiber h3 (ga j), witt_lift_one_apply, witt_lift_action_mul (P i), witt_lift_action_mul] at this
theorem finite_set_fiber_estimate : large_family_commuting_pair_witness := fun D C g s => let (.intro (b := _) c ⟨_, _, h⟩) := graded_presentation_bound wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds exists_generators_and_derivations red integral_prime_of_group_and_rationality D C g s
  ⟨c + 1, c.succ_pos, fun p _ e a b n₀ M N => ⟨_, h p e a (Nat.lt_of_succ_lt b) n₀ M N⟩⟩
theorem uniform_prime_matrix_condition_at_level (n₀ : ℕ) : uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 13)) (Sₜ := PolynomialMethods.Y.WeightedIrreducibilityBounds n₀) fun {_ _ p _} e c => ∀ M N, witt_coordinate_bound_2 e n₀ M N ((M * N * p) ^ c) := fun D C g s =>
  let (.intro (b := _) c ⟨F, hF, h⟩) := graded_presentation_bound wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds exists_generators_and_derivations red integral_prime_of_group_and_rationality D C g s
  have := PolynomialMethods.Y.EtaleSolution.transfer_definable_iff_from_distinguished_model hF
  ⟨c + 1 + graded_generator_bound (C.r 3) D.n F n₀, by positivity, fun p _ e a b M N γ θ ι S P t l k u v => let ⟨i, m⟩ := Finset.card_pos.1 k.pos
    h p e a (by omega) n₀ M N γ θ ι S P t l ((Nat.pow_le_pow_right (mul_pos (mul_pos l.1 (v i m).2.2.2.2.1) prod_vars_is_homogeneous.pos)
      (Nat.le_add_left _ _)).trans_lt k) u v⟩
theorem finite_set_counting_bound : prime_integrality_condition_3 := fun D C g s => (uniform_prime_matrix_condition_at_level wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds exists_generators_and_derivations red integral_prime_of_group_and_rationality 1 D C g s).projective_point_condition_mono fun _ h => ⟨h.1, fun p _ e a b M N γ θ ι S P t l c u k =>
  h.2 p e a b M N γ θ ι S P t l c u fun i m => let ⟨x, y, z, v, w⟩ := k i m; ⟨x, y, z, level_conjugate_pow v, w⟩⟩
end finite_scale_index.RankedValueSpace.B
