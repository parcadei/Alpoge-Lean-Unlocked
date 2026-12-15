import P.TraceTransposeMulPos_M65459
import P.PolynomialDescentOfValuation_M23118
import P.FiniteFamilyConditionMul_M17408

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.differential_independence_3
open Matrix Complex Filter Topology Metric finite_scale_index.E.comm_ring_condition finite_scale_index.Z.Ari_100 finite_scale_index.analytic_matrix_data.K
open finite_scale_index.L (exists_congruent_lift_of_small_coordinates lift_mul_eq_lift_add lift_mul_inv_and_inv_mul matrix_lift_one lie_norm_bound lie_matrix_norm_bound canonical_heights group_module_condition_2)
open finite_scale_index.E (PeriodIsogenyData rational_matrix_point_condition complex_linear_map_of_rational)
open finite_scale_index.multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open finite_scale_index.H (aeval_preserves_congruence)
open finite_scale_index.fib_100 (inverse_action_action SubspaceDivisorData)
open finite_scale_index.analytic_on_complex_ball (smooth_continuity_condition_2 differential_height_family_condition)
open finite_scale_index.analytic_on_complex_ball.P (intertwining_condition matrix_mul_action_eq_comp_apply one_matrix_action)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open SiegelGeometry.F (exists_valuation_comparison_family)
variable {l M N N' : ℕ} {D : IsHypersurfacePresentation} {α β : transform_compatible D.n ℚ} {γ γ' : matrix_transformation_group D.n} {B T W : Set (complex_coordinate_condition D.n ℝ)} {g : transform_compatible D.n ℝ} {U : RootCorootAxioms D.n}
  {b y : complex_coordinate_condition D.n ℝ}

theorem exists_independent_subfamily_span_eq (ir : D.root_algebra_compatibility B) (m : b ∈ B) (variable_degree_and_coeff_sum_le : B ⊆ D.X) {𝒞 : Set (Set (complex_coordinate_condition D.n ℝ))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, SiegelGeometry.F.Closed_1 D.X D.affine_pullback_mem Y) (h : ∀ f ∈ D.affine_pullback_mem, (∀ x ∈ ⋃₀ 𝒞, f x = 0) → ∀ x ∈ B, f x = 0) :
    ∃ Y ∈ 𝒞, B ⊆ Y := by
  induction 𝒞, fin using Set.Finite.induction_on with
  | empty => exact absurd (h 1 (intertwining_condition D).one_mem (by simp) b m) one_ne_zero
  | @insert Y 𝒞 _ _ ih =>
    by_cases s : B ⊆ Y
    · exact ⟨Y, Set.mem_insert _ _, s⟩
    obtain ⟨x, p, q⟩ := Set.not_subset.1 s
    obtain ⟨f', a, c, d⟩ := (closed_iff_separated_by_functions.1 (cl Y (Set.mem_insert _ _))).2 x (variable_degree_and_coeff_sum_le p) q
    exact (ih (fun Z u => cl Z (Set.mem_insert_of_mem _ u)) fun f u v => (ir f' f a.1 u.1 (h _ ((intertwining_condition D).mul_mem a u) fun x w =>
      mul_eq_zero.2 (((Set.sUnion_insert _ _).le w).imp (c x) (v x)))).resolve_left fun z => d (z x p)).imp
        fun Z u => ⟨Set.mem_insert_of_mem _ u.1, u.2⟩
def vanishing_of_monomial_relations (T : Set (complex_coordinate_condition D.n ℝ)) : Set (complex_coordinate_condition D.n ℝ) := {x ∈ D.X | ∀ f ∈ {f ∈ D.affine_pullback_mem | ∀ y ∈ T, f y = 0}, f x = 0}
theorem mem_monomial_closure (h : y ∈ D.X) (m : y ∈ T) : y ∈ vanishing_of_monomial_relations T := ⟨h, fun _ a => a.2 y m⟩
theorem monomial_closure_minimal (h : SiegelGeometry.F.Closed_1 D.X D.affine_pullback_mem W) (s : T ⊆ W) : vanishing_of_monomial_relations T ⊆ W := fun x m => by_contra fun n =>
  let ⟨f, a, b, c⟩ := (closed_iff_separated_by_functions.1 h).2 x m.1 n; c (m.2 f ⟨a, fun y u => b y (s u)⟩)
theorem subspace_divisor_of_decomposition (h : SiegelGeometry.F.Closed_1 D.X {f | ∃ k, D.OrthogonalTripotentDecomposition N k f} W) : SubspaceDivisorData D N W := by
  obtain ⟨a, c⟩ := closed_iff_separated_by_functions.1 h
  refine ⟨closed_iff_separated_by_functions.2 ⟨a, fun y m n => (c y m n).imp fun f e => ⟨e.1.choose_spec.1, e.2⟩⟩, Set.Subset.antisymm ?_ fun _ => mem_orbit_closure_of_mem⟩
  rintro _ ⟨γ, u, y, m, rfl⟩
  by_contra n
  obtain ⟨f, ⟨k, p⟩, q, r⟩ := c _ (rescaled_vector_mem u (a m)) n
  exact r (vanishes_on_iterated_span (Γ := D.norm_kronecker_eq_mul N) p a q _ ⟨γ, u, y, m, rfl⟩)
theorem iterate_mem_of_mem (h : B ⊆ D.X) : mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul N) B ⊆ D.X := by rintro _ ⟨γ, u, y, m, rfl⟩; exact rescaled_vector_mem u (h m)
theorem weight_orbit_conjugate (u : γ ∈ D.norm_kronecker_eq_mul N) (m : y ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul N) B) : arithmeticAction_1 γ y ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul N) B :=
  let ⟨δ, v, x, p, e⟩ := m; ⟨γ * δ, mul_mem u v, x, p, by rw [e, matrix_mul_action_eq_comp_apply]⟩
theorem inverse_action_product : (inv_height_bound_iff_mul_mem γ * α * inv_height_bound_iff_mul_mem γ')⁻¹ = inv_height_bound_iff_mul_mem γ'⁻¹ * α⁻¹ * inv_height_bound_iff_mul_mem γ⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, show (inv_height_bound_iff_mul_mem γ)⁻¹ = inv_height_bound_iff_mul_mem γ⁻¹ from inv_eq_right_inv (lift_mul_inv_and_inv_mul γ).1,
    show (inv_height_bound_iff_mul_mem γ')⁻¹ = inv_height_bound_iff_mul_mem γ'⁻¹ from inv_eq_right_inv (lift_mul_inv_and_inv_mul γ').1]
theorem double_coset_invariance (γ γ' : matrix_transformation_group D.n) (h : polynomial_ideal_point_set_condition N α) : polynomial_ideal_point_set_condition N (inv_height_bound_iff_mul_mem γ * α * inv_height_bound_iff_mul_mem γ') := by
  obtain ⟨is_compatible_lie_extension, d, A, A', a, a'⟩ := h
  have k : ∀ (γ γ' : matrix_transformation_group D.n) {A α}, pairing_condition_of_abs_det_le A = (N : ℚ) • α → pairing_condition_of_abs_det_le (γ.1 * A * γ'.1) = (N : ℚ) • (inv_height_bound_iff_mul_mem γ * α * inv_height_bound_iff_mul_mem γ') := fun γ γ' A α e => by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← e]
    exact (map_mul (finite_type_countable_fibre_relations _) _ _).trans (congrArg (· * _) (map_mul (finite_type_countable_fibre_relations _) _ _))
  have z : ∀ γ : matrix_transformation_group D.n, (inv_height_bound_iff_mul_mem γ).det ≠ 0 := fun γ => (isUnit_det_of_right_inverse (lift_mul_inv_and_inv_mul γ).1).ne_zero
  exact ⟨is_compatible_lie_extension, by rw [det_mul, det_mul]; exact mul_ne_zero (mul_ne_zero (z γ) d) (z γ'), _, _, k γ γ' a,
    (k γ'⁻¹ γ⁻¹ a').trans (congrArg _ inverse_action_product.symm)⟩
theorem map_inv_map_and_map_map_inv (i : D.OrderedFamilyIso D α) (U : RootCorootAxioms D.n) : (U.map α⁻¹.mulVecLin).map α.mulVecLin = U ∧
    (U.map α.mulVecLin).map α⁻¹.mulVecLin = U := by
  simp only [← Submodule.map_comp, ← mulVecLin_mul, mul_nonsing_inv _ (is_unit_det_of_ordered_family_iso i), nonsing_inv_mul _ (is_unit_det_of_ordered_family_iso i),
    mulVecLin_one, Submodule.map_id, and_self]
theorem map_ne_zero_of_eval_leading_coeff_ne_zero (i : D.OrderedFamilyIso D α) : (U.map α.mulVecLin = ⊥ → U = ⊥) ∧ (U.map α.mulVecLin = ⊤ → U = ⊤) :=
  ⟨fun e => by rw [← (map_inv_map_and_map_map_inv i U).2, e, Submodule.map_bot], fun e => top_unique (by
    rw [← (map_inv_map_and_map_map_inv i U).2, e]; exact (map_inv_map_and_map_map_inv i ⊤).2.ge.trans (Submodule.map_mono le_top))⟩
section
variable [Fact l.Prime] {ε : transform_compatible D.n ℚ_[l]} {j : ℕ}
theorem differential_comparison_family_transfer {A A' : Set (transform_compatible D.n ℚ)} (h : DifferentialComparisonFamily (l := l) A') (k : ∀ α ∈ A, ∃ γ γ', inv_height_bound_iff_mul_mem γ * α * inv_height_bound_iff_mul_mem γ' ∈ A') : DifferentialComparisonFamily (l := l) A :=
  h.imp fun j a α m => by
    obtain ⟨γ, γ', e⟩ := k α m
    have := double_coset_invariance γ⁻¹ γ'⁻¹ (a _ e)
    rwa [mul_assoc, mul_assoc _ (inv_height_bound_iff_mul_mem γ'), show inv_height_bound_iff_mul_mem γ' * inv_height_bound_iff_mul_mem γ'⁻¹ = 1 from (lift_mul_inv_and_inv_mul γ').1, mul_one, ← mul_assoc,
      show inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 from (lift_mul_inv_and_inv_mul γ).2, one_mul] at this
theorem padic_norm_inverse_transform_le_one (h : γ ∈ D.norm_kronecker_eq_mul (M * l ^ j)) : ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] (inv_height_bound_iff_mul_mem γ) - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ j ∧ ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] (inv_height_bound_iff_mul_mem γ)‖ ≤ 1 := by
  have z : ∀ A : transform_compatible D.n ℤ, ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] (finite_type_countable_fibre_relations _ A)‖ ≤ 1 := fun A => (padic_inv_norm_le_of_dvd zero_le_one).2 fun p q =>
    (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
  obtain ⟨_, ⟨S, rfl⟩, e⟩ := congruent_one_of_intertwining (fib_100.conjugate_period_lattice_of_dvd_1 (dvd_mul_left _ M) (exists_entry_sub_one_eq_mul h))
  refine ⟨?_, z _⟩
  rw [show inv_height_bound_iff_mul_mem γ = _ from e, map_add, map_one, add_sub_cancel_left, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
    Nat.cast_pow, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (z S)
theorem period_isogeny_mul_inv (h : γ ∈ D.norm_kronecker_eq_mul (M * l ^ j)) (h' : γ' ∈ D.norm_kronecker_eq_mul (M * l ^ j)) (a : α ∈ PeriodIsogenyData D l M) : inv_height_bound_iff_mul_mem γ * α * inv_height_bound_iff_mul_mem γ' ∈ PeriodIsogenyData D l M :=
  period_isogeny_mul (period_isogeny_mul (mem_period_isogeny_data (Fact.out : l.Prime).pos (fib_100.generated_le_of_subset (dvd_mul_right _ _) h)) a)
    (mem_period_isogeny_data (Fact.out : l.Prime).pos (fib_100.generated_le_of_subset (dvd_mul_right _ _) h'))
theorem minpoly_condition_mul_inv (p : PadicComplexValuation D ε) (h : γ ∈ D.norm_kronecker_eq_mul (M * l ^ (j + 1))) (h' : γ' ∈ D.norm_kronecker_eq_mul (M * l ^ (j + 1))) (a : α ∈ rational_matrix_locus D M ε) :
    inv_height_bound_iff_mul_mem γ * α * inv_height_bound_iff_mul_mem γ' ∈ rational_matrix_locus D M ε := by
  have e1 := (padic_inv_norm_le_of_dvd zero_le_one).2 p.2
  have k : ∀ γ ∈ D.norm_kronecker_eq_mul (M * l ^ (j + 1)), ∀ γ' ∈ D.norm_kronecker_eq_mul (M * l ^ (j + 1)), ∀ α, recursive_degree_bound_1 1 (ε + (1 - ε) * complex_linear_map_of_rational α) →
      recursive_degree_bound_1 1 (ε + (1 - ε) * complex_linear_map_of_rational (inv_height_bound_iff_mul_mem γ * α * inv_height_bound_iff_mul_mem γ')) := fun γ h γ' h' α a => by
    obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := padic_norm_inverse_transform_le_one h
    obtain ⟨polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := padic_norm_inverse_transform_le_one (inv_mem h)
    have i : intermediate_field_of_polynomial_hypotheses ℚ_[l] (inv_height_bound_iff_mul_mem γ) * intermediate_field_of_polynomial_hypotheses ℚ_[l] (inv_height_bound_iff_mul_mem γ⁻¹) = 1 := by rw [← map_mul, show inv_height_bound_iff_mul_mem γ * inv_height_bound_iff_mul_mem γ⁻¹ = 1 from (lift_mul_inv_and_inv_mul γ).1, map_one]
    have hm : L.SurjectiveParabolicLieEndomorphism D.L (intermediate_field_of_polynomial_hypotheses ℚ_[l] (inv_height_bound_iff_mul_mem γ)) := parabolic_automorphism_map _ (congruence_subgroup_decomposition h).2.2.1
    change recursive_degree_bound_1 1 (ε + (1 - ε) * intermediate_field_of_polynomial_hypotheses ℚ_[l] _)
    rw [map_mul, map_mul]
    generalize intermediate_field_of_polynomial_hypotheses ℚ_[l] (inv_height_bound_iff_mul_mem γ) = G, intermediate_field_of_polynomial_hypotheses ℚ_[l] (inv_height_bound_iff_mul_mem γ⁻¹) = G' at n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube i hm
    have i' := mul_eq_one_comm.1 i
    have c := analytic_matrix_data.MatrixNorms.ind_102.commute_local_parameter_pow (D := D) (S := ε) (T := G' * ε * G) (fun x => (p.1.2.1 x).symm) fun x => by
      rw [mul_assoc (G' * ε), hm x, ← mul_assoc (G' * ε), mul_assoc G' ε (ad _ _ _), p.1.2.1, ← mul_assoc G', hm.exi_104 i,
        mulVec_mulVec, i', one_mulVec]
      simp only [mul_assoc]
    have s : G' * ε * G * (G' * ε * G) = G' * ε * G := by
      rw [mul_assoc _ G, ← mul_assoc G, ← mul_assoc G, i, one_mul, ← mul_assoc, mul_assoc G', p.1.1]
    have d : ‖ε - G' * ε * G‖ < 1 := by
      rw [show ε - G' * ε * G = -((G' - 1) * ε + G' * (ε * (G - 1))) by noncomm_ring, norm_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt ((max_le ((galois_valuation_estimate e1 _).trans polynomial_bound_by_sixth_power) ((padic_value_prime_zpow eight_mul_sq_le_add_three_cube _).trans
        ((padic_value_prime_zpow e1 _).trans n1))).trans_lt (pow_lt_one₀ (norm_nonneg _) intertwine_and_conjugate_hom j.succ_ne_zero))
    have z : ε = G' * ε * G := by
      generalize G' * ε * G = ε' at c s d
      have := norm_le_norm_add_small_mul (w := -((ε - ε') * (ε - ε'))) (by rw [norm_neg]; exact (padic_value_prime_zpow d.le _).trans_lt d) (ε - ε')
      rw [show (ε - ε') * (ε - ε') = ε - ε * ε' - ε * ε' + ε' by rw [mul_sub, sub_mul, sub_mul, p.1.1, s, ← c]; abel,
        show -(ε - ε * ε' - ε * ε' + ε') * (ε - ε') = -(ε - ε') by
          simp only [neg_mul, mul_sub, sub_mul, add_mul, mul_assoc, p.1.1, s, ← c]
          rw [← mul_assoc, p.1.1]; abel, add_neg_cancel, norm_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have z' : ε * G = G * ε := (congrArg (G * ·) z).symm ▸ by
      beta_reduce
      rw [← mul_assoc, ← mul_assoc, i, one_mul]
    rw [show (1 - ε) * (G * intermediate_field_of_polynomial_hypotheses ℚ_[l] α * intermediate_field_of_polynomial_hypotheses ℚ_[l] (inv_height_bound_iff_mul_mem γ')) = G * ((ε + (1 - ε) * intermediate_field_of_polynomial_hypotheses ℚ_[l] α + -ε) * intermediate_field_of_polynomial_hypotheses ℚ_[l] (inv_height_bound_iff_mul_mem γ')) by
      rw [add_neg_cancel_comm]; simp only [← mul_assoc, sub_mul, mul_sub, one_mul, mul_one, z']]
    exact (padic_inv_norm_le_of_dvd zero_le_one).1 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 ((padic_value_prime_zpow power_growth_estimate_of_le_pow _).trans ((galois_valuation_estimate (padic_norm_inverse_transform_le_one h').2 _).trans
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((padic_inv_norm_le_of_dvd zero_le_one).2 a) ((norm_neg _).trans_le e1)))))))
  exact ⟨period_isogeny_mul_inv h h' a.1, k γ h γ' h' α a.2.1, by rw [inverse_action_product]; exact k _ (inv_mem h') _ (inv_mem h) _ a.2.2⟩
theorem general_position_of_translate (p : PadicComplexValuation D ε) (h : γ ∈ D.norm_kronecker_eq_mul (M * l ^ (j + 1))) (m : y ∈ D.X) (a : GeneralPosition_1 D M ε (arithmeticAction_1 γ y)) : GeneralPosition_1 D M ε y :=
  ⟨m, differential_comparison_family_transfer a.2.1 fun α u => ⟨γ, γ⁻¹, minpoly_condition_mul_inv p h (inv_mem h) u.1, show aeval_preserves_congruence D _ _ = _ by
    rw [paired_matrix_action_mul, paired_matrix_action_mul, eval_mul_arithmetic_action, eval_mul_arithmetic_action, inverse_action_action, show aeval_preserves_congruence D α y = y from u.2]⟩, fun U t n n' => differential_comparison_family_transfer (a.2.2 _
      (eval_mul_arithmetic_action γ y ▸ (group_module_condition_2 D D _ U y (congruence_subgroup_decomposition h) t.1).2.2.2.2 t) (mt (map_ne_zero_of_eval_leading_coeff_ne_zero (congruence_subgroup_decomposition h)).1 n) (mt (map_ne_zero_of_eval_leading_coeff_ne_zero (congruence_subgroup_decomposition h)).2 n'))
    fun α u => ⟨γ, γ⁻¹, minpoly_condition_mul_inv p h (inv_mem h) u.1, by
      rw [← Submodule.map_comp, ← mulVecLin_mul, mul_assoc, show inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 from (lift_mul_inv_and_inv_mul γ).2, mul_one, mulVecLin_mul,
        Submodule.map_comp, u.2]⟩⟩
theorem exists_common_iteration_index (c : M.Coprime l) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M * l ^ j) (s : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ
    {A | ∃ γ, (γ ∈ D.norm_kronecker_eq_mul (M * l ^ j) ∧ ∀ y ∈ B, arithmeticAction_1 γ y ∈ B) ∧ A = pairing_condition_of_abs_det_le γ.1 - 1}) :
    ∃ j₀, ∀ i, mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (M * l ^ (j + j₀))) B ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (M * l ^ i)) B := by
  have le : Subgroup.closure {γ ∈ D.norm_kronecker_eq_mul (M * l ^ j) | ∀ y ∈ B, arithmeticAction_1 γ y ∈ B} ≤ D.norm_kronecker_eq_mul (M * l ^ j) :=
    (Subgroup.closure_le _).2 fun _ a => a.1
  obtain ⟨ε, e, H⟩ := E.ContinuousPrimeFamilies.exists_finite_valuation_neighborhood D l _ (le.trans (fib_100.generated_le_of_subset lie_word_functional_list)) fun x => Submodule.span_mono
    (fun A => Exists.imp fun γ => And.imp_left fun a => Subgroup.subset_closure a) (s x)
  obtain ⟨j₀, h0⟩ := (aeval_map_subring (l := l) (‖(l : ℚ_[l])‖ ^ j) e).exists
  refine ⟨j₀, fun i => ?_⟩
  haveI : NeZero (M * l ^ i) := ⟨mul_ne_zero M0.ne' (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)⟩
  have st : ∀ γ ∈ Subgroup.closure {γ ∈ D.norm_kronecker_eq_mul (M * l ^ j) | ∀ y ∈ B, arithmeticAction_1 γ y ∈ B}, ∀ y ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (M * l ^ i)) B,
      arithmeticAction_1 γ y ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (M * l ^ i)) B := fun γ a => by
    induction a using Subgroup.closure_induction with
    | mem γ a =>
      rintro _ ⟨δ, u, y, m, rfl⟩
      exact ⟨_, conjugate_mem_level a.1 u, _, a.2 y m, by rw [← matrix_mul_action_eq_comp_apply, ← matrix_mul_action_eq_comp_apply, inv_mul_cancel_right]⟩
    | one => exact fun y m => by rwa [one_matrix_action]
    | mul γ δ _ _ p q => exact fun y m => by rw [matrix_mul_action_eq_comp_apply]; exact p _ (q y m)
    | inv γ a p =>
      obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite
        (Units.map (Int.castRingHom (ZMod (M * l ^ i))).mapMatrix.toMonoidHom γ))
      rw [← map_pow, ← map_one (Units.map (Int.castRingHom (ZMod (M * l ^ i))).mapMatrix.toMonoidHom)] at hr
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero tendsto_inv_pow_at_top_zero.ne'
      intro y m
      rw [show γ⁻¹ = (γ ^ (r + 1))⁻¹ * γ ^ r by group, matrix_mul_action_eq_comp_apply]
      refine weight_orbit_conjugate (inv_mem (determinant_fiber_bound_1 (pow_mem (le a) _) (fib_100.local_conjugacy_of_period_lattice.2 (congrArg Units.val hr)))) ?_
      clear hr tendsto_inv_pow_at_top_zero
      induction r with
      | zero => rwa [pow_zero, one_matrix_action]
      | succ r ih => rw [pow_succ', matrix_mul_action_eq_comp_apply]; exact p _ ih
  rintro _ ⟨δ, u, y, m, rfl⟩
  obtain ⟨γ, a, d⟩ := H (intermediate_field_of_polynomial_hypotheses ℚ_[l] (inv_height_bound_iff_mul_mem δ)) ⟨(δ.isUnit.map (finite_type_countable_fibre_relations _)).map _, parabolic_automorphism_map _ (congruence_subgroup_decomposition u).2.2.1⟩ ((matrix_norm_lt_iff e).1
    ((padic_norm_inverse_transform_le_one u).1.trans_lt (by rwa [pow_add, mul_comm]))) _ (pow_pos (tendsto_inv_pow_at_top_zero (l := l)) i)
  rw [← inv_mul_cancel_right δ γ, matrix_mul_action_eq_comp_apply]
  refine weight_orbit_conjugate ((mem_congruence_image_iff (exists_uniform_valuation_power_bound u) (exists_uniform_valuation_power_bound (le a))).2 (fib_100.is_symm_congr fun p q => ?_)) (st γ a y (mem_orbit_closure_of_mem m))
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (Nat.isCoprime_iff_coprime.2 c).pow_right.mul_dvd (fib_100.conjugate_period_lattice_trans (fib_100.conjugate_period_lattice_of_dvd_1 (dvd_mul_right _ _) (exists_entry_sub_one_eq_mul (le a)))
    (fib_100.is_symm_congr (fib_100.conjugate_period_lattice_of_dvd_1 (dvd_mul_right _ _) (exists_entry_sub_one_eq_mul u))) p q) (exists_monic_division_degree_bound (le_of_eq_of_le (congrArg norm ((Int.cast_sub _ _).trans
      (congrArg₂ _ (Rat.cast_intCast _).symm (Rat.cast_intCast _).symm))) (d p q).le))
end

variable (cn : smooth_continuity_condition_2) (c : HomogeneousConePresentation D)
include c
theorem closed_preimage_mul_vec (a : differential_height_family_condition D g) (h : SiegelGeometry.F.Closed_1 D.X D.affine_pullback_mem W) : SiegelGeometry.F.Closed_1 D.X D.affine_pullback_mem {x ∈ D.X | g *ᵥ x ∈ W} :=
  closed_iff_separated_by_functions.2 ⟨fun _ m => m.1, fun y m n => let ⟨_, p, q, r⟩ := (closed_iff_separated_by_functions.1 h).2 _ (a.2 y m) fun z => n ⟨m, z⟩
    ⟨_, affine_pullback_mem_mul_vec lie_norm_bound lie_matrix_norm_bound c a p, fun x u => q _ u.2, r⟩⟩
theorem mul_vec_mem_vanishing {T' : Set (complex_coordinate_condition D.n ℝ)} (a : differential_height_family_condition D g) (h : ∀ y ∈ T, g *ᵥ y ∈ vanishing_of_monomial_relations T') (m : y ∈ vanishing_of_monomial_relations T) : g *ᵥ y ∈ vanishing_of_monomial_relations T' :=
  ⟨a.2 y m.1, fun f p => m.2 _ ⟨affine_pullback_mem_mul_vec lie_norm_bound lie_matrix_norm_bound c a p.1, fun x u => (h x u).2 f p⟩⟩
include cn
theorem orbit_monomial_relations (h : B ⊆ D.X) : SubspaceDivisorData D N (vanishing_of_monomial_relations (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul N) B)) := ⟨⟨_, fun _ a => a.1, rfl⟩, Set.Subset.antisymm (by
  rintro _ ⟨γ, u, y, m, rfl⟩
  exact mul_vec_mem_vanishing c (lift_satisfies_family_condition cn u) (fun x v => mem_monomial_closure (rescaled_vector_mem u (iterate_mem_of_mem h v)) (weight_orbit_conjugate u v)) m) fun _ => mem_orbit_closure_of_mem⟩
theorem auxiliary_fiber_pullback (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (h : D.lie_subspace_compatible U y) : SiegelGeometry.F.Closed_1 D.X D.affine_pullback_mem (D.analytic_sequence_of_auxiliary_hypotheses U y) := closed_iff_separated_by_functions.2 ⟨fun _ m => m.1, fun x m n => by
  have e := (count_le_succ_height_mul_pi D U y h).2.2.2.2.2.1
  obtain ⟨φ, p, q⟩ := Submodule.exists_le_ker_of_notMem (mt (e x m).2 n)
  refine ⟨fun x => φ (D.co y x), ?_, fun x u => q ((e x u.1).1 u), p⟩
  obtain ⟨a, a', r, r', u, rfl⟩ := Z.PolynomialDifferentials_2.exists_matrix_transport h.1
  obtain ⟨C, _, norm_sq_mul_pow_le_sum_of_squares, -⟩ := (cn D).2.2.2.2
  obtain ⟨μ, hμ⟩ : ∃ μ : complex_coordinate_condition D.n ℂ →L[ℂ] ℂ, ∀ v, μ v = φ (a.map ofReal *ᵥ v) :=
    ⟨(φ ∘ₗ (a.map ofReal).mulVecLin).toContinuousLinearMap, fun _ => rfl⟩
  exact analytic_on_complex_ball.P.mem_of_eq_on_domain (affine_pullback_mem_mul_vec lie_norm_bound lie_matrix_norm_bound c r' (f := fun x => μ (D.co D.y₀ x)) ⟨⟨μ, μ.differentiableOn, fun _ _ => rfl⟩,
    ‖μ‖ * C, 0, fun x m => by rw [pow_zero, mul_one]; exact μ.le_opNorm_of_le (norm_sq_mul_pow_le_sum_of_squares x m).2.2.2.2⟩) fun x m => by
      beta_reduce
      rw [hμ, ← weight_submonoid.Q.coordinates_equivariant_of_fixed_point r.1, mulVec_mulVec x, u, one_mulVec]⟩
theorem exists_action_mem_subspace (is_compatible_lie_extension : 0 < N') (ir : D.root_algebra_compatibility B) (m : b ∈ B) (variable_degree_and_coeff_sum_le : B ⊆ D.X) (a : differential_height_family_condition D g) (cl : SubspaceDivisorData D N' W)
    (h : ∀ x ∈ B, g *ᵥ x ∈ vanishing_of_monomial_relations (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul N) W)) : ∃ γ ∈ D.norm_kronecker_eq_mul N, ∀ x ∈ B, arithmeticAction_1 γ (g *ᵥ x) ∈ W := by
  obtain ⟨Q, _, r, r1, r2, -⟩ := exists_edge_representatives is_compatible_lie_extension le_rfl (le_refl (D.norm_kronecker_eq_mul N))
  have a' := ((cn D).2.1 g a).1
  obtain ⟨_, ⟨q, rfl⟩, s⟩ := exists_independent_subfamily_span_eq ir m variable_degree_and_coeff_sum_le (Set.finite_range fun q => {x ∈ D.X | g *ᵥ x ∈ {x ∈ D.X | exists_congruent_lift_of_small_coordinates ℝ (r q) *ᵥ x ∈ W}})
    (Set.forall_mem_range.2 fun q => closed_preimage_mul_vec c a (closed_preimage_mul_vec c (lift_satisfies_family_condition cn (r1 q)) cl.1)) fun f p z x u => by
      have := (h x u).2 _ ⟨affine_pullback_mem_mul_vec lie_norm_bound lie_matrix_norm_bound c a' p, fun y v => z _ (by
        have distinguished_field_element_1 := iterate_mem_of_mem (closed_iff_separated_by_functions.1 cl.1).1 v
        obtain ⟨δ, d, w, monodromy_sup, rfl⟩ := v
        obtain ⟨q, e⟩ := r2 _ (inv_mem d)
        refine ⟨_, ⟨q, rfl⟩, a'.2 _ distinguished_field_element_1, ?_⟩
        rw [mulVec_mulVec, mul_nonsing_inv _ a.1.1, one_mulVec]
        exact ⟨distinguished_field_element_1, cl.2.le ⟨_, inv_mem e, w, monodromy_sup, (matrix_mul_action_eq_comp_apply _ _ _).symm.trans (congrArg (arithmeticAction_1 · w) (by group))⟩⟩)⟩
      beta_reduce at this
      rwa [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec] at this
  exact ⟨r q, r1 q, fun x u => (s u).2.2⟩
omit c

theorem derivation_coordinate_valuation (ch : holds_after_finite_extension.differential_continuity_condition_36) (bounded_aeval_int : absolute_value_hypothesis) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (al : alg_of_size_of_invariant_siegel_quot) (sum_range_mul_projector : local_approximation_bound) (exists_map_of_commuting_action : H.SiegelPolynomialCharts.descent_polynomial_specialization_condition) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2)
    (coordinate_bound_of_growth : F.mv_polynomial_elimination_property) (norm_sq_mul_pow_le_sum_of_squares : analytic_matrix_data.MatrixNorms_1.compact_domain_coordinate_bound) (ta : prime_continuity_condition) (bu : matrix_monoid_bound_of_bounded_traces) (id : minimal_prime_count_and_generator_bounds) : bounded_integer_quantification_condition := by
  intro D l _ M ε s lie_word_functional_list cp d pl y j W ge sum_mul_map_sub_sum my measure_element
  obtain ⟨c, -⟩ := ch D
  have M0 : 0 < M := by omega
  have is_compatible_lie_extension : ∀ i, 0 < M * l ^ i := fun i => mul_pos M0 (pow_pos (Fact.out : l.Prime).pos i)
  have integral_block_form := d.trans (mul_dvd_mul_left M (dvd_pow_self l j.succ_ne_zero))
  obtain ⟨_, θ, 𝒯, hB⟩ := bounded_aeval_int D _ (is_compatible_lie_extension _) integral_block_form
  obtain ⟨K, G⟩ := exists_projective_graded_generators hB
  have symplectic_comparison_of_auxiliary_bounds := symplectic_comparison_of_auxiliary_bounds D _ _ θ 𝒯 (is_compatible_lie_extension _) integral_block_form hB
  have bounded_projection_weight := subspace_divisor_of_decomposition sum_mul_map_sub_sum.1
  have h_loc_23815 := (closed_iff_separated_by_functions.1 bounded_projection_weight.1).1
  have up : ∀ Y, SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) Y → SiegelGeometry.F.Closed_1 D.X {f | ∃ k, D.OrthogonalTripotentDecomposition (M * l ^ (j + 1)) k f} Y := fun Y =>
    Exists.imp fun T => And.imp_left fun a f m => by
      obtain ⟨k, P, p, -, rfl⟩ := a m
      exact ⟨_, map_pow_and_aeval_of_map_mul_right G.transfer_invariant_valuation_predicate G.dyadic_quadratic_valuation_bound.2.2 p⟩
  have hW : SiegelGeometry.F.matrix_domain_condition D.X (exists_valuation_comparison_family θ) W := ⟨(symplectic_comparison_of_auxiliary_bounds W).2 bounded_projection_weight, sum_mul_map_sub_sum.2.1, fun Y Z p q => sum_mul_map_sub_sum.2.2 Y Z (up Y p) (up Z q)⟩
  have local_orbit_comparison : ∀ h ∈ exists_valuation_comparison_family θ, (∃ y ∈ W, h y ≠ 0) → ∀ Z, SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) Z → (∀ y ∈ W, h y ≠ 0 → y ∈ Z) → W ⊆ Z :=
    fun h p ⟨y, q, r⟩ Z u v => (hW.2.2 Z {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} u ⟨_, Set.singleton_subset_iff.2 p, rfl⟩
      fun x m => (ne_or_eq (h x) 0).imp (v x m) fun k => ⟨h_loc_23815 m, fun f e => e ▸ k⟩).resolve_right fun k => r ((k q).2 h rfl)
  have om : ∀ {B T : Set (complex_coordinate_condition D.n ℝ)} {N}, B ⊆ T → mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul N) B ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul N) T := fun e x ⟨γ, p, y, q, r⟩ => ⟨γ, p, y, e q, r⟩
  have step : ∀ B b, D.root_algebra_compatibility B → b ∈ B → B ⊆ W → ∀ α : transform_compatible D.n ℚ, (∃ j' W', valuation_tuple_equivalent D (M * l ^ (j + 1 + j')) W' ∧
      mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (M * l ^ (j + 1))) W' = W ∧ aeval_preserves_congruence D α '' W' ⊆ W) → ∃ γ ∈ D.norm_kronecker_eq_mul (M * l ^ (j + 1)), ∀ x ∈ B, aeval_preserves_congruence D (α * inv_height_bound_iff_mul_mem γ) x ∈ W :=
    fun B b ir m le α ⟨j', W', p, q, r⟩ => (exists_action_mem_subspace cn c (is_compatible_lie_extension _) ir m (le.trans h_loc_23815) (finite_family_of_ordered_iso ordered_family_iso_one) (subspace_divisor_of_decomposition p.1) fun x u =>
      Set.mem_of_eq_of_mem (one_action_eq x) (mem_monomial_closure (h_loc_23815 (le u)) (q.ge (le u)))).imp fun γ e => ⟨e.1, fun x u =>
        r ⟨_, e.2 x u, by rw [paired_matrix_action_mul, eval_mul_arithmetic_action, show exists_positive_trace_ratio 1 *ᵥ x = x from one_action_eq x]⟩⟩
  obtain ⟨B, h, U, evr_100, blm_100, def_100, par_102, ir, polynomial_matrix_data_1, Γ, -, 𝓡, st, complex_coordinate_components, conjugate_matrix_action_bound⟩ := exists_map_of_commuting_action D _ _ θ 𝒯 (is_compatible_lie_extension _) integral_block_form hB W hW
  obtain ⟨-, -, b, combine_algebra_blocks, -⟩ := par_102 _ def_100.choose_spec.1 def_100.choose_spec.2
  obtain ⟨t, sub, lc⟩ := polynomial_matrix_data_1 b combine_algebra_blocks
  have variable_degree_and_coeff_sum_le := evr_100.trans h_loc_23815
  have least : ∀ U' y', B ⊆ D.analytic_sequence_of_auxiliary_hypotheses U' y' → D.analytic_sequence_of_auxiliary_hypotheses U b ⊆ D.analytic_sequence_of_auxiliary_hypotheses U' y' := fun U' y' le x m => ⟨m.1, by_contra fun n => by
    obtain ⟨φ, p, q⟩ := Submodule.exists_le_ker_of_notMem n
    obtain ⟨z, u, e⟩ := H.SiegelPolynomialCharts.exists_adjoint_exp_parameter polynomial_continuity_2 t.1 m
    have := conjugate_matrix_action_bound (fun x => (φ (x - y') : ℝ)) (Set.mem_of_eq_of_mem (funext fun x => by
        rw [LinearMap.pi_apply_eq_sum_univ]; simp [block_mem_lie_algebra_iff]) (sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (sub_mem (complex_coordinate_components i)
      (𝓡.algebraMap_mem (y' i))) (𝓡.algebraMap_mem (φ fun j => if i = j then 1 else 0 : ℝ)))) b
      (fun γ v => ofReal_eq_zero.2 (q (le (st γ v b combine_algebra_blocks)).2)) b combine_algebra_blocks z u 1 (one_mem _)
    rw [one_matrix_action, ← e] at this
    exact p (ofReal_eq_zero.1 this)⟩
  have one : ∀ α U' y', D.OrderedFamilyIso D α → D.lie_subspace_compatible U' y' → (∀ x ∈ B, aeval_preserves_congruence D α x ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (M * l ^ (j + 1))) (D.analytic_sequence_of_auxiliary_hypotheses U' y')) →
      ∃ γ ∈ D.norm_kronecker_eq_mul (M * l ^ (j + 1)), D.analytic_sequence_of_auxiliary_hypotheses U b ⊆ aeval_preserves_congruence D (inv_height_bound_iff_mul_mem γ * α)⁻¹ '' D.analytic_sequence_of_auxiliary_hypotheses U' y' ∧ U ≤ U'.map (inv_height_bound_iff_mul_mem γ * α)⁻¹.mulVecLin :=
    fun α U' y' i n e => by
    obtain ⟨_, ⟨_, ⟨-, γ, u, rfl⟩, rfl⟩, le⟩ := exists_independent_subfamily_span_eq ir combine_algebra_blocks variable_degree_and_coeff_sum_le ((((coordinate_bound_of_growth D U' y' n).1 _ Set.inter_subset_right
      ((isCompact_closedBall (aeval_preserves_congruence D α b) 1).inter_right (lie_norm_bound _ _ _ D.mem).2.2.2.1)).subset (Set.sep_subset _ fun Y =>
        ∃ γ ∈ D.norm_kronecker_eq_mul (M * l ^ (j + 1)), Y = arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U' y')).image fun Y => {x ∈ D.X | exists_positive_trace_ratio α *ᵥ x ∈ Y}) (by
      rintro _ ⟨_, ⟨-, γ, u, rfl⟩, rfl⟩
      obtain ⟨_, p, q⟩ := exists_ring_maps_with_nilpotent_images u n
      exact closed_preimage_mul_vec c (finite_family_of_ordered_iso i) (q ▸ auxiliary_fiber_pullback cn c count_le_succ_height_mul_pi p)) fun f p z => lc f p.1 (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((continuous_const.matrix_mulVec continuous_id :
        Continuous (aeval_preserves_congruence D α)).continuousAt.preimage_mem_nhds (closedBall_mem_nhds (aeval_preserves_congruence D α b) one_pos))] with x p q
      obtain ⟨γ, u, w, monodromy_sup, r⟩ := e x p
      exact z x ⟨_, ⟨_, ⟨⟨⟨γ, (((canonical_heights D _).1 γ).1 u).1, rfl⟩, _, ⟨w, monodromy_sup, r.symm⟩, q, mul_vec_apply_mem_subring i (variable_degree_and_coeff_sum_le p)⟩, γ, u, rfl⟩, rfl⟩,
        variable_degree_and_coeff_sum_le p, w, monodromy_sup, r.symm⟩)
    have i' := ordered_family_iso_mul_1 (congruence_subgroup_decomposition (inv_mem u)) i
    obtain ⟨p, q, -⟩ := group_module_condition_2 D D _ U' y' (ordered_family_iso_inv i') n
    have k := least _ _ fun x v => q.le (let ⟨w, monodromy_sup, r⟩ := (le v).2; ⟨w, monodromy_sup, show aeval_preserves_congruence D _ w = x by
      rw [← inverse_action_action γ w, r, ← eval_mul_arithmetic_action, show exists_positive_trace_ratio α *ᵥ x = aeval_preserves_congruence D α x from rfl, ← paired_matrix_action_mul, ← paired_matrix_action_mul, mul_assoc,
        nonsing_inv_mul _ (is_unit_det_of_ordered_family_iso i'), one_action_eq]⟩)
    exact ⟨γ⁻¹, inv_mem u, k.trans q.ge, ((lie_normalizer_reduction_1 D U b).2 t).2.2 _ _ p k⟩
  by_cases top : U = ⊤
  · obtain ⟨B₁, h₁, U₁, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, h_arg_12977, valuation_extension_of_approximation, local_congruence_of_intertwining⟩ := sum_range_mul_projector D _ _ θ 𝒯 (is_compatible_lie_extension _) integral_block_form hB W hW
    obtain ⟨-, -, b₁, m₁, -⟩ := integer_ring_criterion_of_saturation _ curve_point_vanishing_of_fiber_hypotheses.choose_spec.1 curve_point_vanishing_of_fiber_hypotheses.choose_spec.2
    obtain ⟨γ, u, -, le⟩ := one 1 U₁ b₁ ordered_family_iso_one (valuation_extension_of_approximation _ m₁).1.1 fun x v => Set.mem_of_eq_of_mem (one_action_eq x) (local_orbit_comparison _ c2 curve_point_vanishing_of_fiber_hypotheses _
      (al D _ _ θ 𝒯 (is_compatible_lie_extension _) integral_block_form hB _ _ (valuation_extension_of_approximation _ m₁).1.1).1.1 (fun y p q => om (valuation_extension_of_approximation _ m₁).2 (integer_ring_criterion_of_saturation y p q)) (evr_100 v))
    obtain rfl := (map_ne_zero_of_eval_leading_coeff_ne_zero (ordered_family_iso_inv (ordered_family_iso_mul_1 (congruence_subgroup_decomposition u) ordered_family_iso_one))).2 (top_unique (top.ge.trans le))
    obtain ⟨j₀, dp⟩ := exists_common_iteration_index (B := B₁) cp M0 integral_block_form fun x => by
      obtain ⟨m, a, γ, p, e⟩ := local_congruence_of_intertwining x trivial
      rw [e]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ i, p i, rfl⟩)
    have x1 := c1.trans h_loc_23815
    have cl := orbit_monomial_relations cn c (N := M * l ^ (j + 1 + j₀)) x1
    have s1 : ∀ x ∈ B₁, x ∈ vanishing_of_monomial_relations (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (M * l ^ (j + 1 + j₀))) B₁) := fun x v => mem_monomial_closure (x1 v) (mem_orbit_closure_of_mem v)
    refine differential_comparison_family_transfer (divisor_level_prime_power norm_sq_mul_pow_le_sum_of_squares ta bu id s M0 cp (integral_block_form.trans (mul_dvd_mul_left M (pow_dvd_pow l (Nat.le_add_right _ _)))) cl
      ⟨_, s1 _ m₁⟩ fun e => measure_element (h_loc_23815.antisymm (e.ge.trans (monomial_closure_minimal bounded_projection_weight.1 ((dp _).trans ((om c1).trans bounded_projection_weight.2.le)))))) fun α m => ?_
    obtain ⟨γ, u, e⟩ := step B₁ b₁ h_arg_12977 m₁ c1 α m.2
    obtain ⟨γ', u', e'⟩ := exists_action_mem_subspace cn c (is_compatible_lie_extension _) h_arg_12977 m₁ x1 (finite_family_of_ordered_iso (ordered_family_iso_mul_1 (ordered_family_iso_of_period_isogeny m.1.1) (congruence_subgroup_decomposition u))) cl fun x v => local_orbit_comparison _ c2 curve_point_vanishing_of_fiber_hypotheses _
      ((symplectic_comparison_of_auxiliary_bounds _).2 (orbit_monomial_relations cn c (closed_iff_separated_by_functions.1 cl.1).1)) (fun y p q => mem_monomial_closure (h_loc_23815 p) (om s1 (integer_ring_criterion_of_saturation y p q))) (e x v)
    have un := period_isogeny_mul_inv u' u m.1.1
    replace e' : ∀ x ∈ B₁, aeval_preserves_congruence D (inv_height_bound_iff_mul_mem γ' * α * inv_height_bound_iff_mul_mem γ) x ∈ vanishing_of_monomial_relations (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (M * l ^ (j + 1 + j₀))) B₁) := fun x v => by
      rw [mul_assoc, paired_matrix_action_mul, eval_mul_arithmetic_action]; exact e' x v
    refine ⟨γ', γ, un, Set.image_subset_iff.2 fun x v => mul_vec_mem_vanishing c (finite_family_of_ordered_iso (ordered_family_iso_of_period_isogeny un)) (fun y p => ?_) v⟩
    generalize inv_height_bound_iff_mul_mem γ' * α * inv_height_bound_iff_mul_mem γ = β at un e'
    obtain ⟨i, hi⟩ := (aeval_map_subring (l := l) (‖intermediate_field_of_polynomial_hypotheses ℚ_[l] β‖ * ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] β⁻¹‖) (pow_pos (tendsto_inv_pow_at_top_zero (l := l)) (j + 1 + j₀))).exists
    obtain ⟨δ, o, w, monodromy_sup, rfl⟩ := dp i p
    have uβ := is_unit_det_of_ordered_family_iso (ordered_family_iso_of_period_isogeny un)
    obtain ⟨δ', o', e1⟩ := exists_congruence_lift_1 cp (period_isogeny_mul (period_isogeny_mul un (show inv_height_bound_iff_mul_mem δ ∈ PeriodIsogenyData D l M from mem_period_isogeny_data (Fact.out : l.Prime).pos
        (fib_100.generated_le_of_subset (dvd_mul_right _ _) o))) (doubled_coordinates_bound un)) (j := j + 1 + j₀) (by
      rw [show intermediate_field_of_polynomial_hypotheses ℚ_[l] (β * inv_height_bound_iff_mul_mem δ * β⁻¹) - 1 = intermediate_field_of_polynomial_hypotheses ℚ_[l] β * ((intermediate_field_of_polynomial_hypotheses ℚ_[l] (inv_height_bound_iff_mul_mem δ) - 1) * intermediate_field_of_polynomial_hypotheses ℚ_[l] β⁻¹) by
        rw [sub_mul, mul_sub, one_mul, ← map_mul _ β β⁻¹, mul_nonsing_inv _ uβ, map_one, map_mul, map_mul, mul_assoc]]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (padic_norm_inverse_transform_le_one o).1 (norm_nonneg _))) (norm_nonneg _)).trans ((mul_left_comm _ _ _).trans_le hi.le)))
    exact cl.2.le ⟨δ', o', _, e' w monodromy_sup, show aeval_preserves_congruence D β _ = _ by
      rw [← eval_mul_arithmetic_action, ← eval_mul_arithmetic_action, ← paired_matrix_action_mul, ← paired_matrix_action_mul, e1, nonsing_inv_mul_cancel_right _ _ uβ]⟩
  have h_loc_15792 := local_orbit_comparison _ blm_100 def_100 _ (al D _ _ θ 𝒯 (is_compatible_lie_extension _) integral_block_form hB _ _ t.1).1.1 fun y p q => om sub (par_102 y p q)
  obtain ⟨γ₀, u₀, y₀, m₀, rfl⟩ := h_loc_15792 my
  replace ge := general_position_of_translate pl u₀ m₀.1 ge
  have key : ∀ α ∈ rational_matrix_locus D M ε, (∃ j' W', valuation_tuple_equivalent D (M * l ^ (j + 1 + j')) W' ∧ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul (M * l ^ (j + 1))) W' = W ∧
      aeval_preserves_congruence D α '' W' ⊆ W) → ∃ γ' γ, inv_height_bound_iff_mul_mem γ' * α * inv_height_bound_iff_mul_mem γ ∈ rational_matrix_locus D M ε ∧ aeval_preserves_congruence D (inv_height_bound_iff_mul_mem γ' * α * inv_height_bound_iff_mul_mem γ) y₀ ∈ D.analytic_sequence_of_auxiliary_hypotheses U b ∧
        U.map (inv_height_bound_iff_mul_mem γ' * α * inv_height_bound_iff_mul_mem γ).mulVecLin = U := fun α m a => by
    obtain ⟨γ, u, e⟩ := step B b ir combine_algebra_blocks evr_100 α a
    obtain ⟨γ', u', p, q⟩ := one _ U b (ordered_family_iso_mul_1 (ordered_family_iso_of_period_isogeny m.1) (congruence_subgroup_decomposition u)) t.1 fun x v => h_loc_15792 (e x v)
    have i := ordered_family_iso_of_period_isogeny (period_isogeny_mul_inv u' u m.1)
    rw [← mul_assoc] at p q
    obtain ⟨w, monodromy_sup, e⟩ := p m₀
    exact ⟨γ', γ, minpoly_condition_mul_inv pl u' u m, by rwa [← e, ← paired_matrix_action_mul, mul_nonsing_inv _ (is_unit_det_of_ordered_family_iso i), one_action_eq],
      (congrArg _ (Submodule.eq_of_le_of_finrank_le q (Submodule.finrank_map_le _ _))).trans (map_inv_map_and_map_map_inv i U).1⟩
  by_cases bot : U = ⊥
  · have e : ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U b, x = b := fun x v => sub_eq_zero.1 ((L.mul_vec_mem_of_generators (W := ⊥)).2 (fun a p => by
      rw [show a = 0 from bot.le p]; exact funext fun _ => Rat.cast_zero) v.2)
    exact differential_comparison_family_transfer ge.2.1 fun α m => (key α m.1 m.2).imp fun _ => Exists.imp fun _ a => ⟨a.1, (e _ a.2.1).trans (e _ m₀).symm⟩
  · exact differential_comparison_family_transfer (ge.2.2 U (((lie_normalizer_reduction_1 D U b).2 t).1 _ m₀) bot top) fun α m => (key α m.1 m.2).imp fun _ =>
      Exists.imp fun _ a => ⟨a.1, a.2.2⟩

end finite_scale_index.indexed_polynomial_row.differential_independence_3
