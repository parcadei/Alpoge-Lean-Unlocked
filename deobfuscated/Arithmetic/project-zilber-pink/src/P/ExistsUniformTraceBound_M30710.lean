import P.IntCastMatrixMul_M51058
import P.InvariantSiegelFamily_M39453

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.R.H
export finite_scale_index.smooth_action_condition_1 (BoundedAlgebraicInteger bounded_complex_family analytic_polynomial_condition_4 analytic_growth_hypothesis_1 polynomial_system_condition_28 square_corner_polynomial_hypothesis integral_differential_condition_2 differential_growth_estimate ideal_tuple_condition)
open Matrix Complex IntermediateField
open smooth_action_condition_1.P hiding det star
section
variable {T : ℝ} {k k' : ℕ} {x y : ℂ} {a b c : Type}
theorem bounded_algebraic_integer_star {B : ℝ} (h : BoundedAlgebraicInteger B x) : BoundedAlgebraicInteger B (star x) := smooth_action_condition_1.P.star h
theorem bounded_algebraic_integer_sum [Fintype a] {B B' : ℝ} (f : a → ℂ) (h : ∀ i, BoundedAlgebraicInteger B (f i)) (hc : (Fintype.card a : ℝ) ≤ Real.exp B') :
    BoundedAlgebraicInteger (B' + B) (∑ i, f i) := by simpa using polynomial_expression_bound_map_of_monomials .univ 1 f (fun i _ => h i) (by simpa using hc)
def rational_matrix_bound (T : ℝ) (k : ℕ) (M : Matrix a b ℂ) : Prop := ∀ i j, BoundedAlgebraicInteger (T ^ k) (M i j)
theorem rational_matrix_bound.matrix_reduction_of_auxiliary_bounds {M : Matrix a b ℂ} (h : rational_matrix_bound T k M) : rational_matrix_bound T k Mᴴ := fun _ _ => bounded_algebraic_integer_star (h _ _)
theorem hint (n : ℤ) (h : |(n : ℝ)| ≤ T ^ k) : BoundedAlgebraicInteger (T ^ k) n := int n (by linarith [Real.add_one_le_exp (T ^ k)])
variable (t : 2 ≤ T)
include t
theorem height_linear_forms_le (h : BoundedAlgebraicInteger (T ^ k) x) (l : k ≤ k' := by omega) : BoundedAlgebraicInteger (T ^ k') x := mono h (pow_le_restrict_scalars t l)
theorem rational_matrix_bound.up {M : Matrix a b ℂ} (h : rational_matrix_bound T k M) (l : k ≤ k' := by omega) : rational_matrix_bound T k' M := fun _ _ => height_linear_forms_le t (h _ _) l
theorem mul_comp_group_hom (h : BoundedAlgebraicInteger (T ^ k) x) (h' : BoundedAlgebraicInteger (T ^ k) y) : BoundedAlgebraicInteger (T ^ (k + 1)) (x * y) := mono (mul h h') (ana_101 t k)
theorem ten_101 {p : ℕ} (l : p ≤ T) (h : BoundedAlgebraicInteger (T ^ k) x) : BoundedAlgebraicInteger (T ^ (k + 1)) (x ^ p) :=
  mono (pow h p) (by rw [pow_succ']; exact mul_le_mul_of_nonneg_right l (by positivity))
theorem sum_mul_pow_eq_pow_mul_sum [Fintype a] (l : Fintype.card a ≤ T) {f : a → ℂ} (h : ∀ i, BoundedAlgebraicInteger (T ^ (k + 1)) (f i)) : BoundedAlgebraicInteger (T ^ (k + 2)) (∑ i, f i) :=
  mono (bounded_algebraic_integer_sum (B' := T ^ (k + 1)) f h (by
    linarith [Real.add_one_le_exp (T ^ (k + 1)), le_self_pow₀ (one_le_two.trans t) (k.add_one_ne_zero)])) (ana_101 t _)
theorem log_height_add_le_of_finrank_le (h : BoundedAlgebraicInteger (T ^ (k + 1)) x) (h' : BoundedAlgebraicInteger (T ^ (k + 1)) y) : BoundedAlgebraicInteger (T ^ (k + 2)) (x + y) := by
  simpa using sum_mul_pow_eq_pow_mul_sum t (f := ![x, y]) (by simpa using t) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem rational_matrix_bound.mul [Fintype b] (l : Fintype.card b ≤ T) {M : Matrix a b ℂ} {N : Matrix b c ℂ} (h : rational_matrix_bound T k M) (h' : rational_matrix_bound T k N) :
    rational_matrix_bound T (k + 2) (M * N) := fun _ _ => sum_mul_pow_eq_pow_mul_sum t l fun _ => mul_comp_group_hom t (h _ _) (h' _ _)
theorem rational_matrix_bound.det {r : ℕ} (l : r ≤ T) {M : Matrix (Fin r) (Fin r) ℂ} (h : rational_matrix_bound T (k + 1) M) : BoundedAlgebraicInteger (T ^ (k + 3)) M.det :=
  mono (smooth_action_condition_1.P.det M h) (by
    rw [pow_succ' T (k + 2)]
    exact mul_le_mul l ((add_le_add le_rfl (l.trans (le_self_pow₀ (one_le_two.trans t) (k.add_one_ne_zero)))).trans (ana_101 t _))
      (by positivity) (by linarith))
open scoped ComplexOrder in
theorem kernel_embedding_estimate [Fintype b] (l : Fintype.card b ≤ T) {v : a → b → ℂ} (h : ∀ i j, BoundedAlgebraicInteger (T ^ k) (v i j)) {x : b → ℂ}
    (hx : x ∈ Submodule.span ℂ (Set.range v)) (hi : ∀ j, IsIntegral ℤ (x j)) : ∃ d ≠ 0, BoundedAlgebraicInteger (T ^ (k + 4)) d ∧
      ∀ (w : b → ℂ), (∀ i, IsIntegral ℤ (w ⬝ᵥ v i)) → IsIntegral ℤ (d * w ⬝ᵥ x) := by
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range v)
  choose I hI using f1
  have m : rational_matrix_bound T k (of f) := fun i j => show BoundedAlgebraicInteger _ (f i j) from hI i ▸ h _ j
  have l' := (Submodule.span ℂ (Set.range v)).finrank_le
  rw [Module.finrank_fintype_fun_eq_card] at l'
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (f2.ge hx)
  refine ⟨_, (PosDef.mul_conjTranspose_self (of f) (vecMul_injective_iff.2 map_ring_bifiltration_exp_mul_exp)).det_pos.ne',
    (m.mul t l m.matrix_reduction_of_auxiliary_bounds).det t ((Nat.cast_le.2 l').trans l), fun w hw => ?_⟩
  have e : (of f * (of f)ᴴ).det • u = ((∑ i, u i • f i) ᵥ* (of f)ᴴ) ᵥ* (of f * (of f)ᴴ).adjugate := by
    rw [show ∑ i, u i • f i = u ᵥ* of f from (vecMul_eq_sum u (of f)).symm, vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc,
      mul_adjugate, vecMul_smul, vecMul_one]
  rw [dotProduct_sum, Finset.mul_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, show _ * u i = _ from congrFun e i]
  refine IsIntegral.mul ?_ (hI i ▸ hw _)
  simp only [vecMul, dotProduct]
  refine IsIntegral.sum _ fun j _ => IsIntegral.mul (IsIntegral.sum _ fun s _ => (hi s).mul (m.matrix_reduction_of_auxiliary_bounds _ _).1) ?_
  rw [adjugate_apply]
  refine complex_function_condition_2.det (S := (integralClosure ℤ ℂ).toSubring) fun p q => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [one_mem _, zero_mem _, (m.mul t l m.matrix_reduction_of_auxiliary_bounds _ _).1]
theorem tangent_minor_cross_identity {p q : ℕ} (lp : p ≤ T) (lq : q ≤ T) {c c' C α β α' β' d : ℂ} {f f' : a → ℂ} (i₀ : a) (c0 : c ≠ 0) (h_loc_2249 : c' ≠ 0)
    (h1 : BoundedAlgebraicInteger (T ^ k) α ∧ α ≠ 0 ∧ α ∈ smooth_mollifier_commutator_deriv_bound) (h2 : BoundedAlgebraicInteger (T ^ k) β ∧ β ∈ smooth_mollifier_commutator_deriv_bound) (h3 : BoundedAlgebraicInteger (T ^ k) α') (h4 : BoundedAlgebraicInteger (T ^ k) β' ∧ β' ≠ 0)
    (h5 : BoundedAlgebraicInteger (T ^ k) d ∧ d ≠ 0) (e1 : c * star c * α ^ p = C * β ^ q) (e2 : c' * star c' * α' ^ p = C * β' ^ q)
    (spe_100 : ∀ i, c' * star c * f i ^ p = C * f' i ^ q ∧ IsIntegral ℤ (f i)) (finite_prime_condition_of_max_valuation_diff : f i₀ ∈ smooth_mollifier_commutator_deriv_bound ∧ f' i₀ ∈ smooth_mollifier_commutator_deriv_bound ∧ f' i₀ ≠ 0 ∧
      ideal_tuple_condition (Real.exp (T ^ k) - 1) (f i₀) ∧ ideal_tuple_condition (Real.exp (T ^ k) - 1) (f' i₀))
    (integral_polynomial_hypothesis_of_aux_conditions : ∀ s : ℂ, (∀ i, IsIntegral ℤ (s * f' i)) → IsIntegral ℤ (s * (d * β))) :
    ∃ e ≠ 0, BoundedAlgebraicInteger (T ^ (k + 3)) e ∧ BoundedAlgebraicInteger (T ^ (k + 3)) (e * (c / c')) := by
  have s0 := star_ne_zero.2 c0
  have h_loc_22890 := star_ne_zero.2 h_loc_2249
  have tez_100 : ∀ i, C / (c' * star c) * f' i ^ q = f i ^ p := fun i => by rw [div_mul_eq_mul_div, ← (spe_100 i).1]; field_simp
  have twm_100 : C / (c' * star c) * β ^ q = c / c' * α ^ p := by rw [div_mul_eq_mul_div, ← e1]; field_simp
  have analytic_tensor_entry : c / c' ∈ smooth_mollifier_commutator_deriv_bound := by
    rw [← div_eq_iff (pow_ne_zero p h1.2.1), (eq_div_iff (pow_ne_zero q finite_prime_condition_of_max_valuation_diff.2.2.1)).2 (tez_100 i₀)] at twm_100
    exact twm_100 ▸ div_mem (mul_mem (div_mem (pow_mem finite_prime_condition_of_max_valuation_diff.1 p) (pow_mem finite_prime_condition_of_max_valuation_diff.2.1 q)) (pow_mem h2.2 q)) (pow_mem h1.2.2 p)
  have invariant_period_coefficient : IsIntegral ℤ (C / (c' * star c) * (d * β) ^ q) := by
    obtain rfl | q0 := q.eq_zero_or_pos
    · have := (spe_100 i₀).2.pow p
      rwa [← tez_100, pow_zero, ← pow_zero (d * β)] at this
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (C / (c' * star c)) q0
    rw [← hs, ← mul_pow]
    exact (integral_polynomial_hypothesis_of_aux_conditions s fun i => IsIntegral.of_pow q0 (by rw [mul_pow, hs, tez_100]; exact (spe_100 i).2.pow p)).pow q
  have z : ∀ {x y : ℂ}, BoundedAlgebraicInteger (T ^ k) x → BoundedAlgebraicInteger (T ^ k) y → BoundedAlgebraicInteger (T ^ (k + 3)) (d ^ q * x ^ p * y ^ q) := fun a b =>
    mul_comp_group_hom t (mul_comp_group_hom t (ten_101 t lq h5.1) (ten_101 t lp a)) (height_linear_forms_le t (ten_101 t lq b))
  refine ⟨_, by simp [h1.2.1, h4.2, h5.2], z h1.1 h4.1, ?_, fun σ => ?_, .inr ?_⟩
  · convert invariant_period_coefficient.mul (h4.1.1.pow q) using 1
    linear_combination -d ^ q * β' ^ q * twm_100
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 ?_
    rw [map_mul, norm_mul, mul_pow, norm_automorphism_sq_eq_norm_product analytic_tensor_entry, sq, mul_assoc ‖_‖, ← norm_mul, ← map_mul, sq,
      show d ^ q * α ^ p * β' ^ q * (c / c' * star (c / c')) = d ^ q * α' ^ p * β ^ q by
        rw [star_div₀]
        field_simp
        linear_combination d ^ q * β' ^ q * e1 - d ^ q * β ^ q * e2]
    exact mul_le_mul ((z h1.1 h4.1).2 σ) ((z h3 h2.1).2 σ) (norm_nonneg _) (Real.exp_pos _).le
  have evr_100 := one_le_pow₀ (n := k) (one_le_two.trans t)
  have exi_122 := zero_le_one.trans evr_100
  obtain ⟨L, l1, exists_square_decomposition_of_quartic⟩ := smooth_action_condition_1.exists_common_level_field (x := Real.exp (T ^ k) - 1) .univ (f := ![d, β', β, f i₀, f' i₀]) fun i _ => by
    fin_cases i
    exacts [h5.1.coefficient_bound_of_algebraic_independence exi_122, h4.1.coefficient_bound_of_algebraic_independence exi_122, h2.1.coefficient_bound_of_algebraic_independence exi_122, finite_prime_condition_of_max_valuation_diff.2.2.2.1, finite_prime_condition_of_max_valuation_diff.2.2.2.2]
  replace exists_square_decomposition_of_quartic := fun i => exists_square_decomposition_of_quartic i (Finset.mem_univ i)
  refine ⟨L, l1.mono ((smooth_action_condition_1.analytic_matrix_criterion exi_122 zero_le_four (by rw [Finset.card_fin]; push_cast; linarith [Real.add_one_le_exp 4])).trans
    (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)), ?_⟩
  · rw [pow_add]; nlinarith [pow_le_pow_left₀ zero_le_two t 3]
  rw [(eq_div_iff (pow_ne_zero q finite_prime_condition_of_max_valuation_diff.2.2.1)).2 (tez_100 i₀)] at twm_100
  rw [show d ^ q * α ^ p * β' ^ q * (c / c') = d ^ q * β' ^ q * (c / c' * α ^ p) by ring, ← twm_100]
  exact mul_mem (mul_mem (pow_mem (exists_square_decomposition_of_quartic 0) q) (pow_mem (exists_square_decomposition_of_quartic 1) q)) (mul_mem (div_mem (pow_mem (exists_square_decomposition_of_quartic 3) p) (pow_mem (exists_square_decomposition_of_quartic 4) q)) (pow_mem (exists_square_decomposition_of_quartic 2) q))
end
end finite_scale_index.polynomial_differentiation_condition_1.R.H
namespace finite_scale_index.polynomial_differentiation_condition_1.R.H
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 real_matrix_inv_mul to_real_of_int up)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients gram_det_reassociate coefficient_bound_of_algebraic_independence E exists_computable_bound)
open RationalBoxApproximation (projection_inverse_identities)
open W (GermExpressionBound)
open finite_scale_index.polynomial_differentiation_condition_1.T (map_pow_and_aeval_of_map_mul_right)
variable {D : IsHypersurfacePresentation} {g B : ℕ} {q : ℚ} {l : transform_compatible D.n ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x y v : complex_coordinate_condition D.n ℝ} {ξ : complex_coordinate_condition D.n ℂ}
  {σ : WittCoordinateLift g} {T : ℝ} {B₀ : DifferentialGeneratingSystem D.L D.y₀}
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def WeightedIrreducibilityBounds (T : ℝ) (P P' : Matrix ι ι ℤ) (H : Matrix ι ι ℂ) : Prop := complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring H ∧
  ∃ d : ℕ, 0 < d ∧ d ≤ T ∧ rational_matrix_bound T 1 ((d : ℂ) • (not_mem_of_residue_relations P' * H * not_mem_of_residue_relations P))
end
theorem uniform_integral_matrix_bound (sp : analytic_polynomial_condition_4) (n : ℕ) : ∃ c : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (real_matrix_of_int '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (real_matrix_of_int u)ᵀ * Q = -(Q * real_matrix_of_int u)) →
    WeightedIrreducibilityBounds (T ^ c) P P' (I • exists_nonzero_twisted_power_sum A) := by
  obtain ⟨c₀, sp⟩ := eventually_norm_sub_fderiv_le_second_variable sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : real_matrix_of_int P * real_matrix_of_int P' = 1 := by rw [← real_matrix_of_int_mul_3, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, real_matrix_of_int ((P' * u * P).submatrix ε ε) = (real_matrix_of_int P' * real_matrix_of_int u * real_matrix_of_int P).submatrix ε ε := fun u => by
    rw [← real_matrix_of_int_mul_3, ← real_matrix_of_int_mul_3]; rfl
  have polynomial_family_relation_of_det_bound : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((real_matrix_of_int P)ᴴ * Q * real_matrix_of_int P).submatrix ε ε) ((real_matrix_of_int P' * A * real_matrix_of_int P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine polynomial_family_relation_of_det_bound ?_
      linear_combination (norm := noncomm_ring) real_matrix_of_int P' * (hA + A * e' * A * real_matrix_of_int P * real_matrix_of_int P' * A + A * A * e' * A) * real_matrix_of_int P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (real_matrix_of_int P) ∘ₗ
      LinearMap.mulLeft ℝ (real_matrix_of_int P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine polynomial_family_relation_of_det_bound ?_
        linear_combination (norm := noncomm_ring) (real_matrix_of_int P)ᵀ * ((hU u m).2.2 + (real_matrix_of_int u)ᵀ * e2 * Q + Q * e' * real_matrix_of_int u) * real_matrix_of_int P)
  have mul_106 : ∀ i j, (not_mem_of_residue_relations P' * I • exists_nonzero_twisted_power_sum A * not_mem_of_residue_relations P) i j = I * (real_matrix_of_int P' * A * real_matrix_of_int P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← SiegelGeometry.number_field_prime_condition_16.transform_eq_complexification, ← SiegelGeometry.number_field_prime_condition_16.transform_eq_complexification,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (pow_le_restrict_scalars t (by omega))), fun i j => ?_⟩
  · convert ((int_matrix_mem_subring _ P).mul (show complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring _ from fun i j => (mul_106 i j).symm ▸ mem_of_all_conjugates_imaginary (d2 _ _).2)).mul (int_matrix_mem_subring _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (not_mem_of_residue_relations P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, mul_106, pow_one]
    exact smooth_action_condition_1.P.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((map_pow_and_aeval_of_map_mul_right _ _ t).trans (pow_le_restrict_scalars t (by omega))))
theorem exists_nonzero_specialization_factor (pow_100 : SiegelGeometry.valuation_reduction_principle) (nu : finite_fiber_closure) (derivative_transformed_section : adjoint_differential_measure_condition) (mem_span_bounded_kernel_vectors : power_series_evaluation_valuation_condition) (sp : analytic_polynomial_condition_4) : uniform_analytic_principle fun c q D _ l r τ B => ∃ m V R, IntegralMatrixRealization l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), GermExpressionBound D Z y → ∃ P δ, ProjectiveLatticeEmbedding D τ y T P δ ∧
      WeightedIrreducibilityBounds T P.1 P⁻¹.1 (corrected_block_apply D.L (block_mem_lie_algebra_iff y)) ∧ WeightedIrreducibilityBounds T δ⁻¹.1 δ.1 (I • exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (τ y))) := fun n g q => by
  obtain ⟨c, integer_matrix_certificate_spec⟩ := integer_matrix_certificate_spec pow_100 derivative_transformed_section n g q
  obtain ⟨c', tr⟩ := tor nu mem_span_bounded_kernel_vectors n
  obtain ⟨c₁, sp⟩ := uniform_integral_matrix_bound sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h => ?_⟩
  obtain ⟨m, V, R, z, integer_matrix_certificate_spec⟩ := integer_matrix_certificate_spec D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩, integer_matrix_certificate_spec⟩ := integer_matrix_certificate_spec Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have exists_square_decomposition_of_quartic := (pow_mul _ _ _).ge.trans ((pow_le_restrict_scalars t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have local_congruence_of_intertwining : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, WeightedIrreducibilityBounds ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      WeightedIrreducibilityBounds T' P P' H := fun ⟨a, d, evr_100, blm_100, def_100⟩ => ⟨a, d, evr_100, blm_100.trans exists_square_decomposition_of_quartic, fun i j => smooth_action_condition_1.P.mono (def_100 i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, integral_base_of_positive_level.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, integer_matrix_certificate_spec⟩ := integer_matrix_certificate_spec y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 matrix_submodule_bound_combined integer_matrix_certificate_spec.hP
  obtain ⟨U', u1, mem_subfield_of_algebraic_sequence⟩ := exists_integral_orbit_realization h z hy u t t2 integral_base_of_positive_level
  obtain ⟨derivation_coordinate_eq_sum, -, deriv_eq_sub_base_value, -⟩ := (coefficient_norm_estimate g).1 _ (exists_combined_theta_data h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, integer_matrix_certificate_spec.mono (by linarith) l1, ?_, local_congruence_of_intertwining (sp _ _ _ U' _ _ _ (by simp) t' (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ) deriv_eq_sub_base_value
    (by rw [pow_three, derivation_coordinate_eq_sum, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (mem_subfield_of_algebraic_sequence A a).2.2.2, ?_⟩)⟩
  · rw [corrected_block_apply, ad_complexification]
    refine local_congruence_of_intertwining (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (fiber_matrix_pos_def (mem_homogeneous_system_1 hy.1)) (mem_homogeneous_system_1 hy.1).1
      (Submodule.mem_comap (f := matrix_to_derivation_polynomial D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (map_ad_int_eq_real a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, le_one_sub_inv_mul⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (scalar_tower_polynomial_comparison hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (integer_matrix_certificate_spec.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (pow_le_restrict_scalars t (by nlinarith))
      rw [cast_mul_vec, show (ad D.L ℤ a).map _ = _ from (map_ad_int_eq_real a).symm]
      exact (cs _ _).1.trans (mul_le_pow_add_of_le_pow t a3 ((integer_matrix_certificate_spec.hP j).trans_eq (pow_one T).symm) (quadratic_forms_bound hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact real_matrix_of_int_injective (by rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3, ← map_ad_int_eq_real, ← map_ad_int_eq_real, ← sub_eq_zero, ← ad_mul_vec_eq_commutator, le_one_sub_inv_mul a' m', ad_zero_2])
    · have := ad_mul_vec_eq_commutator (L := D.L) y (projective_line_zero_count a)
      rw [a2, ad_zero_2] at this
      rw [← map_ad_int_eq_real, finite_scale_index.L.finite_type_of_open_fiber_point, affine_map_intertwines]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (scaled_mul_mem_filtration D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        transpose_ad_mul_eq_neg_mul_ad (L := D.L) (projective_line_zero_count a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := integer_matrix_certificate_spec.hA _ (mem_subfield_of_algebraic_sequence A a).1 i j
    rw [← real_matrix_of_int_mul_3, ← real_matrix_of_int_mul_3, real_matrix_descent_eq_int_cast (exists_combined_theta_data h hy) (mem_subfield_of_algebraic_sequence A a).1 (mem_subfield_of_algebraic_sequence A a).2.1] at this
    exact abs_le_pow_of_sq_le t (this.trans ((mul_le_mul_of_nonneg_left (mem_subfield_of_algebraic_sequence A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (pow_le_restrict_scalars t (by omega)))))
  · have : _ = _ := (mem_subfield_of_algebraic_sequence A a).1
    rw [SiegelGeometry.finite_type_of_open_fiber_point]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * complex_of_rooted_direction_system (τ y) - J (Fin g) ℝ * (mem_subfield_of_algebraic_sequence A a).2.1
end finite_scale_index.polynomial_differentiation_condition_1.R.H
namespace finite_scale_index.polynomial_differentiation_condition_1.R.H
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open RationalBoxApproximation (projection_inverse_identities)
open W (GermExpressionBound)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 real_matrix_inv_mul)
variable {D : IsHypersurfacePresentation} {g B : ℕ} {q : ℚ} {l : transform_compatible D.n ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x y : complex_coordinate_condition D.n ℝ} {B₀ : DifferentialGeneratingSystem D.L D.y₀}
  {T : ℝ} {σ : WittCoordinateLift g}
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {P P' : Matrix ι ι ℤ} {H : Matrix ι ι ℂ}
theorem proj_comp_smul_add (s : WeightedIrreducibilityBounds T P P' H) (e : P * P' = 1) : ∃ d : ℕ, 0 < d ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
    rational_matrix_bound T' 4 ((2 * d ^ 2 : ℂ) • (not_mem_of_residue_relations P' * algebra_transform_2 H * not_mem_of_residue_relations P)) ∧ rational_matrix_bound T' 4 ((2 * d ^ 2 : ℂ) • (not_mem_of_residue_relations P' * algebra_transform_1 H * not_mem_of_residue_relations P)) := by
  obtain ⟨-, d, d0, d1, d2⟩ := s
  refine ⟨d, d0, fun T' k t c => ?_⟩
  replace d2 : rational_matrix_bound T' 1 _ := fun i j => smooth_action_condition_1.P.mono (d2 i j) (by rwa [pow_one, pow_one])
  have e' : not_mem_of_residue_relations P * not_mem_of_residue_relations P' = 1 := by rw [← map_mul, e, map_one]
  have a : ∀ n : ℤ, |(n : ℝ)| ≤ T' ^ 1 → rational_matrix_bound T' 4 (_ * _ + (n : ℂ) • _) := fun n h i j =>
    log_height_add_le_of_finrank_le t (d2.mul t c d2 i j) (height_linear_forms_le t (mul_comp_group_hom t (hint n h) (d2 i j)))
  rw [← algebra_transform_conjugate_1 e', ← algebra_transform_conjugate e']
  generalize not_mem_of_residue_relations P' * H * not_mem_of_residue_relations P = X at a
  constructor
  · convert a (-d) (by simpa using d1.trans k) using 1
    rw [algebra_transform_2]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
  · convert a d (by simpa using d1.trans k) using 1
    rw [algebra_transform_1]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
theorem exists_homogeneous_of_bounded_polynomial {F : Matrix ι d ℂ} {L : Matrix d ι ℂ} (h : (L * F).det ≠ 0) (p : algebra_transform_2 H = F * ((L * F)⁻¹ * L)) (s : WeightedIrreducibilityBounds T P P' H) (e : P * P' = 1) :
    ∃ U : Matrix d d ℂ, U.det ≠ 0 ∧ complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring (F * U) ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
      rational_matrix_bound T' 4 (not_mem_of_residue_relations P' * (F * U)) := by
  obtain ⟨d, d0, k⟩ := proj_comp_smul_add s e
  obtain ⟨I, hI⟩ := exists_independent_test_columns (L := L * not_mem_of_residue_relations P) (F := not_mem_of_residue_relations P' * F) (by rwa [Matrix.mul_assoc, matrix_mul_cancel_of_mul_eq_one e])
  have a : F * ((2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * not_mem_of_residue_relations P).submatrix id I)) = (2 * d ^ 2 : ℂ) • (algebra_transform_2 H * not_mem_of_residue_relations P).submatrix id I := by
    rw [Matrix.mul_smul, p, Matrix.mul_assoc, Matrix.mul_assoc]; rfl
  refine ⟨(2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * not_mem_of_residue_relations P).submatrix id I), by simp [hI, h, d0.ne'], ?_, fun T' shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection i j => ?_⟩ <;> rw [a]
  · exact fun i j => mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem (natCast_mem _ d) 2)) ((subring_transform_condition s.1).mul (int_matrix_mem_subring _ P) _ _)
  rw [Matrix.mul_smul]
  exact (Matrix.mul_assoc (not_mem_of_residue_relations P') (algebra_transform_2 H) (not_mem_of_residue_relations P) ▸ (k T' shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection).1 :) i (I j)
theorem rational_matrix_bound.is_integrally_closed_mv_polynomial_fin {k : ℕ} {G : Matrix ι d ℂ} (h : rational_matrix_bound T k (not_mem_of_residue_relations P' * G)) (e : P * P' = 1) : complex_function_condition_2 is_integrally_closed_mv_polynomial_fin G :=
  matrix_mul_cancel_of_mul_eq_one (M := G) e ▸ (int_matrix_mem_subring _ P).mul fun i j => (h i j).1
theorem exi_114 {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : rational_matrix_bound T 4 (not_mem_of_residue_relations P' * G)) {M : Matrix (Fin e) ι ℂ} (m : rational_matrix_bound T 6 (M * not_mem_of_residue_relations P)) : BoundedAlgebraicInteger (T ^ 10) (M * G).det := by
  rw [← matrix_mul_cancel_of_mul_eq_one (M := G) p, ← Matrix.mul_assoc]
  exact (m.mul t c (h.up t)).det t c'
theorem rational_matrix_product_estimate {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {Q Q' : Matrix ι ι ℤ} (p' : Q * Q' = 1)
    {G G' : Matrix ι (Fin e) ℂ} (h : rational_matrix_bound T 4 (not_mem_of_residue_relations P' * G)) (h' : rational_matrix_bound T 4 (not_mem_of_residue_relations Q' * G')) (K : Matrix ι ι ℤ) :
    ideal_tuple_condition (Real.exp (T ^ 19) - 1) (Gᴴ * not_mem_of_residue_relations K * G').det := by
  have t0 := zero_le_two.trans t
  obtain ⟨L, l1, exists_square_decomposition_of_quartic⟩ := smooth_action_condition_1.exists_level_field_containing_values (B' := T ^ 4) .univ (f := Sum.elim (fun x : ι × Fin e => star ((not_mem_of_residue_relations P' * G) x.1 x.2))
    fun x : ι × Fin e => (not_mem_of_residue_relations Q' * G') x.1 x.2) (fun x _ => x.rec (fun _ => bounded_algebraic_integer_star (h _ _)) fun _ => h' _ _) (by positivity) (by positivity) (by
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
      linarith [mul_le_mul c c' e.cast_nonneg t0, ana_101 t 2, pow_le_restrict_scalars t (show 2 + 1 ≤ 4 by omega), smooth_action_condition_1.exists_separating_vanishing_polynomial (T ^ 4), sq T])
  refine ⟨L, l1.mono (sub_le_sub_right (Real.exp_le_exp.2 ((ana_101 t 4).trans (pow_le_restrict_scalars t (by omega)))) 1), ?_⟩
  rw [← matrix_mul_cancel_of_mul_eq_one (M := G) p, ← matrix_mul_cancel_of_mul_eq_one (M := G') p', conjTranspose_mul]
  exact complex_function_condition_2.det (S := L.toSubring) (((complex_function_condition_2.mul (fun i j => exists_square_decomposition_of_quartic (.inl (j, i)) (Finset.mem_univ _)) fun i j =>
    Set.mem_of_eq_of_mem (star_intCast (R := ℂ) (P j i)) (intCast_mem L.toSubring (P j i))).mul (int_matrix_mem_subring _ K)).mul
      ((int_matrix_mem_subring _ Q).mul fun i j => exists_square_decomposition_of_quartic (.inr (i, j)) (Finset.mem_univ _)))
theorem bounded_algebraic_integer_of_matrix_bounds {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : rational_matrix_bound T 4 (not_mem_of_residue_relations P' * G)) {K : Matrix ι ι ℤ} (k : ∀ i j, |((Pᵀ * (K * P)) i j : ℝ)| ≤ T ^ 1) : BoundedAlgebraicInteger (T ^ 19) (Gᴴ * not_mem_of_residue_relations K * G).det :=
  height_linear_forms_le t (exi_114 t c c' p h (by
    convert h.matrix_reduction_of_auxiliary_bounds.mul t c (rational_matrix_bound.up t (M := not_mem_of_residue_relations (Pᵀ * (K * P))) fun i j => hint _ (k i j)) using 1
    rw [map_mul, map_mul, ← Matrix.mul_assoc, SiegelGeometry.number_field_prime_condition_16.complexify_transpose_1, ← conj_transpose_cast_int, ← conjTranspose_mul, matrix_mul_cancel_of_mul_eq_one p, Matrix.mul_assoc]))
end
theorem lattice_estimate_of_iterate_growth (h : IterateGrowthBounds D l r τ B q) {m V R} (z : IntegralMatrixRealization l r m V R) (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) {P δ} (k : ProjectiveLatticeEmbedding D τ x T P δ)
    (s : WeightedIrreducibilityBounds T P.1 P⁻¹.1 (corrected_block_apply D.L (block_mem_lie_algebra_iff x))) (t : 2 ≤ T) (t1 : D.n ≤ T) (t2 : m ≤ T) (matrix_submodule_bound_combined : B + q ≤ T) : ∃ Ξ : transform_compatible D.n ℂ,
      (∀ ξ, (exists_equivariant_coordinate_algebra l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ) ↔ ∃ a, Ξ *ᵥ a = ξ) ∧ (∀ a : complex_coordinate_condition D.n ℕ, complex_function_condition_2 is_integrally_closed_mv_polynomial_fin (D.e2 (Ξ *ᵥ fun i => a i))) ∧
      ∀ i, rational_matrix_bound T 8 (not_mem_of_residue_relations δ.1 * is_analytic_over_of_involution_preserving r (Ξᵀ i) * not_mem_of_residue_relations δ⁻¹.1) := by
  obtain ⟨d, d0, a⟩ := proj_comp_smul_add s P.mul_inv
  replace a := (a T le_rfl t (by simpa using t1)).2
  have e : not_mem_of_residue_relations V * (not_mem_of_residue_relations P.1 * ((2 * d ^ 2 : ℂ) • (not_mem_of_residue_relations P⁻¹.1 * algebra_transform_1 (corrected_block_apply D.L (block_mem_lie_algebra_iff x)) * not_mem_of_residue_relations P.1))) =
      (2 * d ^ 2 * m : ℂ) • ((1 + exists_equivariant_coordinate_algebra l) * D.pm x * not_mem_of_residue_relations P.1) := by
    rw [mul_smul_comm, mul_assoc, matrix_mul_cancel_of_mul_eq_one P.mul_inv, ← pm_eq_coordinate_eval, ← SiegelGeometry.number_field_prime_condition_16.transform_eq_complexification V, show SiegelGeometry.number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over V = _ from z.hV, Nat.cast_smul_eq_nsmul,
      map_nsmul, map_add, map_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm, mul_comm (m : ℂ), mul_assoc (1 + exists_equivariant_coordinate_algebra l)]
    rfl
  generalize (2 * d ^ 2 : ℂ) • (not_mem_of_residue_relations P⁻¹.1 * algebra_transform_1 (corrected_block_apply D.L (block_mem_lie_algebra_iff x)) * not_mem_of_residue_relations P.1) = Y at a e
  have c := (exists_graded_family_model h).pm (m := D.mem) (m' := D.mem) x
  have exists_square_decomposition_of_quartic := (exists_graded_family_model h).aeval_tower_eq_eval_map
  have ite_101 := projection_idempotent_1 (mem_homogeneous_system_1 hx.1)
  rw [hx.2, A.Is.lie_target_unique] at c
  refine ⟨(2 * m : ℂ) • (not_mem_of_residue_relations V * (not_mem_of_residue_relations P.1 * Y)), fun ξ => ⟨fun ⟨f1, f2⟩ => ⟨(2 * m * (2 * d ^ 2 * m) * 2 : ℂ)⁻¹ • not_mem_of_residue_relations P⁻¹.1 *ᵥ ξ, ?_⟩, ?_⟩,
    fun a' => ?_, fun i => ?_⟩
  · rw [e, smul_smul, smul_mulVec, mulVec_smul, mulVec_mulVec, mul_assoc _ (not_mem_of_residue_relations P.1), ← map_mul, P.mul_inv, map_one, mul_one,
      ← mulVec_mulVec, f2, add_mulVec, one_mulVec, f1, ← two_smul ℂ, smul_comm, smul_smul _ (2 : ℂ), inv_smul_smul₀]
    simp [d0.ne', z.m0.ne']
  · rintro ⟨a, rfl⟩
    rw [e, smul_smul, mulVec_mulVec, mulVec_mulVec, mul_smul_comm, mul_smul_comm]
    constructor <;> congr 2
    · linear_combination (norm := noncomm_ring) exists_square_decomposition_of_quartic * D.pm x * not_mem_of_residue_relations P.1
    · linear_combination (norm := noncomm_ring) (ite_101 + c * exists_equivariant_coordinate_algebra l * D.pm x + exists_equivariant_coordinate_algebra l * D.pm x * exists_square_decomposition_of_quartic * D.pm x + exists_equivariant_coordinate_algebra l * ite_101) * not_mem_of_residue_relations P.1
  · have mixed_anticommutator_eq_scaled_delta : complex_function_condition_2 is_integrally_closed_mv_polynomial_fin (ad D.L ℂ (((m : ℂ) • (not_mem_of_residue_relations V * (not_mem_of_residue_relations P.1 * Y))) *ᵥ fun i => a' i)) := fun i j => by
      rw [ad, Matrix.sum_apply]
      refine sum_mem fun k _ => mul_mem ?_ (intCast_mem _ _)
      rw [mulVec, dotProduct]
      exact sum_mem fun s _ => mul_mem (mul_mem (natCast_mem _ m) ((int_matrix_mem_subring is_integrally_closed_mv_polynomial_fin V).mul ((int_matrix_mem_subring _ P.1).mul
        fun i j => (a i j).1) k s)) (natCast_mem _ _)
    rw [mul_smul, smul_mulVec, IsHypersurfacePresentation.e2, ad_smul_of_comm_ring]
    generalize ad D.L ℂ _ = X at mixed_anticommutator_eq_scaled_delta
    rw [show 1 + (2 : ℂ) • X + (2 : ℂ)⁻¹ • ((2 : ℂ) • X) ^ 2 = not_mem_of_residue_relations 1 + (X + X) + (X * X + X * X) by rw [map_one]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)]
    exact fun i j => add_mem (add_mem (int_matrix_mem_subring _ 1 i j) (add_mem (mixed_anticommutator_eq_scaled_delta i j) (mixed_anticommutator_eq_scaled_delta i j))) (add_mem (mixed_anticommutator_eq_scaled_delta.mul mixed_anticommutator_eq_scaled_delta i j) (mixed_anticommutator_eq_scaled_delta.mul mixed_anticommutator_eq_scaled_delta i j))
  · have y2 : not_mem_of_residue_relations δ.1 * is_analytic_over_of_involution_preserving r (((2 * m : ℂ) • (not_mem_of_residue_relations V * (not_mem_of_residue_relations P.1 * Y)))ᵀ i) * not_mem_of_residue_relations δ⁻¹.1 =
        ∑ j, (2 * Y j i) • not_mem_of_residue_relations (δ.1 * sum_mul_vec_smul R (V *ᵥ P.1ᵀ j) * δ⁻¹.1) := by
      rw [show ((2 * m : ℂ) • (not_mem_of_residue_relations V * (not_mem_of_residue_relations P.1 * Y)))ᵀ i = ∑ j, (2 * Y j i) • block_mem_lie_algebra_iff ((m : ℝ) • projective_line_zero_count (V *ᵥ P.1ᵀ j)) from funext fun s => by
        rw [← mul_assoc, ← map_mul, transpose_apply, Matrix.smul_apply, mul_apply, Finset.smul_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [SiegelGeometry.number_field_prime_condition_16.complexify_quadratic_matrix_apply, show (V * P.1) s j = (V *ᵥ P.1ᵀ j) s from rfl]
          simp only [block_mem_lie_algebra_iff, projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring,
        map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, ← complexify_linear_combination, map_smul, ← z.hR, map_mul, map_mul, mul_smul_comm, smul_mul_assoc, ← SiegelGeometry.number_field_prime_condition_16.transform_eq_complexification (sum_mul_vec_smul _ _)]; rfl
    intro u v
    rw [y2, Matrix.sum_apply]
    refine height_linear_forms_le t (sum_mul_pow_eq_pow_mul_sum t (by simpa using t1) fun j =>
      mul_comp_group_hom t (mul_comp_group_hom t (height_linear_forms_le t (hint (k := 1) 2 (by simpa using t))) (a j i)) (hint _ (abs_le_pow_of_sq_le t ?_)))
    obtain ⟨f1, f2⟩ := z.exists_base_coordinates_of_galois_stable_line h hx (P.1ᵀ j)
    obtain ⟨map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := z.sum_sq_norm_inner_matrix_mul_vec_eq h hx f1
    have := k.hA _ map_ring_bifiltration_exp_mul_exp u v
    have n0 := quadratic_forms_bound hx.1 (projective_line_zero_count (P.1ᵀ j))
    have n1 := quadratic_forms_bound hx.1 (projective_line_zero_count (V *ᵥ P.1ᵀ j))
    rw [← real_matrix_of_int_mul_3, ← real_matrix_of_int_mul_3] at this
    refine this.trans (le_trans ?_ (pow_le_restrict_scalars t (k := 9) (by omega)))
    calc _ ≤ T * (T * (T ^ 2 * (T ^ 2 * (T ^ 2 * T)))) := by
          gcongr
          refine lie_bracket_matrix_intertwine.trans ?_
          gcongr
          refine f2.trans ?_
          gcongr
          exacts [by nlinarith, k.hP j]
      _ = _ := by ring
theorem analytic_polynomial_condition_of_reduction (k : zilber_pink_height_conjecture) (pow_100 : SiegelGeometry.valuation_reduction_principle) : finite_fiber_closure → adjoint_differential_measure_condition → power_series_evaluation_valuation_condition → wronskian_bounded_approximation → differential_valuation_condition_5 → analytic_polynomial_condition_4 → polynomial_analyticity_condition → analytic_growth_hypothesis_1 := fun nu derivative_transformed_section mem_span_bounded_kernel_vectors exists_rational_intertwiner_of_weight_vanishing norm_lt_one_of_trace_bounds sp _ p b n g q => by
  obtain ⟨c₁, sc⟩ := exists_nonzero_specialization_factor pow_100 nu derivative_transformed_section mem_span_bounded_kernel_vectors sp n g q
  obtain ⟨c₂, st⟩ := uniform_bounds_of_certificates exists_rational_intertwiner_of_weight_vanishing norm_lt_one_of_trace_bounds n g q
  obtain ⟨_, -, nu⟩ := nu n
  obtain ⟨c, e1, e2, spe_100⟩ : ∃ c, (c₂ + 1 + 1) * c₁ ≤ c ∧ c₁ ≤ c ∧ n + (g + g) + p + b + (g + g) ^ g + 23 ≤ c :=
    ⟨_, Nat.le_add_right _ (c₁ + (n + (g + g) + p + b + (g + g) ^ g + 23)), by omega, by omega⟩
  refine ⟨c, fun D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h 𝒥 B₀ hB ⟨⟨a, _⟩, ⟨C, C0, e⟩, _⟩ => ?_⟩
  obtain e | ⟨x, hx⟩ := (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)).eq_empty_or_nonempty
  · exact ⟨1, one_ne_zero, fun T y f s => (e.le ⟨s.1.1, f⟩).elim⟩
  obtain ⟨C, P⟩ := exists_generated_degree_bound_1 h hB k a C0 e
  obtain ⟨x, hx, Z, rational_matrix_subspace_power_bounds, variable_degree_and_coeff_le⟩ := st D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h x hx
  obtain ⟨m, V, R, z, sc⟩ := sc D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h
  have g2 := fun y hy => derivation_mul_period_eq_zero (disjoint_average_norm_dist_bounds (τ y)) (τ y) ▸ det_sub_conj_ne_zero (exists_combined_theta_data h hy)
  obtain ⟨P', δ', k', s1', s2'⟩ := (sc Z _ le_rfl).2 x hx variable_degree_and_coeff_le
  obtain ⟨U', h_loc_12120, h_mem_471, h_le_3050⟩ := exists_homogeneous_of_bounded_polynomial (projection_gram_det_ne_zero_and hB hx.1).1 ((hypersurface_evaluation_eq D x).symm.trans (projection_gram_det_ne_zero_and hB hx.1).2) s1' P'.mul_inv
  obtain ⟨W', h_le_5032, h_loc_14471, h_le_6198⟩ := exists_homogeneous_of_bounded_polynomial (g2 x hx) (stacked_period_inverse_formula (exists_combined_theta_data h hx)) s2' (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ')
  have c0 : ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ∀ {u w : ℂ}, u ≠ 0 → w ≠ 0 → 𝒥 y * w ^ b / u ^ p ≠ 0 := fun y hy u w u0 wei_121 => by
    simp [(P.2 y hy).1, u0, wei_121]
  refine ⟨(𝒥 x * W'.det ^ b / U'.det ^ p)⁻¹, inv_ne_zero (c0 x hx h_loc_12120 h_le_5032), fun T₀ y f s T₁ l1 => ?_⟩
  have hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := ⟨s.1.1, f⟩
  have exists_square_decomposition_of_quartic : ((B : ℝ) + Z + 2) ^ c₁ ≤ T₁ := by
    have := Nat.le_self_pow (Nat.add_one_ne_zero c₂) (B + 2)
    have := Nat.pow_le_pow_left (show B + Z + 2 ≤ (B + 2) ^ (c₂ + 1 + 1) by
      have := rational_matrix_subspace_power_bounds.trans (Nat.pow_le_pow_right (by omega) (c₂.le_add_right 1)); rw [pow_succ, mul_add]; omega) c₁
    exact_mod_cast this.trans ((pow_mul _ _ _).ge.trans ((Nat.pow_le_pow_left (by omega) _).trans
      ((Nat.pow_le_pow_right (by omega) e1).trans l1)))
  have exi_119 : ∀ k : ℕ, k ≤ c → (k : ℝ) ≤ T₁ := fun k l => Nat.cast_le.2 (l.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by omega) c).trans l1)))
  obtain ⟨⟨t, t2, matrix_submodule_bound_combined⟩, sc⟩ := sc T₀ T₁ (by exact_mod_cast (Nat.pow_le_pow_right (by omega) e2).trans l1)
  obtain ⟨P₁, δ, k₁, s1, s2⟩ := sc y hy s
  obtain ⟨U, u0, u1, mem_subfield_of_algebraic_sequence⟩ := exists_homogeneous_of_bounded_polynomial (projection_gram_det_ne_zero_and hB hy.1).1 ((hypersurface_evaluation_eq D y).symm.trans (projection_gram_det_ne_zero_and hB hy.1).2) s1 P₁.mul_inv
  obtain ⟨W, wei_121, tez_100, twm_100⟩ := exists_homogeneous_of_bounded_polynomial (g2 y hy) (stacked_period_inverse_formula (exists_combined_theta_data h hy)) s2 (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ)
  have d1 := exi_119 (Fintype.card (Fin D.n)) (by simp; omega)
  have d2 := exi_119 (Fintype.card (power_series_order_ideal g)) (by simp; omega)
  have d3 := exi_119 (mollify_support_and_fderiv D.L D.y₀) ((Nat.div_le_self _ _).trans ((rank_le_width _).trans (by omega)))
  have analytic_complexity_bound := exi_119 g (by omega)
  replace mem_subfield_of_algebraic_sequence := mem_subfield_of_algebraic_sequence _ le_rfl t d1
  replace h_le_3050 := h_le_3050 _ exists_square_decomposition_of_quartic t d1
  replace twm_100 := twm_100 _ le_rfl t d2
  replace h_le_6198 := h_le_6198 _ exists_square_decomposition_of_quartic t d2
  replace k' := k'.mono (by positivity) exists_square_decomposition_of_quartic
  obtain ⟨Ξ, x1, deformed_anticommutator, cubic_parameter_bound⟩ := lattice_estimate_of_iterate_growth h z hx k' ⟨s1'.1, s1'.2.imp fun d ⟨evr_100, blm_100, def_100⟩ => ⟨evr_100, blm_100.trans exists_square_decomposition_of_quartic, fun i j =>
    smooth_action_condition_1.P.mono (def_100 i j) (by rwa [pow_one, pow_one])⟩⟩ t (exi_119 _ (by omega)) t2 matrix_submodule_bound_combined
  have function_subring_on : ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ∀ ξ, exists_equivariant_coordinate_algebra l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ → ∀ (U : transform_compatible (mollify_support_and_fderiv D.L D.y₀) ℂ) (W : WittCoordinateLift g)
      (U' : transform_compatible (mollify_support_and_fderiv D.L D.y₀) ℂ) (W' : WittCoordinateLift g), U.det ≠ 0 → U'.det ≠ 0 → 𝒥 x * W'.det ^ b / U'.det ^ p * star (𝒥 y * W.det ^ b / U.det ^ p) *
        ((projection_inverse_identities D B₀ y * U)ᴴ * not_mem_of_residue_relations (scaled_mul_mem_filtration D.L ℤ) * (D.e2 ξ * (projection_inverse_identities D B₀ x * U'))).det ^ p =
      C * ((stacked_period_matrix (τ y) * W)ᴴ * not_mem_of_residue_relations (J (Fin g) ℤ) * ((1 + is_analytic_over_of_involution_preserving r ξ) * (stacked_period_matrix (τ x) * W'))).det ^ b := fun x hx y hy ξ f U W U' W' u u' => by
    have := star_ne_zero.2 u
    rw [det_pairing_change_basis, det_pairing_change_basis, complex_cast_symplectic_form, cast_integral_form, (augmented_weights (exists_combined_theta_data h hy).1).1, star_div₀, star_mul', star_pow, star_pow, mul_pow, mul_pow]
    field_simp
    linear_combination W'.det ^ b * star W.det ^ b * P.ext h hB hx hy f.1 f.2
  have e0 : D.e2 0 = 1 := by simp [IsHypersurfacePresentation.e2, ad_zero_2]
  have p0 := fun y hy => function_subring_on y hy y hy 0 ⟨mulVec_zero _, mulVec_zero _⟩
  simp only [e0, map_zero, add_zero, Matrix.one_mul] at p0
  have minimal_prime_component_bound : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {G G' : Matrix ι d ℂ} (K : Matrix ι ι ℤ), complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring G →
    complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring G' → (Gᴴ * not_mem_of_residue_relations K * G').det ∈ smooth_mollifier_commutator_deriv_bound := fun K a b => complex_function_condition_2.det ((complex_function_condition_2.mul (fun i j => star_mem_family (a j i)) (int_matrix_mem_subring _ K)).mul b)
  have nat_cast_add_one_ne_zero : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {F F' : Matrix ι d ℂ} {K : Matrix ι ι ℂ} {U U' : Matrix d d ℂ},
      (Fᴴ * K * F').det ≠ 0 → U.det ≠ 0 → U'.det ≠ 0 → ((F * U)ᴴ * K * (F' * U')).det ≠ 0 := fun {_ _ _ _ _ _ F F' K U U'} a b c => by
    have := det_pairing_change_basis F F' K 1 U U'
    rw [Matrix.one_mul, Matrix.one_mul] at this
    exact this ▸ mul_ne_zero (mul_ne_zero (star_ne_zero.2 b) a) c
  have norm_lt_one_of_trace_bounds : ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ((stacked_period_matrix (τ y))ᴴ * not_mem_of_residue_relations (J (Fin g) ℤ) * stacked_period_matrix (τ x)).det ≠ 0 := fun x hx y hy => by
    rw [complex_cast_symplectic_form, (augmented_weights (exists_combined_theta_data h hy).1).1, derivation_mul_period_eq_zero]; exact det_period_sub_conj_ne_zero h hx hy
  have analytic_growth_bound_of_local_estimates : ∀ y ∈ D.X, ∀ u v, quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count u) ≤ T₁ → quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count v) ≤ T₁ → |((u ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ v : ℤ) : ℝ)| ≤ T₁ ^ 1 := fun y hy u v a b =>
    abs_le_pow_of_sq_le t ((real_pairing_eq_int_cast u v ▸ ((nu D n1 y hy y hy).2.2.2.2.2.2.2 _ _).2 :).trans (mul_le_pow_add_of_le_pow t (a.trans_eq (pow_one _).symm)
      (b.trans_eq (pow_one _).symm) (quadratic_forms_bound hy _)))
  have analytic_bound_of_sum : ∀ δ : SiegelGeometry.GermExpressionBound g, ∀ i j, |((δ.1ᵀ * (J (Fin g) ℤ * δ.1)) i j : ℝ)| ≤ T₁ ^ 1 := fun δ i j => by
    rw [← mul_assoc, SymplecticGroup.mem_iff'.1 δ.2, pow_one]
    refine le_trans ?_ (one_le_two.trans t)
    rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
  have complex_linear_part_basis : ∀ a, not_mem_of_residue_relations δ'.1 * (stacked_period_matrix (τ x) * W') + ∑ k, a k • (not_mem_of_residue_relations δ'.1 * is_analytic_over_of_involution_preserving r (Ξᵀ k) * not_mem_of_residue_relations δ'⁻¹.1 * (not_mem_of_residue_relations δ'.1 * (stacked_period_matrix (τ x) * W'))) =
      not_mem_of_residue_relations δ'.1 * ((1 + is_analytic_over_of_involution_preserving r (Ξ *ᵥ a)) * (stacked_period_matrix (τ x) * W')) := fun a => by
    rw [show Ξ *ᵥ a = ∑ k, a k • Ξᵀ k from funext fun i => by simp [mulVec, dotProduct, mul_comm], map_sum, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.mul_assoc, matrix_mul_cancel_of_mul_eq_one (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ'), map_smul, Matrix.smul_mul, Matrix.mul_smul]
  obtain ⟨d, d0, valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero⟩ := kernel_embedding_estimate t (exi_119 _ (by simp; omega)) (k := 15) (x := jacobian_minor_criterion (not_mem_of_residue_relations δ'.1 * (stacked_period_matrix (τ y) * W)))
    (v := fun a : Fin D.n → Fin (Fintype.card (Fin g) + 1) => jacobian_minor_criterion (not_mem_of_residue_relations δ'.1 * ((1 + is_analytic_over_of_involution_preserving r (Ξ *ᵥ fun i => (a i : ℕ))) * (stacked_period_matrix (τ x) * W'))))
    (fun a I => rational_matrix_bound.det t analytic_complexity_bound fun i j => by
      rw [← complex_linear_part_basis, submatrix_apply, Matrix.add_apply, Matrix.sum_apply]
      exact log_height_add_le_of_finrank_le t (height_linear_forms_le t (h_le_6198 _ _)) (sum_mul_pow_eq_pow_mul_sum t d1 fun k => mul_comp_group_hom t (height_linear_forms_le t (hint (k := 1) (a k : ℕ) (by
        simpa using exi_119 (a k) (by have := (a k).2; simp at this; omega)))) ((cubic_parameter_bound k).mul t d2 (h_le_6198.up t) _ _))) (by
      obtain ⟨a, ha⟩ := (x1 _).1 (exists_bounded_coeffs_of_mem_span h hy hx)
      obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2⟩ := eventually_analytic_orbit_relation h hy hx
      have frame_residual : (Y * W').det ≠ 0 := det_mul Y W' ▸ mul_ne_zero (right_ne_zero_of_mul (by rw [← det_mul, y2]; exact det_sub_conj_ne_zero (exists_combined_theta_data h hx))) h_le_5032
      rw [← mul_nonsing_inv_cancel_left _ W frame_residual.isUnit, ← Matrix.mul_assoc (stacked_period_matrix _), ← Matrix.mul_assoc (stacked_period_matrix _), ← mixed_anticommutator_eq_scaled_delta, ← ha,
        Matrix.mul_assoc (1 + _), ← Matrix.mul_assoc (not_mem_of_residue_relations _), minor_mul_right]
      simp only [← complex_linear_part_basis]
      exact Submodule.smul_mem _ _ (eq_zero_of_grid_vanishing _ _ _))
    fun I => complex_function_condition_2.det (S := is_integrally_closed_mv_polynomial_fin) fun i j => (int_matrix_mem_subring _ _).mul (twm_100.is_integrally_closed_mv_polynomial_fin (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ)) _ _
  obtain ⟨E, inverse_matrix_relations, decode_assignment, E2⟩ := tangent_minor_cross_identity t (exi_119 p (by omega)) (exi_119 b (by omega)) (0 : Fin D.n → Fin (Fintype.card (Fin g) + 1))
    (c0 y hy u0 wei_121) (c0 x hx h_loc_12120 h_le_5032)
    ⟨bounded_algebraic_integer_of_matrix_bounds t d1 d3 P₁.mul_inv mem_subfield_of_algebraic_sequence fun i j => analytic_growth_bound_of_local_estimates y hy.1 _ _ (k₁.hP i) (k₁.hP j), nat_cast_add_one_ne_zero (projection_gram_det_ne_zero_and hB hy.1).1 u0 u0, minimal_prime_component_bound _ u1 u1⟩
    ⟨bounded_algebraic_integer_of_matrix_bounds t d2 analytic_complexity_bound (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ) twm_100 (analytic_bound_of_sum _), minimal_prime_component_bound _ tez_100 tez_100⟩
    (bounded_algebraic_integer_of_matrix_bounds t d1 d3 P'.mul_inv h_le_3050 fun i j => analytic_growth_bound_of_local_estimates x hx.1 _ _ (k'.hP i) (k'.hP j))
    ⟨bounded_algebraic_integer_of_matrix_bounds t d2 analytic_complexity_bound (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ') h_le_6198 (analytic_bound_of_sum _), nat_cast_add_one_ne_zero (norm_lt_one_of_trace_bounds x hx x hx) h_le_5032 h_le_5032⟩ ⟨valuation_bound_of_zero_free_polydisc, d0⟩ (p0 y hy U W U W u0 u0) (p0 x hx U' W' U' W' h_loc_12120 h_loc_12120)
    (fun a => ⟨function_subring_on x hx y hy (Ξ *ᵥ fun i => (a i : ℕ)) ((x1 _).2 ⟨_, rfl⟩) U W U' W' u0 h_loc_12120, complex_function_condition_2.det (S := is_integrally_closed_mv_polynomial_fin) ((complex_function_condition_2.mul (fun i j =>
      IsIntegral.map (starRingEnd ℂ).toIntAlgHom (mem_subfield_of_algebraic_sequence.is_integrally_closed_mv_polynomial_fin P₁.mul_inv j i)) (int_matrix_mem_subring _ _)).mul ((deformed_anticommutator _).mul (h_le_3050.is_integrally_closed_mv_polynomial_fin P'.mul_inv)))⟩) (by
      simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, ← Pi.zero_def, mulVec_zero, e0, map_zero, add_zero, Matrix.one_mul]
      exact ⟨minimal_prime_component_bound _ u1 h_mem_471, minimal_prime_component_bound _ tez_100 h_loc_14471, nat_cast_add_one_ne_zero (norm_lt_one_of_trace_bounds x hx y hy) wei_121 h_le_5032, rational_matrix_product_estimate t d1 d3 P₁.mul_inv P'.mul_inv mem_subfield_of_algebraic_sequence h_le_3050 _,
        rational_matrix_product_estimate t d2 analytic_complexity_bound (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ) (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ') twm_100 h_le_6198 _⟩) fun s hs => by
      have := derivation_six_eq_zero (s • fun I => ∏ j, ((stacked_period_matrix (τ y) * W)ᴴ * not_mem_of_residue_relations (J (Fin g) ℤ) * not_mem_of_residue_relations δ'⁻¹.1) j (I j))
      simp only [smul_dotProduct, ← det_mul_eq_dot_product, Matrix.mul_assoc _ (not_mem_of_residue_relations δ'⁻¹.1), matrix_mul_cancel_of_mul_eq_one (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ'), smul_eq_mul] at this
      exact mul_left_comm d s _ ▸ this hs
  obtain ⟨I, hI⟩ := exists_nonvanishing_inverse_minor (τ y) δ
  have fin : (T₁ : ℝ) ^ 23 ≤ (T₁ + 2) ^ c := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_restrict_scalars (by linarith) (by omega))
  refine ⟨Function.ne_iff.2 ⟨.inr ⟨_, fun j => (siegel_geometry_of_analytic_data (exists_combined_theta_data h hy) δ k₁.blo_104 (I j)).1⟩, pow_ne_zero b hI⟩, E * W.det ^ b,
    mul_ne_zero inverse_matrix_relations (pow_ne_zero _ wei_121), ?_⟩
  rintro (S | S) <;> refine smooth_action_condition_1.P.mono ?_ fin
  · convert mul_comp_group_hom t E2 (height_linear_forms_le t (ten_101 t (exi_119 p (by omega)) (exi_114 t d1 d3 P₁.mul_inv mem_subfield_of_algebraic_sequence (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * scaled_mul_mem_filtration D.L ℂ)
      fun i j => height_linear_forms_le t (k := 1) ?_))) using 1
    · rw [Sum.elim_inl, exists_integral_regular_representation, ← Matrix.mul_assoc, det_mul _ U, mul_pow]
      field_simp
    · convert hint _ (analytic_growth_bound_of_local_estimates y hy.1 _ _ (S.2 i) (k₁.hP j)) using 1
      rw [Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, scaled_mul_mem_filtration, SiegelGeometry.number_field_prime_condition_16.complexify_quadratic_matrix_apply]
  · convert mul_comp_group_hom t decode_assignment (height_linear_forms_le t (ten_101 t (exi_119 b (by omega)) (exi_114 t d2 analytic_complexity_bound (SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound δ) twm_100
      (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * (J (Fin g) ℂ)ᵀ) fun i j => height_linear_forms_le t (k := 1) ?_))) using 1
    · rw [Sum.elim_inr, zero_free_polydisc_iff_ring_bifiltration, ← Matrix.mul_assoc, det_mul _ W, ← (augmented_weights (exists_combined_theta_data h hy).1).2, ← det_transpose (_ * _ * _), transpose_mul,
        transpose_mul, transpose_transpose, Matrix.mul_assoc]
      ring
    · convert hint (-(S.1ᵀ i ⬝ᵥ J (Fin g) ℤ *ᵥ δ⁻¹.1ᵀ j)) (by
        convert (siegel_geometry_of_analytic_data (exists_combined_theta_data h hy) δ k₁.blo_104 j).2 _ (S.2 i) using 1
        · generalize S.1 = S
          rw [Int.cast_neg, abs_neg, ← Matrix.map_J _ (Int.castRingHom ℝ)]
          simp [dotProduct, mulVec, real_matrix_of_int, -Fintype.sum_sum_type, -Matrix.map_J]
        · exact pow_one _) using 1
      rw [J_transpose, ← complex_cast_symplectic_form, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, SiegelGeometry.number_field_prime_condition_16.complexify_quadratic_matrix_apply, -Fintype.sum_sum_type]
end finite_scale_index.polynomial_differentiation_condition_1.R.H
namespace finite_scale_index.polynomial_differentiation_condition_1.R.H
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open RationalBoxApproximation (projection_inverse_identities)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 up to_real_of_int)
open finite_scale_index.polynomial_differentiation_condition_1.T (clear complexify_matrix_rat_smul_1 complexify_matrix_eq)
variable {g : ℕ} {σ σ' : WittCoordinateLift g}
theorem differential_integral_of_submodule_bounds : adjoint_differential_measure_condition → polynomial_analyticity_condition → polynomial_system_condition_28 → square_corner_polynomial_hypothesis → integral_differential_condition_2 := fun derivative_transformed_section commuting_span_involution_bound scaled_matrix_product_expansion is g => by
  obtain ⟨M₀, m0, scaled_matrix_product_expansion⟩ := scaled_matrix_product_expansion g
  obtain ⟨M₁, m1, is⟩ := is g
  refine ⟨M₀ * M₁, by positivity, fun M hM hd n q p b c₁ => ?_⟩
  obtain ⟨c₂, scaled_matrix_product_expansion⟩ := scaled_matrix_product_expansion M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₃, is⟩ := is M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨c₄, commuting_span_involution_bound⟩ := commuting_span_involution_bound n g q
  obtain ⟨h_loc_8047, derivative_transformed_section⟩ := derivative_transformed_section n
  obtain ⟨K, e1, e2, spe_100⟩ : ∃ K, c₁ ≤ K ∧ 3 + 2 * c₄ ≤ K ∧ 2 * h_loc_8047 ≤ K := ⟨c₁ + (3 + 2 * c₄) + 2 * h_loc_8047, by omega, by omega, by omega⟩
  obtain ⟨L, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ : ∃ L, (K + 2) * c₁ ≤ L ∧ ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ ≤ L ∧ g + b + 1 ≤ L :=
    ⟨(K + 2) * c₁ + ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ + (g + b + 1), by omega, by omega, by omega⟩
  refine ⟨L * 5, fun D l l' r r' τ τ' B B₀ 𝒥 h_arg_12912 γ φ y n1 s1 shifted_commutator_sandwich_eq_zero hB h h' a f f' s i eventually_eq_of_equal_invariants h_ne_zero_2 evaluate_at => ?_⟩
  have hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := ⟨s.1.1, f⟩
  have hy' : arithmeticAction_1 γ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l') := ⟨(wronskian_bounds_action a s.1).1, f'⟩
  obtain ⟨⟨δ, hδ⟩, U⟩ := ((commuting_span_involution_bound D l r τ B n1 s1 shifted_commutator_sandwich_eq_zero h).2.2 y hy).2 B s.1
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := U s
  obtain ⟨P, hP⟩ := (derivative_transformed_section D B n1 s1 shifted_commutator_sandwich_eq_zero 3 B y s.1).1
  obtain ⟨Λ, F, q₀, ist_101, q0, bracket_quadratic_form_le, h_loc_11639, ite_101, ite_102⟩ := exists_bounded_period_matrix (exists_combined_theta_data h hy) (exists_combined_theta_data h' hy') i
  have H := scaled_matrix_product_expansion _ (exists_combined_theta_data h hy) ((B + B + 2) ^ c₄) U (fun A m => ⟨(mem_subfield_of_algebraic_sequence A m).2.2, (Commute.span_left (by
    rintro _ ⟨A', m', rfl⟩
    exact (real_matrix_of_int_mul_3 _ _).symm.trans ((congrArg real_matrix_of_int ((mem_subfield_of_algebraic_sequence A' m').2.2 A m)).trans (real_matrix_of_int_mul_3 _ _))) _ u1).eq,
      by exact_mod_cast (mem_subfield_of_algebraic_sequence A m).2.1⟩) u1
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 H.1
  obtain ⟨-, s₀, s0, hs⟩ := is _ (exists_combined_theta_data h hy) _ (exists_combined_theta_data h' hy') φ B _ Λ (by positivity) i ist_101 H
  obtain ⟨⟨-, t₁, t0, ht⟩, -, t₂, h_loc_14697, ht'⟩ := evaluate_at ((B + 2) ^ K) (Nat.pow_le_pow_right (by omega) e1)
  have constantZero_1 : (0 : ℝ) ≤ B := B.cast_nonneg
  have deformed_anticommutator : (2 : ℝ) ≤ B + 2 := by linarith
  have x1 : ∀ k, (B : ℝ) ≤ (B + 2) ^ (k + 1) := fun k => le_trans (by linarith) (le_self_pow₀ (by linarith) k.add_one_ne_zero)
  have cubic_parameter_bound : ∀ k, ((B : ℝ) + B + 2) ^ k ≤ (B + 2) ^ (2 * k) := fun k =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k).trans_eq (pow_mul _ 2 k).symm
  have delta_le_initial_mul_pow_two : ∀ k ≤ K, ((B : ℝ) + 2) ^ k ≤ ((B + 2) ^ K : ℕ) := fun k l => by push_cast; exact pow_le_restrict_scalars deformed_anticommutator l
  obtain ⟨I, hI⟩ := exists_nonvanishing_inverse_minor (τ y) δ
  obtain ⟨I', hI'⟩ : ∃ I, exists_integral_regular_representation D B₀ y (P.1.submatrix id I) ≠ 0 := by
    have := (projection_gram_det_ne_zero_and hB hy.1).1
    rw [Matrix.mul_assoc, ← matrix_mul_cancel_of_mul_eq_one (P := P⁻¹.1ᵀ) (P' := P.1ᵀ) (M := scaled_mul_mem_filtration D.L ℂ * projection_inverse_identities D B₀ y) (by
      rw [← transpose_mul, P.mul_inv, transpose_one]), ← Matrix.mul_assoc, det_mul_eq_dot_product] at this
    obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨I, by rw [exists_integral_regular_representation, Matrix.mul_assoc]; exact right_ne_zero_of_mul k⟩
  have v := fun j => (siegel_geometry_of_analytic_data (exists_combined_theta_data h hy) δ hδ (I j)).1.trans (cubic_parameter_bound _)
  have w := fun j => (hP (I' j)).trans ((cubic_parameter_bound _).trans (delta_le_initial_mul_pow_two _ spe_100))
  have a1 := ht (.inl ⟨P.1.submatrix id I', w⟩)
  have a2 := ht (.inr ⟨δ⁻¹.1.submatrix id I, fun j => (v j).trans (delta_le_initial_mul_pow_two _ (by omega))⟩)
  have a3 := ht' (.inl ⟨γ.1 * P.1.submatrix id I', fun j =>
    ((congrArg _ (cast_mul_vec γ.1 (P.1ᵀ (I' j)))).trans (quadratic_form_action_invariant_2 a y _)).trans_le (w j)⟩)
  have le_one_sub_inv_mul := ht' (.inr ⟨F * δ⁻¹.1.submatrix id I, fun j => by
    convert (ite_102 _).trans ((mul_le_pow_add_of_le_pow deformed_anticommutator (pow_le_pow_left₀ constantZero_1 (by linarith) 3) (v j) (abs_nonneg _)).trans (delta_le_initial_mul_pow_two _ e2)) using 3 <;>
      simp only [real_matrix_of_int, mul_apply, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, funext_iff, map_apply, transpose_apply,
        submatrix_apply, id, implies_true]⟩)
  have iterate_two_pow_le_ack : exists_integral_regular_representation D B₀ (arithmeticAction_1 γ y) (γ.1 * P.1.submatrix id I') * D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y = exists_integral_regular_representation D B₀ y (P.1.submatrix id I') := by
    obtain ⟨u, g1, g2⟩ := exists_frame_change_det_automorphy hB a hy.1
    rw [exists_integral_regular_representation, exists_integral_regular_representation, ← g2, ← det_mul, Matrix.mul_assoc, ← g1, int_cast_matrix_mul,
      transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (scaled_mul_mem_filtration D.L ℂ),
      Matrix.mul_assoc _ _ (not_mem_of_residue_relations γ.1), show (not_mem_of_residue_relations γ.1)ᵀ * scaled_mul_mem_filtration D.L ℂ * not_mem_of_residue_relations γ.1 = _ from transpose_mul_form_mul_eq_1 (algebraic_adjoin_of_dimension_gap a)]
  have automorphy_factor_pow_ne_zero_and_continuous := local_automorphy_factor_ne_zero hB a hy.1
  simp only [Sum.elim_inl, Sum.elim_inr, ite_101] at a1 a2 a3 le_one_sub_inv_mul
  rw [← iterate_two_pow_le_ack] at a1 hI'
  have t : (2 : ℝ) ≤ (B + 2) ^ L := deformed_anticommutator.trans (le_self_pow₀ (by linarith) (by omega))
  have d : ∀ k ≤ L, (k : ℝ) ≤ (B + 2) ^ L := fun k l => (nat_cast_le_pow_self deformed_anticommutator k).trans (pow_le_restrict_scalars deformed_anticommutator l)
  have m₁ : ∀ {z}, BoundedAlgebraicInteger ((((B + 2) ^ K : ℕ) + 2) ^ c₁) z → BoundedAlgebraicInteger (((B + 2) ^ L) ^ 1) z := fun z => smooth_action_condition_1.P.mono z
    ((up deformed_anticommutator (by positivity) (by push_cast; rfl) c₁).trans ((pow_le_restrict_scalars deformed_anticommutator f1).trans_eq (pow_one _).symm))
  have m₂ := fun i => ten_101 t (d b (by omega)) (smooth_action_condition_1.P.mono (hs i) ((up deformed_anticommutator (by positivity) ((add_le_add ((up deformed_anticommutator (by positivity)
    (by push_cast; exact cubic_parameter_bound _) c₂).trans (pow_le_restrict_scalars deformed_anticommutator (Nat.le_succ _))) (x1 _)).trans (ana_101 deformed_anticommutator _)) c₃).trans ((pow_le_restrict_scalars deformed_anticommutator f2).trans_eq (pow_one _).symm)))
  refine ⟨Function.ne_iff.2 ⟨.inr i₀, mul_ne_zero (pow_ne_zero _ automorphy_factor_pow_ne_zero_and_continuous) (mul_ne_zero eventually_eq_of_equal_invariants (pow_ne_zero _ hi))⟩,
    s₀ ^ b * (t₁ * exists_integral_regular_representation D B₀ (arithmeticAction_1 γ y) (γ.1 * P.1.submatrix id I') ^ p) * (t₂ * (q₀ ^ g * Λ.det * zero_free_polydisc_iff_ring_bifiltration (τ y) (δ⁻¹.1.submatrix id I)) ^ b),
    by simp [s0, t0, h_loc_14697, left_ne_zero_of_mul hI', hI, h_loc_11639, q0.ne'], ?_⟩
  rw [pow_mul]
  rintro (i | i)
  · convert height_linear_forms_le t (mul_comp_group_hom t (mul_comp_group_hom t (mul_comp_group_hom t (m₁ a3) (m₁ a2)) (m₂ (.inr i))) (ten_101 t (d b (by omega)) (ten_101 t (d g (by omega))
      (hint (k := 1) q₀ (by simpa using (Nat.cast_le.2 bracket_quadratic_form_le).trans ((x1 0).trans (pow_le_restrict_scalars deformed_anticommutator (by omega)))))))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, valuation_bound_weighted_family, Int.cast_natCast]
    ring
  · convert height_linear_forms_le t (mul_comp_group_hom t (mul_comp_group_hom t (m₁ a1) (m₁ le_one_sub_inv_mul)) (m₂ (.inl i))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, valuation_bound_weighted_family, Pi.smul_apply, smul_eq_mul]
    ring
end finite_scale_index.polynomial_differentiation_condition_1.R.H
