import P.AevalPreservesCongruence_M47403
import P.MatrixLatticeOfCoprimeLevel_M87746
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.ExistsUniformResidueBound_M58449
import P.AevalPreservesCongruence_M51751
import P.HypersurfaceAnalyticMatrixCondition_M88707
import P.LieNormBound_M15518
import P.LieMatrixDescent_M25368
import P.DehomogenizationCoefficientSpec_M90307

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.H
open Matrix Complex Filter Topology
open W (isi_100 bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter smooth_continuity_condition_2 differential_height_family_condition has_normalized_inverse_data SeparatingPolynomialData)
open N (ProductFieldAutomorphism real_pair_transform_condition)
open N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra analytic_germ_iff_analytic_at)
open analytic_on_complex_ball.Y (transform_point chosen_value_spec eventually_analytic_orbit_relation symplectic_transform_formula action_iff_mul_action product_automorphism_of_coordinates exponential_coordinate_norm_bound e_two_zero automorphy_factor_mem_ring eq_mul_vec_of_real_pair analytic_chart_pullback recursive_weight_bound)
open analytic_on_complex_ball.P (valuation_subring_coordinate_criterion local_parameter_action_1 exists_bounded_polynomial_coefficients)
open U
open scoped N.monodromy_comparison_condition

theorem weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13 := L.zilber_pink_height_bound_holds_2
theorem exi_103 : N.analytic_matrix_condition_17 := L.hypersurface_analytic_matrix_condition
theorem permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion := finite_scale_index.N.AnalyticDerivative_5.mem_of_iterate_smul_relation exi_103 weighted_projectors_mul_inverse
theorem common_zero_iff_of_span_eq : smooth_continuity_condition_2 := analytic_on_complex_ball.P.exists_bounded_additive_pairing_cone exi_103 weighted_projectors_mul_inverse L.lie_norm_bound L.lie_matrix_norm_bound L.dehomogenization_coefficient_spec L.lie_matrix_descent

theorem eval_norm_comparison_of_root_distances (p : Polynomial ℂ) {a b : ℂ} {t : ℝ} {m : ℕ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (d : p.natDegree ≤ m)
    (h : ∀ r, p.eval r = 0 → t * ‖a - r‖ ≤ ‖b - r‖) : t ^ m * ‖p.eval a‖ ≤ ‖p.eval b‖ := by
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, t * ‖a - r‖ ≤ ‖b - r‖) →
      t ^ s.card * ‖(s.map (a - ·)).prod‖ ≤ ‖(s.map (b - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul, Multiset.card_cons,
        pow_succ', mul_mul_mul_comm]
      exact mul_le_mul (h r (Multiset.mem_cons_self _ _)) (ih fun a m => h a (Multiset.mem_cons_of_mem m)) (by positivity)
        (norm_nonneg _)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0 t1 (p.card_roots'.trans d))
    (norm_nonneg _)).trans (k _ fun r m => h r (Polynomial.isRoot_of_mem_roots m))) (norm_nonneg _)
open Polynomial in
theorem frame_local_height {n : ℕ} (A B E : transform_compatible n ℂ) : ∃ p : ℂ[X], p.natDegree ≤ n * 2 ∧ ∀ ζ, p.eval ζ = (A + ζ • B + ζ ^ 2 • E).det := by
  refine ⟨(of fun i j => C (E i j) * X ^ 2 + C (B i j) * X + C (A i j)).det, ?_, fun ζ => ?_⟩
  · rw [det_apply']
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_mul_le.trans ?_
    rw [natDegree_intCast, zero_add]
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun i _ => natDegree_quadratic_le).trans (by simp))
  · refine (RingHom.map_det (evalRingHom ζ) _).trans (congrArg det (Matrix.ext fun i j => ?_))
    simp
    ring

variable {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ} {f : complex_coordinate_condition D.n ℝ → ℂ} {k : ℕ} {ζ : ℂ} {γ : matrix_transformation_group D.n}
theorem inner_product_bound_pos_2 (h : x ∈ D.X) : 0 < sum_100 D x := analytic_on_complex_ball.P.inner_product_bound_pos_1 exi_103 weighted_projectors_mul_inverse h
theorem inner_product_bound_le_one (h : x ∈ D.X) : sum_100 D x ≤ 1 := let ⟨_, _, c, _⟩ := (common_zero_iff_of_span_eq D).2.2.2.2; (c x h).2.1
theorem kernel_generators_ne_zero (hx : x ∈ D.X) (hy : y ∈ D.X) : D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D x) y ≠ 0 := fun c => (mul_pos (inner_product_bound_pos_2 hx) (inner_product_bound_pos_2 hy)).ne' (by
  rw [← analytic_on_complex_ball.P.local_bound_matrix_image exi_103 weighted_projectors_mul_inverse hx hy, c, norm_zero, zero_pow two_ne_zero, mul_zero])
theorem admissible_of_mem_level {M : ℕ} (h : γ ∈ D.norm_kronecker_eq_mul M) : real_matrix_condition D.L D.y₀ γ := (((L.canonical_heights D M).1 γ).1 h).1
theorem form_weight_nonneg : 0 ≤ isi_100 D k f y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
theorem norm_sq_eq_step_sum : isi_100 D k f y ^ 2 = ‖f y‖ ^ 2 * sum_100 D y ^ k := by
  rw [isi_100, mul_pow, Real.sq_sqrt (x := sum_100 D y ^ k) (pow_nonneg (norm_nonneg _) _)]
theorem exists_uniform_weight_power_bound (h : y ∈ D.X) : isi_100 D k f y ≤ ‖f y‖ :=
  mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (inner_product_bound_pos_2 h).le (inner_product_bound_le_one h)))
theorem weighted_value_action_invariant (h : real_matrix_condition D.L D.y₀ γ) (hy : y ∈ D.X) (e : ‖f (arithmeticAction_1 γ y)‖ = ‖D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y‖ ^ k * ‖f y‖) :
    isi_100 D k f (arithmeticAction_1 γ y) = isi_100 D k f y := (sq_eq_sq₀ form_weight_nonneg form_weight_nonneg).1 (by
  rw [norm_sq_eq_step_sum, norm_sq_eq_step_sum, e, ← (valuation_subring_coordinate_criterion common_zero_iff_of_span_eq h hy).2.2]; ring)
theorem local_number_field_estimate {n : ℕ} (A B : transform_compatible n ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem product_automorphism_of_real_1 {g : transform_compatible D.n ℝ} (h : ProductFieldAutomorphism D g) : ProductFieldAutomorphism D (g.map ofReal) := ⟨(ofRealHom.map_det g).subst (h.1.map ofRealHom), fun x => by
  obtain ⟨u, v, rfl⟩ : ∃ u v, x = block_mem_lie_algebra_iff u + I • block_mem_lie_algebra_iff v := ⟨re ∘ x, im ∘ x, funext fun i => by simp [block_mem_lie_algebra_iff, mul_comm I]⟩
  simp only [L.ad_add_3, L.ad_smul_of_comm_ring, mulVec_add, mulVec_smul, ← L.complexify_mul_vec_1, L.ad_complexification, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    ← local_number_field_estimate, h.2]⟩
theorem graph_coordinates_eq_rational_trace {n : ℕ} (v : complex_coordinate_condition n ℤ) : projective_line_zero_count v = fun i => (v i : ℝ) := funext fun _ => Rat.cast_intCast _
def coordinate_matrix_linear_map_2 (Z : complex_coordinate_condition D.n ℝ) : transform_compatible D.n ℝ := 1 + ad D.L ℝ Z + (2⁻¹ : ℝ) • ad D.L ℝ Z ^ 2
theorem lie_block_coordinate_matrix (Z : complex_coordinate_condition D.n ℝ) : D.e2 (block_mem_lie_algebra_iff Z) = (coordinate_matrix_linear_map_2 Z).map ofReal := by
  change _ = ofRealHom.mapMatrix _
  rw [coordinate_matrix_linear_map_2, map_add, map_add, map_one, IsHypersurfacePresentation.e2, show ad D.L ℂ (block_mem_lie_algebra_iff Z) = ofRealHom.mapMatrix (ad D.L ℝ Z) from L.ad_complexification Z, ← map_pow]
  congr 1
  ext
  simp
theorem coordinate_matrix_mul_vec_expansion (Z v : complex_coordinate_condition D.n ℝ) : coordinate_matrix_linear_map_2 Z *ᵥ v = v + ⁅Z, v⁆ + (2⁻¹ : ℝ) • ⁅Z, ⁅Z, v⁆⁆ := by
  rw [coordinate_matrix_linear_map_2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]; rfl

variable (a : D.CompactDomainData) (c : complex_coordinate_condition a.m ℝ)
def upper_half_plane_quadruple : complex_coordinate_condition D.n ℝ := ∑ j, c j • projective_line_zero_count (a.N j)
def G (ζ : ℂ) : transform_compatible D.n ℂ := D.e2 (a.complex_linear_combination_1 (ζ • block_mem_lie_algebra_iff c))
def compatible_residue_maps (x : complex_coordinate_condition D.n ℝ) (ζ : ℂ) : ℂ := D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D x * G a c ζ) x
def complex_line_coefficient (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) (x : complex_coordinate_condition D.n ℝ) (ζ : ℂ) : ℂ := f (transform_point x (G a c ζ)) / D.automorphy_factor_pow_ne_zero_and_continuous (G a c ζ) x ^ k
theorem linear_combination_smul (ζ : ℂ) : a.complex_linear_combination_1 (ζ • block_mem_lie_algebra_iff c) = ζ • block_mem_lie_algebra_iff (upper_half_plane_quadruple a c) := by
  ext i; simp [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, upper_half_plane_quadruple, block_mem_lie_algebra_iff, graph_coordinates_eq_rational_trace, Finset.mul_sum, mul_assoc]
theorem linear_combination_single (j : Fin a.m) : upper_half_plane_quadruple a (Pi.single j 1) = projective_line_zero_count (a.N j) := by simp [upper_half_plane_quadruple, Pi.single_apply]
theorem single_coordinate_evaluation (j : Fin a.m) (ζ : ℂ) : G a (Pi.single j 1) ζ = D.e2 (a.complex_linear_combination_1 (Pi.single j ζ)) :=
  congrArg (fun z => D.e2 (a.complex_linear_combination_1 z)) (funext fun i => by by_cases e : i = j <;> simp [block_mem_lie_algebra_iff, e])
theorem product_automorphism_of_fixed_vectors (ζ : ℂ) : ProductFieldAutomorphism D (G a c ζ) := product_automorphism_of_coordinates weighted_projectors_mul_inverse a _
theorem translate_eq_phase_mul (ζ ζ' : ℂ) : G a c (ζ + ζ') = G a c ζ * G a c ζ' := by rw [G, add_smul, (weighted_projectors_mul_inverse D).2.1]; rfl
theorem g_zero_eq_one : G a c 0 = 1 := by rw [G, linear_combination_smul, zero_smul, e_two_zero]
theorem kernel_eq_sum (ζ : ℂ) : G a c ζ = 1 + ζ • D.complex_structure_intertwine (upper_half_plane_quadruple a c) + ζ ^ 2 • (2 : ℂ)⁻¹ • D.complex_structure_intertwine (upper_half_plane_quadruple a c) ^ 2 := by
  rw [G, linear_combination_smul, IsHypersurfacePresentation.e2, L.ad_smul_of_comm_ring, smul_pow, smul_comm]; rfl
theorem analytic_at_parametric_map (p : ℂ) : theta_conjugation_relation (analytic_at_subalgebra p) (G a c) :=
  local_section_family_1.e2 (D := D) (local_section_family_1.exists_equivariant_coordinate_algebra (c := fun ζ : ℂ => ζ • block_mem_lie_algebra_iff c) (analytic_germ_iff_analytic_at.2 (analyticAt_id.smul analyticAt_const)) _)
theorem curve_eq_complexified_matrix (s : ℝ) : G a c s = (coordinate_matrix_linear_map_2 (s • upper_half_plane_quadruple a c)).map ofReal := by
  rw [G, linear_combination_smul, ← lie_block_coordinate_matrix]; congr 1; ext; simp [block_mem_lie_algebra_iff]
theorem local_parameter_pow (j : Fin a.m) : ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∀ i : ℕ, local_parameter D (γ ^ i) = G a (Pi.single j 1) ((6 * i : ℝ) : ℂ) := by
  obtain ⟨γ, g1, -, lift_compatibility_of_intertwining⟩ := recursive_weight_bound weighted_projectors_mul_inverse a 3 (Pi.single j 1)
  refine ⟨γ, g1, fun i => ?_⟩
  induction i with
  | zero => rw [pow_zero, Nat.cast_zero, mul_zero, ofReal_zero, g_zero_eq_one]; exact L.matrix_lift_one
  | succ i ih =>
    rw [pow_succ, analytic_on_complex_ball.P.local_parameter_mul, ih, Nat.cast_succ, mul_add, ofReal_add, translate_eq_phase_mul, single_coordinate_evaluation a j (6 * 1 : ℝ), lift_compatibility_of_intertwining]
    refine congrArg (fun z => _ * D.e2 (a.complex_linear_combination_1 z)) (funext fun i => ?_)
    by_cases e : i = j
    · simp [e]; norm_num
    · simp [e]
theorem analytic_at_automorphy_factor (g : transform_compatible D.n ℂ) (x : complex_coordinate_condition D.n ℝ) (p : ℂ) : AnalyticAt ℂ (fun q => D.automorphy_factor_pow_ne_zero_and_continuous (g * G a c q) x) p :=
  automorphy_factor_mem_ring ((theta_conjugation_relation.const g).mul (analytic_at_parametric_map a c p)) x
theorem exists_polynomial_residue_map (x : complex_coordinate_condition D.n ℝ) : ∃ p : Polynomial ℂ, p.natDegree ≤ D.n * 2 ∧ ∀ ζ, p.eval ζ = compatible_residue_maps a c x ζ := by
  refine (frame_local_height (D.exi_101 D.y₀ * exists_bounded_integer_kernel_generators D x * D.e2 (D.co D.y₀ x) * D.exi_101 D.y₀ + (1 - D.exi_101 D.y₀))
    (D.exi_101 D.y₀ * exists_bounded_integer_kernel_generators D x * D.complex_structure_intertwine (upper_half_plane_quadruple a c) * D.e2 (D.co D.y₀ x) * D.exi_101 D.y₀)
    (D.exi_101 D.y₀ * exists_bounded_integer_kernel_generators D x * ((2 : ℂ)⁻¹ • D.complex_structure_intertwine (upper_half_plane_quadruple a c) ^ 2) * D.e2 (D.co D.y₀ x) * D.exi_101 D.y₀)).imp fun p h => ⟨h.1, fun ζ => ?_⟩
  rw [h.2, compatible_residue_maps, IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, kernel_eq_sum]
  simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]
  congr 1
  abel
theorem norm_residue_map_zero : ‖compatible_residue_maps a c x 0‖ = sum_100 D x := by rw [compatible_residue_maps, g_zero_eq_one, mul_one, analytic_on_complex_ball.sum_100]
variable (hx : x ∈ D.X)
include hx
theorem trace_eq_sum_real_embeddings (s : ℝ) : real_pair_transform_condition D (G a c s) x (coordinate_matrix_linear_map_2 (s • upper_half_plane_quadruple a c) *ᵥ x) := by
  obtain ⟨y, t⟩ := a.pos ((s : ℂ) • block_mem_lie_algebra_iff c) (fun j => by simp [block_mem_lie_algebra_iff]) x hx
  have t' : real_pair_transform_condition D (G a c s) x y := t
  have e := eq_mul_vec_of_real_pair (curve_eq_complexified_matrix a c s ▸ t')
  rwa [← e]
theorem bracket_ne_zero (j : Fin a.m) : ⁅projective_line_zero_count (a.N j), x⁆ ≠ 0 := fun h => by
  have h3 : ad D.L ℝ x *ᵥ projective_line_zero_count (a.N j) = 0 := by rw [L.ad_mul_vec_eq_neg_swap, neg_eq_zero]; exact h
  have h4 := (analytic_on_complex_ball.P.field_range_le_of_ratios_generate hx).2.dotProduct_mulVec_pos (x := projective_line_zero_count (a.N j)) fun e => a.ind.ne_zero j (funext fun i =>
    Int.cast_eq_zero.1 (congrFun ((graph_coordinates_eq_rational_trace _).symm.trans e) i))
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h3,
    mulVec_zero, smul_zero, add_zero, dotProduct_neg, L.dot_killing_mul_vec_eq_trace_2, (isNilpotent_trace_of_isNilpotent ⟨2, by
      rw [sq, ← mul_assoc, graph_coordinates_eq_rational_trace, analytic_on_complex_ball.Y.ad_int_cast_2, ← map_mul, ← map_mul, (a.adjoint_commutator_estimate j j j).2, map_zero, zero_mul]⟩).eq_zero,
    neg_zero] at h4
  exact lt_irrefl _ h4
theorem line_coefficient_zero : complex_line_coefficient a c k f x 0 = f x := by
  rw [complex_line_coefficient, g_zero_eq_one, symplectic_transform_formula weighted_projectors_mul_inverse hx N.AnalyticDerivatives.identity_product_field_automorphism (N.AnalyticDerivatives.real_pair_one hx), analytic_on_complex_ball.P.automorphy_factor_one common_zero_iff_of_span_eq hx, one_pow, div_one]
variable {a c}
theorem exists_real_pair_transform_of_imaginary_part (h : ∃ y, real_pair_transform_condition D (G a c (I * ζ.im)) x y) : ∃ y, real_pair_transform_condition D (G a c ζ) x y := h.elim fun y t => ⟨_, by
  have := (action_iff_mul_action weighted_projectors_mul_inverse hx (product_automorphism_of_fixed_vectors a c _) t (product_automorphism_of_fixed_vectors a c ζ.re)).1 (trace_eq_sum_real_embeddings a c t.1 _)
  rwa [← translate_eq_phase_mul, mul_comm I, re_add_im] at this⟩
section
variable (t : real_pair_transform_condition D (G a c ζ) x y)
include t
theorem curve_point_vanishing_of_fiber_hypotheses : sum_100 D y * ‖D.automorphy_factor_pow_ne_zero_and_continuous (G a c ζ) x‖ ^ 2 = ‖compatible_residue_maps a c x (I * (2 * ζ.im : ℝ))‖ := (exponential_coordinate_norm_bound weighted_projectors_mul_inverse a common_zero_iff_of_span_eq (z := ζ • block_mem_lie_algebra_iff c) hx t).trans (by
  rw [compatible_residue_maps, G, show -star (ζ • block_mem_lie_algebra_iff c) + ζ • block_mem_lie_algebra_iff c = (I * (2 * ζ.im : ℝ)) • block_mem_lie_algebra_iff c by
    ext j; apply Complex.ext <;> simp [block_mem_lie_algebra_iff, two_mul, add_mul]])
theorem cocycle_eval_ne_zero : D.automorphy_factor_pow_ne_zero_and_continuous (G a c ζ) x ≠ 0 := ((common_zero_iff_of_span_eq D).1 _ (product_automorphism_of_fixed_vectors a c ζ) x hx y t).1
theorem automorphy_factor_mul_of_mem (g : transform_compatible D.n ℂ) : D.automorphy_factor_pow_ne_zero_and_continuous (g * G a c ζ) x = D.automorphy_factor_pow_ne_zero_and_continuous g y * D.automorphy_factor_pow_ne_zero_and_continuous (G a c ζ) x := ((common_zero_iff_of_span_eq D).1 _ (product_automorphism_of_fixed_vectors a c ζ) x hx y t).2.1 g
theorem residue_map_ne_zero : compatible_residue_maps a c x ζ ≠ 0 := (automorphy_factor_mul_of_mem hx t _).trans_ne (mul_ne_zero (kernel_generators_ne_zero hx t.1) (cocycle_eval_ne_zero hx t))
theorem analytic_at_transformed_germ (h : D.DifferentiablePointGerm f) : AnalyticAt ℂ (fun q => f (transform_point x (G a c q))) ζ :=
  let ⟨e, _, b⟩ := eventually_analytic_orbit_relation weighted_projectors_mul_inverse permuted_coordinate_valuation_gap hx (analytic_at_parametric_map a c ζ) (product_automorphism_of_fixed_vectors a c) t; analytic_chart_pullback h (e.mono fun _ h => h.1) b
theorem analytic_at_complex_line_coefficient (h : D.DifferentiablePointGerm f) : AnalyticAt ℂ (complex_line_coefficient a c k f x) ζ := (analytic_at_transformed_germ hx t h).div
  (AnalyticAt.pow (f := fun q => D.automorphy_factor_pow_ne_zero_and_continuous (G a c q) x) (automorphy_factor_mem_ring (analytic_at_parametric_map a c ζ) x) k) (pow_ne_zero _ (cocycle_eval_ne_zero hx t))
theorem automorphy_norm_eq_height_sq : ‖complex_line_coefficient a c k f x ζ‖ ^ 2 * ‖compatible_residue_maps a c x (I * (2 * ζ.im : ℝ))‖ ^ k = isi_100 D k f y ^ 2 := by
  have := norm_ne_zero_iff.2 (cocycle_eval_ne_zero hx t)
  rw [← curve_point_vanishing_of_fiber_hypotheses hx t, complex_line_coefficient, symplectic_transform_formula weighted_projectors_mul_inverse hx (product_automorphism_of_fixed_vectors a c ζ) t, norm_sq_eq_step_sum, norm_div, norm_pow, mul_pow, div_pow, pow_right_comm _ 2 k]
  field_simp
theorem line_coefficient_periodic (h : real_matrix_condition D.L D.y₀ γ) {p : ℂ} (e : local_parameter D γ = G a c p) (l : f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k * f y) :
    complex_line_coefficient a c k f x (ζ + p) = complex_line_coefficient a c k f x ζ := by
  have := (action_iff_mul_action weighted_projectors_mul_inverse hx (product_automorphism_of_fixed_vectors a c ζ) t (local_parameter_action_1 h).1).1 ((local_parameter_action_1 h).2.2 y t.1)
  rw [complex_line_coefficient, complex_line_coefficient, add_comm, translate_eq_phase_mul, ← e, symplectic_transform_formula weighted_projectors_mul_inverse hx (N.AnalyticDerivatives.matrix_condition_mul_1 (local_parameter_action_1 h).1 (product_automorphism_of_fixed_vectors a c ζ)) this, symplectic_transform_formula weighted_projectors_mul_inverse hx (product_automorphism_of_fixed_vectors a c ζ) t,
    automorphy_factor_mul_of_mem hx t, l, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (valuation_subring_coordinate_criterion common_zero_iff_of_span_eq h t.1).1)]
theorem lie_representation_comparison : lie_representation_of_adjoint_generation D y x * ‖compatible_residue_maps a c x ζ‖ ^ 2 = sum_100 D x * ‖compatible_residue_maps a c x (I * (2 * ζ.im : ℝ))‖ := by
  have := norm_ne_zero_iff.2 (kernel_generators_ne_zero hx t.1)
  rw [← curve_point_vanishing_of_fiber_hypotheses hx t, compatible_residue_maps, automorphy_factor_mul_of_mem hx t, lie_representation_of_adjoint_generation, norm_mul]
  field_simp
end
theorem residue_norm_comparison {S : Set ℂ} (T : ∀ ζ ∈ S, ∃ y, real_pair_transform_condition D (G a c ζ) x y) {u v : ℂ} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h : ∀ r ∉ S, t * ‖u - r‖ ≤ ‖v - r‖) : t ^ (D.n * 2) * ‖compatible_residue_maps a c x u‖ ≤ ‖compatible_residue_maps a c x v‖ := by
  obtain ⟨p, d, e⟩ := exists_polynomial_residue_map a c x
  rw [← e, ← e]
  exact eval_norm_comparison_of_root_distances p t0 t1 d fun r z => h r fun m => (T r m).elim fun _ t => residue_map_ne_zero hx t ((e r).symm.trans z)
theorem mul_pow_submodule_mono (T : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, real_pair_transform_condition D (G a c ζ) x y) {s t : ℝ} (s0 : 0 ≤ s) (l : s ≤ t) :
    ‖compatible_residue_maps a c x (I * s)‖ ≤ ‖compatible_residue_maps a c x (I * t)‖ := by
  have := residue_norm_comparison hx (S := {ζ | 0 ≤ ζ.im}) T (u := I * s) (v := I * t) zero_le_one le_rfl fun r m => by
    have m : r.im < 0 := not_le.1 m
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, I_mul_re, I_mul_im, ofReal_re, ofReal_im]
    nlinarith
  rwa [one_pow, one_mul] at this
theorem rare_error_matrix_condition (j : Fin a.m) : Tendsto (fun t : ℝ => ‖compatible_residue_maps a (Pi.single j 1) x (I * (2 * t : ℝ))‖) atTop atTop := by
  obtain ⟨p, -, hp⟩ := exists_polynomial_residue_map a (Pi.single j 1) x
  have d : 0 < p.degree := not_le.1 fun h => bracket_ne_zero a hx j (by
    have fix : ∀ s : ℝ, x = coordinate_matrix_linear_map_2 (s • projective_line_zero_count (a.N j)) *ᵥ x := fun s => by_contra fun c => by
      have t := trace_eq_sum_real_embeddings a (Pi.single j 1) hx s
      have e := lie_representation_comparison hx t
      have e2 : ∀ ζ, ‖compatible_residue_maps a (Pi.single j 1) x ζ‖ = sum_100 D x := fun ζ => by
        rw [← norm_residue_map_zero a (Pi.single j 1), ← hp, ← hp, Polynomial.eq_C_of_degree_le_zero h]; simp
      rw [linear_combination_single] at t e
      rw [e2, e2, ← sq, mul_eq_right₀ (pow_pos (inner_product_bound_pos_2 hx) 2).ne', lie_representation_of_adjoint_generation, div_eq_one_iff_eq
        (pow_ne_zero _ (norm_ne_zero_iff.2 (kernel_generators_ne_zero hx t.1))), mul_comm] at e
      exact ((common_zero_iff_of_span_eq D).2.2.2.1 x hx _ t.1 c).ne e
    have h1 := fix 1
    have h2 := fix (-1)
    simp only [coordinate_matrix_mul_vec_expansion, smul_lie, lie_smul] at h1 h2
    linear_combination (norm := module) (2⁻¹ : ℝ) • h2 - (2⁻¹ : ℝ) • h1)
  simp only [← hp]
  exact p.tendsto_norm_atTop d (by
    simp only [norm_mul, norm_I, norm_real, one_mul]
    exact tendsto_norm_atTop_atTop.const_mul_atTop (by simp))

end finite_scale_index.polynomial_differentiation_condition_1.H
