import P.LinearFactorPowDvdOfWeightGap_M46853
import P.ExistsUniformValuationBoundOfIsAlgebra_M77903
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.MapPowAndAevalOfMapMulRight_M29272
import P.FgAdjoinAndIsTranscendenceBasis_M67993
import P.ExistsUniformResidueBound_M58449
import P.DistLeOfRareResidueError_M33054

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.bounded_span_condition
open finite_scale_index finite_scale_index.IsHypersurfacePresentation finite_scale_index.L Matrix Complex Filter Topology
open finite_scale_index.N.A (LocalProjectiveCoordinates ApproximateQuadraticForm)
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition)
open finite_scale_index.N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix exists_image_pair_of_cartier quotient_mk_eq_of_eventually_eq)
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra analytic_germ_iff_analytic_at sum_root_multiplicity_eq_degree)
open finite_scale_index.analytic_on_complex_ball.Y (transform_point chosen_value_spec eventually_analytic_orbit_relation symplectic_transform_formula action_iff_mul_action e_two_zero eq_mul_vec_of_real_pair grw map_of_real_mul_vec_eq_complexify eq_zero_of_recursive_divisibility)
open scoped finite_scale_index.N.monodromy_comparison_condition
variable {D : IsHypersurfacePresentation} {x y e h f a b a' b' : complex_coordinate_condition D.n ℝ} {t : ℝ}

abbrev Q (y : complex_coordinate_condition D.n ℝ) := ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y)
theorem curve_point_vanishing_of_fiber_hypotheses {A : transform_compatible D.n ℝ} (m : ad D.L ℝ y ^ 3 = A) (u : complex_coordinate_condition D.n ℝ) : ⁅y, ⁅y, ⁅y, u⁆⁆⁆ = A *ᵥ u := by
  rw [← m, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
theorem field_range_le_of_ratios_generate (m : y ∈ homogeneous_system_of_integral_extension D.L) : WittCoordinateLift (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D y) y := { exists_image_pair_of_cartier m with
  exists_rational_intertwiner_of_weight_vanishing := fun u => by
    show (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ u = u + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ u
    rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
  valuation_det_le_of_span := fun u => (curve_point_vanishing_of_fiber_hypotheses m.1 u).trans (neg_mulVec _ _) }
theorem matrix_submodule_bound_combined (T : IndicatorDecomposition e h f) : AdjointGeneratingTriple e h f := ⟨fun u => (curve_point_vanishing_of_fiber_hypotheses T.1 u).trans (zero_mulVec u), T.2.1, T.2.2.1, T.2.2.2.trans (neg_smul _ _).symm⟩
theorem bracket_quadratic_form_le (m : y ∈ homogeneous_system_of_integral_extension D.L) (u : complex_coordinate_condition D.n ℝ) : Q y ⁅y, u⁆ ⁅y, u⁆ ≤ Q y u u := by
  have P := field_range_le_of_ratios_generate m
  have := P.dot_mul_vec_nonneg_of_mem (u + ⁅y, ⁅y, u⁆⁆)
  simp only [map_add, LinearMap.add_apply, P.definable_formula_exists_arrays, P.approximate_quadratic_form_comm ⁅y, ⁅y, u⁆⁆ u] at this
  linarith [P.matrix_condition_quadratic_update u ⁅y, u⁆, P.matrix_condition_quadratic_update ⁅y, u⁆ u, P.exi_104 y u ⁅y, u⁆]
theorem quadratic_sub_and_cross_le (m : y ∈ homogeneous_system_of_integral_extension D.L) (u v : complex_coordinate_condition D.n ℝ) : Q y (u - v) (u - v) ≤ 2 * (Q y u u + Q y v v) ∧ 2 * Q y u v ≤ Q y u u + Q y v v := by
  have a := (field_range_le_of_ratios_generate m).dot_mul_vec_nonneg_of_mem (u + v)
  have b := (field_range_le_of_ratios_generate m).dot_mul_vec_nonneg_of_mem (u - v)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, (field_range_le_of_ratios_generate m).approximate_quadratic_form_comm v u] at a b ⊢
  constructor <;> linarith

def complex_of_rooted_direction_system (a b : complex_coordinate_condition D.n ℝ) : complex_coordinate_condition D.n ℂ := block_mem_lie_algebra_iff a + I • block_mem_lie_algebra_iff b
theorem exists_period_of_complex_structure (v : complex_coordinate_condition D.n ℂ) : ∃ a b, v = complex_of_rooted_direction_system a b := ⟨fun i => (v i).re, fun i => (v i).im, funext fun i => by simp [complex_of_rooted_direction_system, block_mem_lie_algebra_iff, mul_comm I]⟩
theorem complex_embedding_eq_pair_zero : block_mem_lie_algebra_iff a = complex_of_rooted_direction_system a 0 := funext fun i => by simp [complex_of_rooted_direction_system, block_mem_lie_algebra_iff]
theorem valuation_estimate_injective (k : complex_of_rooted_direction_system a b = complex_of_rooted_direction_system a' b') : a = a' ∧ b = b' :=
  ⟨funext fun i => by simpa [complex_of_rooted_direction_system, block_mem_lie_algebra_iff] using congrArg re (congrFun k i), funext fun i => by simpa [complex_of_rooted_direction_system, block_mem_lie_algebra_iff] using congrArg im (congrFun k i)⟩
theorem imaginary_mul_pair : I • complex_of_rooted_direction_system a b = complex_of_rooted_direction_system (-b) a := funext fun i => by apply Complex.ext <;> simp [complex_of_rooted_direction_system, block_mem_lie_algebra_iff]
theorem pair_transform_mul_vec (M : transform_compatible D.n ℝ) : M.map ofReal *ᵥ complex_of_rooted_direction_system a b = complex_of_rooted_direction_system (M *ᵥ a) (M *ᵥ b) := by rw [complex_of_rooted_direction_system, mulVec_add, mulVec_smul, map_of_real_mul_vec_eq_complexify, map_of_real_mul_vec_eq_complexify, complex_of_rooted_direction_system]
theorem valuation_action_eq_ad : ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ complex_of_rooted_direction_system a b = complex_of_rooted_direction_system ⁅y, a⁆ ⁅y, b⁆ := by rw [ad_complexification, pair_transform_mul_vec]; rfl
theorem real_pairing_eq_sum_1 : (star (complex_of_rooted_direction_system a b) ⬝ᵥ (D.exists_exponential_summability y).map ofReal *ᵥ complex_of_rooted_direction_system a' b').re = Q y a a' + Q y b b' := by
  rw [pair_transform_mul_vec, quotient_mk_eq_of_eventually_eq, quotient_mk_eq_of_eventually_eq]
  generalize D.exists_exponential_summability y *ᵥ a' = c, D.exists_exponential_summability y *ᵥ b' = d
  simp [dotProduct, complex_of_rooted_direction_system, block_mem_lie_algebra_iff, Finset.sum_add_distrib]
theorem evaluation_eq_quadratic_form : exi_107 D y (block_mem_lie_algebra_iff a) = Q y a a := by rw [complex_embedding_eq_pair_zero, exi_107, real_pairing_eq_sum_1]; simp
theorem pair_transform_double_bracket (m : y ∈ homogeneous_system_of_integral_extension D.L) : D.pm y *ᵥ complex_of_rooted_direction_system a b = complex_of_rooted_direction_system ((-2⁻¹ : ℝ) • ⁅y, ⁅y, a - ⁅y, b⁆⁆⁆) ((2⁻¹ : ℝ) • ⁅y, a - ⁅y, b⁆⁆) := by
  rw [IsHypersurfacePresentation.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, IsHypersurfacePresentation.complex_structure_intertwine, valuation_action_eq_ad, valuation_action_eq_ad, lie_sub, lie_sub, (field_range_le_of_ratios_generate m).valuation_det_le_of_span]
  generalize ⁅y, ⁅y, a⁆⁆ = p, ⁅y, ⁅y, b⁆⁆ = q
  generalize ⁅y, a⁆ = r, ⁅y, b⁆ = s
  funext i
  apply Complex.ext <;> simp [complex_of_rooted_direction_system, block_mem_lie_algebra_iff] <;> ring
theorem pair_quadratic_form_eq_half (m : y ∈ homogeneous_system_of_integral_extension D.L) : exi_107 D y (D.pm y *ᵥ complex_of_rooted_direction_system a b) = Q y ⁅y, a - ⁅y, b⁆⁆ ⁅y, a - ⁅y, b⁆⁆ / 2 := by
  rw [pair_transform_double_bracket m, exi_107, real_pairing_eq_sum_1]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, (field_range_le_of_ratios_generate m).definable_formula_exists_arrays]
  ring
theorem pair_transform_unipotent : D.e2 ((I * t) • block_mem_lie_algebra_iff e) *ᵥ complex_of_rooted_direction_system a b =
    complex_of_rooted_direction_system (a - (t ^ 2 / 2) • ⁅e, ⁅e, a⁆⁆ - t • ⁅e, b⁆) (b + t • ⁅e, a⁆ - (t ^ 2 / 2) • ⁅e, ⁅e, b⁆⁆) := by
  simp only [IsHypersurfacePresentation.e2, ad_smul_of_comm_ring, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, valuation_action_eq_ad]
  generalize ⁅e, ⁅e, a⁆⁆ = p, ⁅e, ⁅e, b⁆⁆ = q
  generalize ⁅e, a⁆ = r, ⁅e, b⁆ = s
  funext i
  apply Complex.ext <;> simp [complex_of_rooted_direction_system, block_mem_lie_algebra_iff] <;> ring
theorem valuation_matrix_aeval (m : y ∈ homogeneous_system_of_integral_extension D.L) (r w : complex_coordinate_condition D.n ℂ) : ‖star r ⬝ᵥ (D.exists_exponential_summability y).map ofReal *ᵥ w‖ ≤ (exi_107 D y r + exi_107 D y w) / 2 := by
  obtain ⟨c, c1, k⟩ := exists_norm_eq_mul_self (star r ⬝ᵥ (D.exists_exponential_summability y).map ofReal *ᵥ w)
  have g : exi_107 D y (c • w) = exi_107 D y w := by
    rw [exi_107, exi_107, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, star_def, conj_mul', c1]; simp
  rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul] at k
  obtain ⟨a, b, rfl⟩ := exists_period_of_complex_structure r
  obtain ⟨a', b', s⟩ := exists_period_of_complex_structure (c • w)
  rw [← g, ← ofReal_re ‖_‖, k, s, exi_107, exi_107, real_pairing_eq_sum_1, real_pairing_eq_sum_1, real_pairing_eq_sum_1]
  linarith [(quadratic_sub_and_cross_le m a a').2, (quadratic_sub_and_cross_le m b b').2]

theorem algebraic_adjoin_of_dimension_gap (c : ad D.L ℝ e ^ 3 = 0) (z : ℂ) : ProductFieldAutomorphism D (D.e2 (z • block_mem_lie_algebra_iff e)) ∧ ∀ z', D.e2 ((z + z') • block_mem_lie_algebra_iff e) = D.e2 (z • block_mem_lie_algebra_iff e) * D.e2 (z' • block_mem_lie_algebra_iff e) := by
  have k : ad D.L ℂ (block_mem_lie_algebra_iff e) ^ 3 = 0 := by
    rw [ad_complexification]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [c, map_zero])
  refine ⟨(zilber_pink_height_bound_holds_2 D).1 _ (by rw [ad_smul_of_comm_ring, smul_pow, k, smul_zero]), fun z' => ?_⟩
  rw [add_smul, IsHypersurfacePresentation.e2, ad_add_3]
  rw [pow_three'] at k
  exact scaled_intertwining_add (by simp [ad_smul_of_comm_ring, smul_comm z]) (by simp [ad_smul_of_comm_ring, k]) (by simp [ad_smul_of_comm_ring, k])
def integral_and_residue_independent (e : complex_coordinate_condition D.n ℝ) (s : ℝ) : transform_compatible D.n ℝ := 1 + s • ad D.L ℝ e + (s ^ 2 / 2) • (ad D.L ℝ e * ad D.L ℝ e)
theorem scaled_ad_eq_complexification (s : ℝ) : D.e2 ((s : ℂ) • block_mem_lie_algebra_iff e) = (integral_and_residue_independent e s).map ofReal := by
  rw [IsHypersurfacePresentation.e2, ad_smul_of_comm_ring, ad_complexification, smul_pow, pow_two (Matrix.map _ _)]
  ext i j
  simp [integral_and_residue_independent, mul_apply, one_apply, apply_ite]
  ring
theorem preserves_bracket_and_form {g : transform_compatible D.n ℝ} (k : ProductFieldAutomorphism D (g.map ofReal)) : (∀ u v : complex_coordinate_condition D.n ℝ, ⁅g *ᵥ u, g *ᵥ v⁆ = g *ᵥ ⁅u, v⁆) ∧
    ∀ y u v, Q (g *ᵥ y) (g *ᵥ u) (g *ᵥ v) = Q y u v := by
  have j : ProductFieldAutomorphism D g := ⟨isUnit_iff_ne_zero.2 fun z => k.1.ne_zero ((ofRealHom.map_det g).symm.trans (by rw [z, map_zero])), fun u =>
    Matrix.map_injective ofReal_injective ((Matrix.map_mul (f := ofRealHom)).trans (Eq.trans
      (by have := k.2 (block_mem_lie_algebra_iff u); simp only [map_of_real_mul_vec_eq_complexify, ad_complexification] at this; exact this) (Matrix.map_mul (f := ofRealHom)).symm))⟩
  refine ⟨fun u v => (SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion j.2 u v).symm, fun y u v => ?_⟩
  rw [quotient_mk_eq_of_eventually_eq, quotient_mk_eq_of_eventually_eq, analytic_on_complex_ball.P.form_matrix_transform j, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec v,
    nonsing_inv_mul _ j.1, one_mulVec, one_mulVec]
theorem trdeg_of_independent_coordinate_polynomials {g : transform_compatible D.n ℂ} (hx : x ∈ D.X) (k : ProductFieldAutomorphism D g) (T : real_pair_transform_condition D g x y) (v : complex_coordinate_condition D.n ℂ) : (D.pm x *ᵥ v = 0 → D.pm y *ᵥ g *ᵥ v = 0) ∧
    (D.complex_structure_intertwine x *ᵥ v = I • v → D.complex_structure_intertwine y *ᵥ g *ᵥ v = I • g *ᵥ v) := by
  have i := mul_nonsing_inv g k.1
  have u : bounded_lattice_pairs_of_mem D.L (block_mem_lie_algebra_iff y) (block_mem_lie_algebra_iff y - g *ᵥ block_mem_lie_algebra_iff x) := by have := T.2; rwa [hypersurface_evaluation_eq] at this
  have exists_residue_unit_generator := coordinate_condition_of_mem (mem_homogeneous_system_1 T.1)
  refine ⟨fun z => ?_, fun z => (fixed_iff_complex_eigenvector (mem_homogeneous_system_1 T.1)).1 ?_⟩
  · rw [pm_eq_coordinate_eval, ← (adjoint_sub_eq_smul_imaginary_unit exists_residue_unit_generator (u.rel exists_residue_unit_generator)).1, SurjectiveParabolicLieEndomorphism.corrected_block_apply k.2 i, algebra_transform_conjugate (mul_eq_one_comm.1 i), ← pm_eq_coordinate_eval D x, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec v, mul_eq_one_comm.1 i, one_mulVec, ← mulVec_mulVec, z, mulVec_zero, mulVec_zero]
  · rw [← fixed_iff_complex_eigenvector (mem_homogeneous_system_1 hx)] at z
    rw [hypersurface_evaluation_eq] at z ⊢
    exact (u.sta_101 exists_residue_unit_generator (SurjectiveParabolicLieEndomorphism.valuation_det_le_of_span k.2 i (coordinate_condition_of_mem (mem_homogeneous_system_1 hx))) _).2 (SurjectiveParabolicLieEndomorphism.up k.2 i z)

theorem norm_at_i_le {F : ℂ → ℂ} {A M : ℝ} {e : ℕ} (d : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (g : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ A * (1 + ‖ζ‖) ^ e) (b : ∀ s : ℝ, ‖F s‖ ≤ M) : ‖F I‖ ≤ M := by
  have q : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → 0 ≤ ((2⁻¹ : ℝ) * (w * w)).im := fun w a b => by
    rw [im_ofReal_mul, mul_im]; nlinarith [mul_nonneg a b]
  have := PhragmenLindelof.quadrant_I (f := fun w => F ((2⁻¹ : ℝ) * (w * w))) (C := M) (z := 1 + I)
    (DifferentiableOn.diffContOnCl fun w m => by
      rw [closure_reProdIm, closure_Ioi] at m
      exact ((d _ (q w m.1 m.2)).comp w (f := fun w : ℂ => (2⁻¹ : ℝ) * (w * w)) (by fun_prop)).differentiableWithinAt)
    ⟨1, one_lt_two, e, Asymptotics.IsBigO.of_bound |A| (eventually_inf_principal.2 (.of_forall fun w m => by
      rw [Real.rpow_one, Real.exp_nat_mul, Real.norm_of_nonneg (by positivity)]
      refine (g _ (q w (le_of_lt m.1) (le_of_lt m.2))).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ e)
        (by positivity) (abs_nonneg A))
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [Real.quadratic_le_exp_of_nonneg (norm_nonneg w), norm_nonneg w]))⟩
    (fun s _ => by simpa only [ofReal_mul] using b (2⁻¹ * (s * s)))
    (fun s _ => by
      rw [show ((2⁻¹ : ℝ) : ℂ) * (s * I * (s * I)) = (-(2⁻¹ * (s * s)) : ℝ) by push_cast; linear_combination 2⁻¹ * s * s * I_mul_I]
      exact b _) (by simp) (by simp)
  rwa [show ((2⁻¹ : ℝ) : ℂ) * ((1 + I) * (1 + I)) = I by push_cast; linear_combination 2⁻¹ * I_mul_I] at this

theorem translate_bound_of_nilpotent_ad (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) (ch : RationalBoxApproximation.differential_continuity_condition_36) {R : ℝ} (local_pair_relation : 0 ≤ R) (c : ad D.L ℝ e ^ 3 = 0) (p : AlgebraicCoordinateData e) (t0 : 0 ≤ t) (hx : x ∈ D.X)
    (k : ∀ y ∈ D.X, ∀ v, exi_107 D D.y₀ (D.pm D.y₀ *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ v) ≤ R * exi_107 D y (D.pm y *ᵥ v))
    (T : D.PeriodUniformization ((I * t) • block_mem_lie_algebra_iff e) x D.y₀) (v : complex_coordinate_condition D.n ℂ) : exi_107 D D.y₀ (D.pm D.y₀ *ᵥ D.e2 ((I * t) • block_mem_lie_algebra_iff e) *ᵥ v) ≤ R * exi_107 D x v := by
  generalize hr : D.pm D.y₀ *ᵥ D.e2 ((I * t) • block_mem_lie_algebra_iff e) *ᵥ v = r
  have m0 : ∀ {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {z : X → ℂ}, z ∈ 𝓡 → theta_conjugation_relation 𝓡 fun q => D.e2 ((z q * t) • block_mem_lie_algebra_iff e) := fun {_ 𝓡 _} z =>
    local_section_family_1.e2 fun i => mul_mem (mul_mem z (𝓡.algebraMap_mem t)) (𝓡.algebraMap_mem (e i))
  have m1 : ∀ {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {z : X → ℂ} {ξ : X → complex_coordinate_condition D.n ℂ}, z ∈ 𝓡 → local_section_family_1 𝓡 ξ → (fun q => star r ⬝ᵥ
      (D.exists_exponential_summability D.y₀).map ofReal *ᵥ D.pm D.y₀ *ᵥ D.e2 (-ξ q) *ᵥ D.e2 ((z q * t) • block_mem_lie_algebra_iff e) *ᵥ v) ∈ 𝓡 := fun z ξ =>
    sum_root_multiplicity_eq_degree (local_section_family_1.const _) ((theta_conjugation_relation.const _).aeval_preserves_congruence ((theta_conjugation_relation.const _).aeval_preserves_congruence (ξ.exi_106.e2.aeval_preserves_congruence ((m0 z).aeval_preserves_congruence (local_section_family_1.const v)))))
  have o : ∀ z : ℂ, 0 ≤ z.im → real_pair_transform_condition D _ x (transform_point x (D.e2 ((z * t) • block_mem_lie_algebra_iff e))) := fun z i => chosen_value_spec (p _ (by simpa using mul_nonneg i t0) x hx)
  obtain ⟨B, hB⟩ := (ch D).2.1.exists_norm_le
  obtain ⟨C, j, -, g⟩ := m1 (𝓡 := grw (fun q : {z : ℂ // 0 ≤ z.im} => 1 + ‖q.1‖) fun q => le_add_of_nonneg_right (norm_nonneg _))
    (z := (·.1)) (ξ := fun q => D.co D.y₀ (transform_point x (D.e2 ((q.1 * t) • block_mem_lie_algebra_iff e)))) ⟨1, 1, one_pos.le, fun q => by simp⟩ fun i =>
      ⟨|B|, 0, abs_nonneg B, fun q => (norm_le_pi_norm _ i).trans ((hB _ ⟨_, (o _ q.2).1, rfl⟩).trans (by simp [le_abs_self]))⟩
  have := norm_at_i_le (M := (exi_107 D D.y₀ r + R * exi_107 D x v) / 2) (fun z i => AnalyticAt.differentiableAt (m1 (𝓡 := analytic_at_subalgebra z) analyticAt_id
    (analytic_germ_iff_analytic_at.2 (eventually_analytic_orbit_relation zilber_pink_height_bound_holds_2 permuted_coordinate_valuation_gap hx (m0 analyticAt_id) (fun q => (algebraic_adjoin_of_dimension_gap c _).1) (o z i)).2.2))) (fun z i => g ⟨z, i⟩) fun s =>
      (valuation_matrix_aeval D.mem _ _).trans (by
        have u := o s (ofReal_im s).ge
        refine div_le_div_of_nonneg_right (add_le_add_right ((k _ u.1 _).trans (mul_le_mul_of_nonneg_left ?_ local_pair_relation)) _) two_pos.le
        have w := (algebraic_adjoin_of_dimension_gap c (s * t)).1
        obtain ⟨a, b, rfl⟩ := exists_period_of_complex_structure v
        rw [id, ← ofReal_mul, scaled_ad_eq_complexification] at *
        rw [pair_transform_mul_vec, pair_quadratic_form_eq_half (mem_homogeneous_system_1 u.1), eq_mul_vec_of_real_pair u, (preserves_bracket_and_form w).1, ← mulVec_sub, (preserves_bracket_and_form w).1, (preserves_bracket_and_form w).2, exi_107, real_pairing_eq_sum_1, lie_sub]
        linarith [(quadratic_sub_and_cross_le (mem_homogeneous_system_1 hx) ⁅x, a⁆ ⁅x, ⁅x, b⁆⁆).1, bracket_quadratic_form_le (mem_homogeneous_system_1 hx) a, bracket_quadratic_form_le (mem_homogeneous_system_1 hx) b, (field_range_le_of_ratios_generate (mem_homogeneous_system_1 hx)).definable_formula_exists_arrays b])
  rw [id, symplectic_transform_formula zilber_pink_height_bound_holds_2 hx (algebraic_adjoin_of_dimension_gap c _).1 T, eq_zero_of_recursive_divisibility, neg_zero, e_two_zero, one_mulVec, hr] at this
  have z : exi_107 D D.y₀ r ≤ _ := (re_le_norm _).trans this
  linarith

theorem shifted_commutator_sandwich_eq_zero (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) (ch : RationalBoxApproximation.differential_continuity_condition_36) : coordinate_field := fun D R e G c p t t0 x hx y T => by
  have X := orbit_eq_of_mem T.1
  refine ⟨translate_bound_of_nilpotent_ad (D := ⟨D.n, D.L, y, mem_homogeneous_system_1 T.1⟩) permuted_coordinate_valuation_gap ch R.cast_nonneg c (fun w i z m => (p w i z (X.le m)).imp fun _ k => ⟨X.ge k.1, k.2⟩) t0
    (X.ge hx) (fun z m => G.symmetric_transform_components z (X.le m) y T.1) ⟨X.ge T.1, T.2⟩, ?_⟩
  rcases t0.eq_or_lt with rfl | t1
  · simp
  have o : ∀ z ∈ Metric.ball (0 : ℂ) t, real_pair_transform_condition D _ y (transform_point y (D.e2 (z • block_mem_lie_algebra_iff e))) := fun z i => chosen_value_spec ((p (z + I * t) (by
    have := (abs_le.1 (abs_im_le_norm z)).1
    rw [mem_ball_zero_iff] at i
    simp; linarith) x hx).imp fun _ k => (action_iff_mul_action zilber_pink_height_bound_holds_2 hx (algebraic_adjoin_of_dimension_gap c _).1 T (algebraic_adjoin_of_dimension_gap c _).1).2 (by rwa [← (algebraic_adjoin_of_dimension_gap c _).2]))
  have s := G.exists_scalar_matrix _ 0 t (fun z i => (o z i).1) fun z i => (eventually_analytic_orbit_relation zilber_pink_height_bound_holds_2 permuted_coordinate_valuation_gap T.1
    (local_section_family_1.e2 fun j => mul_mem (S := Subalgebra ℂ (ℂ → ℂ)) analyticAt_id ((analytic_at_subalgebra z).algebraMap_mem (e j))) (fun q => (algebraic_adjoin_of_dimension_gap c _).1) (o z i)).2.2
  have k : ∀ s : ℝ, |s| = t / 2 → ∀ v, Q y (integral_and_residue_independent e s *ᵥ v) (integral_and_residue_independent e s *ᵥ v) ≤ 2 ^ R * Q y v v := fun r i v => by
    have m : (r : ℂ) ∈ Metric.ball (0 : ℂ) t := by simp [i, t1]
    have u := o r m
    have w := (algebraic_adjoin_of_dimension_gap c r).1
    have := (s r m (integral_and_residue_independent e r *ᵥ v)).2
    rw [scaled_ad_eq_complexification] at u w this
    rwa [eq_mul_vec_of_real_pair u, zero_smul, e_two_zero, symplectic_transform_formula zilber_pink_height_bound_holds_2 T.1 N.AnalyticDerivatives.identity_product_field_automorphism (N.AnalyticDerivatives.real_pair_one T.1), ← quotient_mk_eq_of_eventually_eq, ← quotient_mk_eq_of_eventually_eq, (preserves_bracket_and_form w).2, sub_zero,
      norm_real, Real.norm_eq_abs, i, sub_half, div_div_cancel₀ t1.ne'] at this
  have := qua_113 (exists_image_pair_of_cartier (mem_homogeneous_system_1 T.1)) (u := t • e) (B := 4 * 2 ^ R) fun v => by
    rw [show ⁅t • e, v⁆ = integral_and_residue_independent e (t / 2) *ᵥ v - integral_and_residue_independent e (-(t / 2)) *ᵥ v by
      rw [← sub_mulVec]; exact congrArg (· *ᵥ v) (by rw [ad_smul_of_comm_ring, integral_and_residue_independent, integral_and_residue_independent]; module)]
    linarith [(quadratic_sub_and_cross_le (mem_homogeneous_system_1 T.1) (integral_and_residue_independent e (t / 2) *ᵥ v) (integral_and_residue_independent e (-(t / 2)) *ᵥ v)).1, k _ (abs_of_pos (half_pos t1)) v,
      k _ ((abs_neg _).trans (abs_of_pos (half_pos t1))) v]
  have n : D.n * (4 * 2 ^ R) ≤ A 1 R := by
    have b : 65536 ≤ R := G.cont_diff_at_smul_fderiv_apply.1
    refine le_trans ?_ ((Nat.pow_le_pow_left (show 2 * (4 * 2) ≤ R by omega) R).trans (NumberFieldPolynomials_5.optional_place_transition R))
    rw [mul_pow, mul_pow]
    exact Nat.mul_le_mul (G.cont_diff_at_smul_fderiv_apply.2.1.trans Nat.lt_two_pow_self.le) (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 4))
  rw [Module.finrank_fin_fun, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two, ← evaluation_eq_quadratic_form] at this
  exact this.trans (by exact_mod_cast n)

theorem bound_of_disjoint_prime_supports {n : ℕ} {φ : Fin n → ℝ} {B R : ℝ} (l : n ≤ R) (constantZero_1 : 0 ≤ B) (k : ∀ i, |φ i| ≤ B) : |∑ i, φ i| ≤ R * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun i _ => k i).trans (by simp; gcongr))
theorem cont_diff_at_smul_fderiv_apply {R : ℕ} (s : projective_point_field_condition D.L R) (a : complex_coordinate_condition D.n ℝ) : (∀ b : complex_coordinate_condition D.n ℝ, ‖ad D.L ℝ a *ᵥ b‖ ≤ R ^ 3 * (‖a‖ * ‖b‖)) ∧
    ∀ b, |a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ b| ≤ R ^ 6 * (‖a‖ * ‖b‖) := by
  have l : (D.n : ℝ) ≤ R := by exact_mod_cast s.1
  have k : ∀ (a : complex_coordinate_condition D.n ℝ) i j, |ad D.L ℝ a i j| ≤ R * (‖a‖ * R) := fun a i j => by
    rw [ad, Matrix.sum_apply]
    exact bound_of_disjoint_prime_supports l (by positivity) fun m => (abs_mul _ _).trans_le
      (mul_le_mul (norm_le_pi_norm a m) (by rw [map_apply]; exact_mod_cast s.2 m i j) (abs_nonneg _) (norm_nonneg _))
  refine ⟨fun b => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (bound_of_disjoint_prime_supports l (by positivity) fun j => (abs_mul _ _).trans_le
    (mul_le_mul (k a i j) (norm_le_pi_norm b j) (abs_nonneg _) (by positivity))).trans_eq (by ring), fun b => ?_⟩
  rw [dot_killing_mul_vec_eq_trace_2]
  exact (bound_of_disjoint_prime_supports l (by positivity) fun i => bound_of_disjoint_prime_supports l (by positivity) fun j => (abs_mul _ _).trans_le
    (mul_le_mul (k a i j) (k b j i) (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem exists_bounded_homogeneous_matrix : coordinate_degree_condition := fun D R e h f y t B s m T ne _ exists_extension_matrix_data t0 k l w a => by
  have b : 65536 ≤ R := B
  have r : (2 : ℝ) ≤ R := by exact_mod_cast le_trans (by norm_num) b
  have local_congruence_of_intertwining : ∀ {i j : ℕ}, i ≤ j → (R : ℝ) ^ i ≤ R ^ j := pow_le_pow_right₀ (by linarith)
  have n : 200 * (R ^ 4) ^ 10 ≤ exists_ring_maps_with_nilpotent_images 4 R := by
    have i : ∀ z : ℕ, z ≤ 2 ^ z := fun _ => Nat.lt_two_pow_self.le
    calc _ ≤ R ^ 41 := by rw [← pow_mul, pow_succ' R 40]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 ^ R) ^ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_le_pow_left (i R) R)
      _ ≤ 2 ^ (2 ^ R * 2 ^ R) := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul (i R) (i R))
      _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ R := by
        rw [← pow_add, ← two_mul]
        exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ((Nat.mul_le_pow (by norm_num) R).trans (i _)))
  have o : ∀ {e : complex_coordinate_condition D.n ℝ}, ‖e‖ ≤ R → ∀ u : complex_coordinate_condition D.n ℝ, ‖ad D.L ℝ e *ᵥ u‖ ≤ R ^ 4 * ‖u‖ := fun ne u =>
    ((cont_diff_at_smul_fderiv_apply s _).1 u).trans (by rw [pow_succ _ 3, mul_assoc]; gcongr)
  rw [evaluation_eq_quadratic_form]
  refine (quadratic_form_seminorm_estimate (field_range_le_of_ratios_generate m) (matrix_submodule_bound_combined T) (normSeminorm ℝ _) (c := R ^ 4) (one_le_pow₀ (by linarith)) t0
    (fun a b => ((cont_diff_at_smul_fderiv_apply s a).1 b).trans (mul_le_mul_of_nonneg_right (local_congruence_of_intertwining (by norm_num)) (by positivity))) (fun a => ?_) ?_ (o ne) (o exists_extension_matrix_data)
    (fun u z i => ?_) l a).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast n) (sq_nonneg _))
  · refine ((neg_le_abs _).trans ((cont_diff_at_smul_fderiv_apply s a).2 a)).trans ?_
    rw [mul_pow, ← pow_mul, ← pow_two]
    exact mul_le_mul_of_nonneg_right (local_congruence_of_intertwining (by norm_num)) (sq_nonneg _)
  · refine (qua_113 (exists_image_pair_of_cartier m) (B := 1) fun v => (bracket_quadratic_form_le m v).trans_eq (one_mul _).symm).trans ?_
    rw [Module.finrank_fin_fun, mul_one, ← pow_mul]
    exact le_trans (by exact_mod_cast s.1) (le_self_pow₀ (by linarith) (by norm_num))
  · have := k (block_mem_lie_algebra_iff u)
    rw [show ‖block_mem_lie_algebra_iff u‖ = ‖u‖ by simp [block_mem_lie_algebra_iff, Pi.norm_def], complex_embedding_eq_pair_zero (a := u), pair_transform_unipotent, pair_quadratic_form_eq_half m] at this
    simp only [lie_zero, smul_zero, sub_zero, zero_add, ← i] at this
    rw [mul_pow, ← pow_mul]
    exact (show _ ≤ (2 * R : ℝ) * ‖u‖ ^ 2 by linarith).trans
      (mul_le_mul_of_nonneg_right (le_trans (by nlinarith) (local_congruence_of_intertwining (i := 2) (by norm_num))) (sq_nonneg _))

theorem mem_of_iterate_smul_relation (shifted_commutator_sandwich_eq_zero : coordinate_field) (g : global_valuation_condition_6) (T : IndicatorDecomposition e h f) (p : AlgebraicCoordinateData e) (hx : x ∈ D.X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ y,
    D.PeriodUniformization ((I * t) • block_mem_lie_algebra_iff e) x y → ∀ l w, analytic_shift_condition h l w → Q y w w * (1 + t) ^ l ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨_, g⟩ := g D
  obtain ⟨R₀, G₀, -⟩ := g.exists
  have u := fun z : ℝ => tendsto_natCast_atTop_atTop.eventually_ge_atTop z
  obtain ⟨R, ⟨G, -⟩, i, j, k, l⟩ := (g.and ((u ‖e‖).and ((u ‖h‖).and ((u ‖f‖).and (u (R₀ * ∑ i, ∑ j, |D.exists_exponential_summability x i j|)))))).exists
  refine ⟨_, Nat.cast_nonneg _, fun t t0 y z m w a => evaluation_eq_quadratic_form (y := y) ▸ exists_bounded_homogeneous_matrix D R e h f y t G.cont_diff_at_smul_fderiv_apply.1 G.cont_diff_at_smul_fderiv_apply.2 (mem_homogeneous_system_1 z.1) T i j k t0 (fun v =>
    ((shifted_commutator_sandwich_eq_zero D R₀ e G₀ T.1 p t t0 x hx y z).1 v).trans (le_trans ?_ (mul_le_mul_of_nonneg_right l (sq_nonneg _)))) m w a⟩
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((re_le_norm _).trans (norm_sum_le_of_le _ fun i _ => ?_)) R₀.cast_nonneg
  rw [norm_mul, pow_two, mul_left_comm, Finset.sum_mul]
  exact mul_le_mul (by simpa using norm_le_pi_norm v i) ((norm_sum_le Finset.univ fun j => (D.exists_exponential_summability x i j : ℂ) * v j).trans (Finset.sum_le_sum fun j _ => by
    simpa using mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _))) (norm_nonneg _) (norm_nonneg _)

theorem eval_weighted_scaling (shifted_commutator_sandwich_eq_zero : coordinate_field) (g : global_valuation_condition_6) : lie_matrix_subgroup := fun D e h f T p x hx => by
  obtain ⟨C, C0, o⟩ := mem_of_iterate_smul_relation shifted_commutator_sandwich_eq_zero g T p hx
  have tez_100 : ∀ {u}, analytic_shift_condition h 1 u ↔ ⁅h, u⁆ = (1 : ℝ) • u := by simp only [analytic_shift_condition, Int.cast_one]; rfl
  have twm_100 : ∀ {u}, analytic_shift_condition h 2 u ↔ ⁅h, u⁆ = (2 : ℝ) • u := by simp only [analytic_shift_condition, Int.cast_ofNat]; rfl
  have T' := matrix_submodule_bound_combined T
  obtain ⟨u, v, c, u1, v1, c1, k⟩ := (field_range_le_of_ratios_generate (mem_homogeneous_system_1 hx)).star T' fun a m w i j n ε ε0 => by
    have t0 : 0 ≤ C * ‖w‖ ^ 2 / ε := by positivity
    obtain ⟨y, z⟩ := p (I * (C * ‖w‖ ^ 2 / ε : ℝ)) (by rwa [I_mul_im, ofReal_re]) x hx
    have b := o _ t0 y z 1 w (tez_100.2 n)
    have d := (trdeg_of_independent_coordinate_polynomials hx (algebraic_adjoin_of_dimension_gap T.1 _).1 z (complex_of_rooted_direction_system a m)).2 (by rw [IsHypersurfacePresentation.complex_structure_intertwine, valuation_action_eq_ad, imaginary_mul_pair, i, j])
    rw [pair_transform_unipotent, IsHypersurfacePresentation.complex_structure_intertwine, valuation_action_eq_ad, imaginary_mul_pair] at d
    refine ⟨C * ‖w‖ ^ 2 / ε, _, exists_image_pair_of_cartier (mem_homogeneous_system_1 z.1), le_of_mul_le_mul_right (a := 1 + C * ‖w‖ ^ 2 / ε) ?_ (by linarith), ?_⟩
    · rw [zpow_one] at b
      rw [mul_add ε, mul_div_cancel₀ _ ε0.ne']
      linarith
    · rw [(field_range_le_of_ratios_generate (mem_homogeneous_system_1 z.1)).exists_rational_intertwiner_of_weight_vanishing, (valuation_estimate_injective d).2, (valuation_estimate_injective d).1]; module
  refine ⟨u, v, tez_100.2 u1, twm_100.2 v1, fun z y map_zeta_ratio_inv_action r => ?_⟩
  rw [twm_100] at map_zeta_ratio_inv_action
  have unit_equation_ratio_height_le : ad D.L ℝ z ^ 3 = 0 := exists_endomorphism_of_transcendence_basis fun _ q => congrArg _ (by
    obtain ⟨a, b, c, d, g, rfl, a1, evr_100, c1, d1, g1⟩ := T'.exists_approx_of_decomposition_invariant q
    have := fun {l q} (m : ⁅h, q⁆ = (l : ℝ) • q) => T'.exi_138 map_zeta_ratio_inv_action (N.A.lie_eigenvalue_add map_zeta_ratio_inv_action (N.A.lie_eigenvalue_add map_zeta_ratio_inv_action m))
    simp [← curve_point_vanishing_of_fiber_hypotheses rfl, this a1 (by norm_num), this evr_100 (by norm_num), this c1 (by norm_num), this d1 (by norm_num), this g1 (by norm_num)])
  have d := (trdeg_of_independent_coordinate_polynomials hx (algebraic_adjoin_of_dimension_gap unit_equation_ratio_height_le I).1 r (complex_of_rooted_direction_system (h + u + v) c)).1 (by rw [pair_transform_double_bracket (mem_homogeneous_system_1 hx), k]; funext i; simp [complex_of_rooted_direction_system, block_mem_lie_algebra_iff])
  have int_matrix_to_rat : ⁅z, h + u + v⁆ = (-2 : ℝ) • z := by
    rw [lie_add, lie_add, T'.exi_138 map_zeta_ratio_inv_action u1 (by norm_num), T'.exi_138 map_zeta_ratio_inv_action v1 (by norm_num), ← lie_skew, map_zeta_ratio_inv_action]; module
  rw [← mul_one I, ← ofReal_one, pair_transform_unipotent, pair_transform_double_bracket (mem_homogeneous_system_1 r.1), show (0 : complex_coordinate_condition D.n ℂ) = complex_of_rooted_direction_system 0 0 from funext fun i => by simp [complex_of_rooted_direction_system, block_mem_lie_algebra_iff]] at d
  refine (field_range_le_of_ratios_generate (mem_homogeneous_system_1 r.1)).exi_106 T' u1 v1 (c := c + (-2 : ℝ) • z) (by rw [lie_add, lie_smul, c1, map_zeta_ratio_inv_action]; module) ?_
  simpa only [int_matrix_to_rat, T'.exi_138 map_zeta_ratio_inv_action c1 (by norm_num), lie_smul, lie_self, lie_zero, smul_zero, sub_zero, one_smul, smul_eq_zero, inv_eq_zero,
    two_ne_zero, false_or] using (valuation_estimate_injective d).2

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.bounded_span_condition
