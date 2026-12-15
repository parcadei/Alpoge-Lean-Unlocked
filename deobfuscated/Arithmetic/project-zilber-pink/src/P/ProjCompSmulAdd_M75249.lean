import P.FactorialMulEntryIntegral_M85756
import P.ExistsBoundedLevelMultiplier_M93713
import P.AnalyticAtOfLocalCondition_M64508

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.LocalPolynomialHeights
open finite_scale_index Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction Function
open W (valuative_differential_condition bounded_presentation_embedding differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation)
open polynomial_differentiation_condition_1 (pairing_condition_of_abs_det_le FilteredRationalSection Sig_100 zilber_pink_height_conjecture)
open analytic_on_complex_ball (local_parameter smooth_continuity_condition_2)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients matrix_action_mem_of_maps_le)
open NumberFieldPolynomials_5 (polynomial_sum_range_bound algebraic_relation_of_cofinite_specializations exists_uniform_valuation_bound_of_is_algebraic exists_bounded_conjugate_cocharacter trace_mul_nilpotent_eq_zero)
variable {F : ℕ → ℕ} {H D : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {N : ℕ} {v : transform_compatible D.n ℤ}

theorem proj_comp_smul_add (p : φᵀ * scaled_mul_mem_filtration D.L ℚ * (φ * ψ) = φᵀ * scaled_mul_mem_filtration D.L ℚ) (is_compatible_lie_extension : 0 < N) (e : v.map (Int.cast : ℤ → ℚ) = (N : ℚ) • (φ * ψ)) {η : matrix_transformation_group D.n}
    (a : real_matrix_condition D.L D.y₀ η) : D.HomogeneousMetricData ((matrix_root_coroot_axioms φ).map (pairing_condition_of_abs_det_le η).mulVecLin) N (η.1 * v * η⁻¹.1) := ⟨is_compatible_lie_extension, fun x => by
  rw [show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ((η.1 * v * η⁻¹.1) *ᵥ x) = (pairing_condition_of_abs_det_le η * (N : ℚ) • (φ * ψ) * pairing_condition_of_abs_det_le η⁻¹) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x from funext fun i =>
    ((Int.castRingHom ℚ).map_mulVec _ _ i).trans (by rw [Matrix.map_mul, Matrix.map_mul, ← e]; rfl)]
  refine ⟨⟨_, ⟨(N : ℚ) • ψ *ᵥ pairing_condition_of_abs_det_le η⁻¹ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x, trivial, rfl⟩, ?_⟩, ?_⟩
  · simp only [mulVecLin_apply, ← mulVec_mulVec, smul_mulVec, mulVec_smul]
  rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
  exact ske_100 (mixed_monomial_coordinate η).1 (transpose_mul_form_mul_eq_1 a) scaled_mul_mem_filtration_transpose p _ _ w⟩

theorem matrix_estimate_of_smooth_continuity (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (split_frame_polynomial_bound : is_adjoint_weight_basis.differential_integrality_property) (red : finite_scale_index.valuation_reduction_principle) (witt_linear_map : finite_scale_index.F.multivariate_polynomial_data_condition) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis) (bp : analytic_on_complex_ball.linear_relations_analytic_matrix_condition) (sl : analytic_on_complex_ball.analytic_matrix_condition) (matrix_lattice_of_coprime_level : analytic_on_complex_ball.finite_family_type)
    (fg : is_adjoint_weight_basis.differential_integrality_1) (lie_compatible_arithmetic_action : finite_scale_index.F.continuous_polynomial_condition_36) (g : GradedFractionGenerators F) (pow_100 : valuation_reduction_principle F) : measure_continuity_condition_5 F := fun H D φ R residue_fiber_transform h_loc_14320 s' s sq b em B t M lv => by
  obtain ⟨h, e0, -⟩ := centralizer_vanishing_criterion s' s b
  obtain ⟨j, eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := differential_integrality_reduction cn exists_bounded_integer_kernel_generators split_frame_polynomial_bound red witt_linear_map h_loc_2298 bp sl matrix_lattice_of_coprime_level fg is_adjoint_weight_basis.IntegralMatrixPolynomials.exists_adic_lift_of_saturated D H φ R R s s' b
  have e1 := (Nat.div_le_self D.n H.n).trans h_loc_14320.2.1.1
  generalize D.n / H.n = e at h e0 derivation_coordinate_eq_sum deriv_eq_sub_base_value tensor_valuation_bound e1
  have n0 : (scaled_mul_mem_filtration H.L ℤ).det ≠ 0 := fun z => killing_det_ne_zero (R := ℚ) H.mem (((Int.castRingHom ℚ).map_det (scaled_mul_mem_filtration H.L ℤ)).symm.trans (by rw [z, map_zero]))
  have hq := factorial_mul_entry_integral sq
  obtain ⟨ψ, i, p, hd⟩ := integral_form_similarity_bound (κ := scaled_mul_mem_filtration D.L ℤ) e0 n0 (Matrix.map_injective (Rat.cast_injective (α := ℝ)) (show exists_positive_trace_ratio _ = exists_positive_trace_ratio _ by
    have k : ∀ D : IsHypersurfacePresentation, exists_positive_trace_ratio ((scaled_mul_mem_filtration D.L ℤ).map (Int.cast : ℤ → ℚ)) = scaled_mul_mem_filtration D.L ℝ := fun _ => Matrix.ext fun _ _ => Rat.cast_intCast _
    rw [matrix_transform_mul_1, matrix_transform_mul_1, k]
    exact h.scaled_mul_mem_filtration.trans (by rw [← k]; ext; simp [exists_positive_trace_ratio]))) hq
  have t1 := g.mono t
  have t2 := t1.trans (indicator_transform_le_smul g _)
  have t0 := (indicator_transform_le_smul g R).trans t2
  have definable_vector_combination : ContainsSpecialLinear_1 (F (F B)) := residue_fiber_transform.1.trans t0
  have h_le_8259 := (toF g (NumberFieldPolynomials_5.abs_det_le_of_expression_bound residue_fiber_transform.1 ⟨residue_fiber_transform.2.1.1, fun i k m => Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le (residue_fiber_transform.2.1.2 i k m))⟩)).trans t2
  have bracket_quadratic_form_le : R.factorial ≤ F (F B) := (toF g (j := 1) (trace_mul_nilpotent_eq_zero residue_fiber_transform.1 (j := 0) le_rfl)).trans t2
  have exists_symplectic_action_with_shift : e * (scaled_mul_mem_filtration H.L ℤ).det.natAbs ^ 2 * R.factorial * R.factorial ≤ A 4 (F (F B)) :=
    exists_bounded_conjugate_cocharacter definable_vector_combination (exists_bounded_conjugate_cocharacter definable_vector_combination (exists_bounded_conjugate_cocharacter definable_vector_combination (polynomial_sum_range_bound (e1.trans t0)) (exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination (j := 0) h_le_8259 (algebraic_relation_of_cofinite_specializations definable_vector_combination (by omega)))) (polynomial_sum_range_bound bracket_quadratic_form_le)) (polynomial_sum_range_bound bracket_quadratic_form_le)
  have is_compatible_lie_extension := mul_pos (mul_pos (mul_pos e0 (pow_pos (Int.natAbs_pos.2 n0) 2)) R.factorial_pos) R.factorial_pos
  generalize e * (scaled_mul_mem_filtration H.L ℤ).det.natAbs ^ 2 * R.factorial = d at hd is_compatible_lie_extension exists_symplectic_action_with_shift
  generalize R.factorial = q at hq is_compatible_lie_extension exists_symplectic_action_with_shift
  choose v wed_100 using fun a c => Subring.mem_bot.1 (sum_mem (t := Finset.univ) fun u _ => mul_mem (hq a u) (hd u c))
  replace wed_100 : (of v).map (Int.cast : ℤ → ℚ) = ((d * q : ℕ) : ℚ) • (φ * ψ) := Matrix.ext fun a c => (wed_100 a c).trans (by
    simp only [Matrix.smul_apply, mul_apply, smul_eq_mul, Finset.mul_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨L, hL⟩ : ∃ L, 2 * (F (F R) * (d * q) ^ 2) + 1 = L := ⟨_, rfl⟩
  have L1 : L ≤ A 8 (F (F B)) := hL.ge.trans (NumberFieldPolynomials_5.ad definable_vector_combination (exists_bounded_conjugate_cocharacter definable_vector_combination (algebraic_relation_of_cofinite_specializations definable_vector_combination (by omega))
    (exists_bounded_conjugate_cocharacter definable_vector_combination (polynomial_sum_range_bound (g.mono t1)) (exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination exists_symplectic_action_with_shift (algebraic_relation_of_cofinite_specializations definable_vector_combination (by omega))))) (algebraic_relation_of_cofinite_specializations definable_vector_combination (by omega)))
  have FreeGradedGenerators : M * L * (d * q) ≤ A 10 (F (F B)) := exists_bounded_conjugate_cocharacter definable_vector_combination (exists_bounded_conjugate_cocharacter definable_vector_combination (polynomial_sum_range_bound (lv.2.2.trans ((indicator_transform_le_smul g _).trans (indicator_transform_le_smul g _)))) L1) (NumberFieldPolynomials_5.up exists_symplectic_action_with_shift)
  have M0 := mul_pos (mul_pos lv.1 (show 0 < L by omega)) is_compatible_lie_extension
  have lie_word_functional_list := (lv.2.1.mul_right L).mul_right (d * q)
  have f2 : ∀ {a j}, a ≤ A j (F (F B)) → j ≤ 18 → a ≤ F (F (F (F B))) := fun u w => u.trans ((stage_bound_mono_1 w _).trans (graded_bound_le_iterate g 2 _))
  have bracket_eq_zero_of_fixed : ∀ B, A 9 (F (F (F (F (F B))))) ≤ mem_succ_of_bounded_iteration F B := fun B => (g.le _).trans (map_mul_eq_trace_mul g (j := 6) (k := 99) (by omega) B)
  obtain ⟨w, r, z, E, V⟩ := em _ (f2 (j := 0) t0 (by omega)) _ ⟨M0, lie_word_functional_list, f2 FreeGradedGenerators (by omega)⟩
  obtain ⟨q', q0, definable_formula_exists_arrays, affine_lie_morphism_of_torsion_fixed⟩ := is_adjoint_weight_basis.IntegralMatrixPolynomials.exists_bounded_level_multiplier D H φ _ s s' ⟨is_adjoint_weight_basis.Int_101.matrix_condition_mono b.1 t0, b.2.1, b.2.2.1, b.2.2.2.1,
    b.2.2.2.2.1.trans (Nat.cast_le.2 t0), b.2.2.2.2.2⟩ ((Int.natCast_natAbs _).symm.trans_le (Nat.cast_le.2 h_le_8259))
  replace affine_lie_morphism_of_torsion_fixed := fun γ m => (affine_lie_morphism_of_torsion_fixed _ γ m).imp fun _ u => And.intro (generated_le_of_subset (dvd_mul_left (M * L * (d * q)) 3) u.1) u.2
  have l := is_adjoint_weight_basis.PolynomialRelations_8.field_tower_polynomial_criterion (D := H) (mul_pos M0 q0) (lie_word_functional_list.mul_right q')
  have l' := Subgroup.relIndex_dvd_of_le_left (H.norm_kronecker_eq_mul 3) (show _ ≤ exists_simple_lie_algebra_realization (CompatibleLevelOperators φ) (H.norm_kronecker_eq_mul M) (D.norm_kronecker_eq_mul (M * L * (d * q))) from fun γ m =>
    mem_restricted_projection_iff.2 ⟨generated_le_of_subset (((dvd_mul_right M L).mul_right _).mul_right q') m, affine_lie_morphism_of_torsion_fixed γ m⟩)
  have auxiliary_height_bound : ContainsSpecialLinear_1 (F (F (F (F (F B))))) := (f2 (j := 0) definable_vector_combination (by omega)).trans (indicator_transform_le_smul g _)
  have hh : H.Hom D φ := ⟨b.2.2.1, b.2.2.2.1⟩
  have eva_104 : q' ≤ A 2 (F (F B)) := definable_formula_exists_arrays.trans (exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination (NumberFieldPolynomials_5.ad definable_vector_combination (j := 0) le_rfl (algebraic_relation_of_cofinite_specializations definable_vector_combination (by omega))) (algebraic_relation_of_cofinite_specializations definable_vector_combination (by omega)))
  have v1 : (M * L * (d * q) * q') ^ H.n ^ 2 ≤ A 12 (F (F B)) :=
    exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination (exists_bounded_conjugate_cocharacter definable_vector_combination FreeGradedGenerators (NumberFieldPolynomials_5.up eva_104)) (exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination (j := 10) (polynomial_sum_range_bound (residue_fiber_transform.2.1.1.trans t0)) (algebraic_relation_of_cofinite_specializations definable_vector_combination (by omega)))
  have v2 : e * w + r ≤ A 9 (F (F (F (F (F B))))) := NumberFieldPolynomials_5.ad auxiliary_height_bound (exists_bounded_conjugate_cocharacter auxiliary_height_bound (j := 7) (polynomial_sum_range_bound ((f2 (j := 0) (e1.trans t0) (by omega)).trans
    (indicator_transform_le_smul g _))) (polynomial_sum_range_bound (le_of_add_le_left E.pos.2.2.2.2))) (polynomial_sum_range_bound (le_of_add_le_right E.pos.2.2.2.2))
  refine ⟨exists_simple_lie_algebra_realization (CompatibleLevelOperators φ) (H.norm_kronecker_eq_mul M) (D.norm_kronecker_eq_mul (M * L * (d * q))), fun _ m => (mem_restricted_projection_iff.1 m).1, e * w, r, fun y => j y ^ w • z (exists_positive_trace_ratio φ *ᵥ y),
    ⟨⟨fun _ m => generated_le_of_subset lv.2.1 (mem_restricted_projection_iff.1 m).1, Nat.pos_of_dvd_of_pos l' l.2.1, ((Nat.le_of_dvd l.2.1 l').trans l.2.2).trans
      ((polynomial_sum_range_bound ((f2 v1 (by omega)).trans (indicator_transform_le_smul g _))).trans (bracket_eq_zero_of_fixed B))⟩, v2.trans (bracket_eq_zero_of_fixed B), fun B' u y c => ?_⟩,
    ⟨fun i => ope_100.2 (And.intro (deriv_eq_sub_base_value _ _ w _ lie_word_functional_list affine_lie_morphism_of_torsion_fixed (E.exists_valuation_comparison_family i)).1 fun γ m y hy => (mem_restricted_projection_iff.1 m).2.elim fun δ k =>
      derivation_coordinate_eq_sum _ w _ lie_word_functional_list (E.exists_valuation_comparison_family i) δ k.1 _ γ (mem_restricted_projection_iff.1 m).1 k.2 y hy), mul_pos e0 E.pos.2.2.2.1, fun k f c =>
        entry_le_of_scaled_matrix (tensor_valuation_bound _ w r z _ 3 k f E three_pos c)⟩, fun x hx x' hx' ⟨c, c0, k⟩ => ?_⟩
  · obtain ⟨n, a, a0, a1⟩ := V (F (F (F (F B')))) (monotone_iterate_of_graded_generators g 4 u) _ ⟨commute_adjoin_of_commute_pow hh c.1, valuation_parameter_mono (valuation_parameter_action_bound (residue_fiber_transform.1.trans (t.trans u)) (residue_fiber_transform.2.1.1.trans (t.trans u))
      (iterated_ideal_bounds_mono sq (t.trans u)) c.2) ((toF g (j := 2) le_rfl).trans (map_mul_eq_trace_mul g (j := 1) (k := 4) (by omega) B'))⟩
    have := pow_ne_zero w (eventually_eq_of_equal_invariants y c.1.1)
    exact ⟨smul_ne_zero this n, a / j y ^ w, div_ne_zero a0 this, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ this]; exact is_dependent_over_set_mono (a1 i) ((le_expanded_bound_of_level_le 9 _).trans (bracket_eq_zero_of_fixed B'))⟩
  obtain ⟨γ, m, k⟩ := E.sep _ (rational_matrix_bound_base hh hx) _ (rational_matrix_bound_base hh hx') ⟨(j x' ^ w)⁻¹ * (c * j x ^ w), mul_ne_zero (inv_ne_zero (pow_ne_zero w (eventually_eq_of_equal_invariants _ hx')))
    (mul_ne_zero c0 (pow_ne_zero w (eventually_eq_of_equal_invariants _ hx))), by
      rw [mul_smul, mul_smul]; exact (eq_inv_smul_iff₀ (pow_ne_zero w (eventually_eq_of_equal_invariants _ hx'))).2 k⟩
  obtain ⟨η, n, y⟩ := (pow_100 D R h_loc_14320).1 _ (rational_matrix_bound_base hh hx')
  have norm_sq_mul_pow_le_sum_of_squares : ∀ η' ∈ D.norm_kronecker_eq_mul 3, ∀ x ∈ H.X, arithmeticAction_1 η (exists_positive_trace_ratio φ *ᵥ x') = arithmeticAction_1 η' (exists_positive_trace_ratio φ *ᵥ x) → ∀ a c,
      |(η'.1 * of v * η'⁻¹.1) a c| ≤ (F (F R) * (d * q) ^ 2 : ℕ) := fun η' n x hx k a c =>
    ((pow_100 D _ (height_growth_bounds_mono h_loc_14320 (indicator_transform_le_smul g R))).2.1 _ _ _ _ y (by
      rw [k, ← is_adjoint_weight_basis.PolynomialRelations_8.induced_action_eq_arithmetic_action]
      exact (lie_compatible_arithmetic_action D D _ _ _ (is_adjoint_weight_basis.PolynomialRelations_8.sum_imaginary_smul_eq n) (lie_compatible_of_small_range ⟨rational_matrix_bound_base hh hx, (chart_fiber_eq s' s b).1.2.1, map_mem_of_generators_mem φ ▸ ⟨_, mem_derivation_residue_set_top, rfl⟩⟩)).1)
      (proj_comp_smul_add p is_compatible_lie_extension wed_100 (la n)) a c).trans_eq (by norm_cast)
  have cm := congrArg (Int.castRingHom ℚ).mapMatrix (commute_of_bounded_conjugates (((canonical_heights D _).1 γ).1 (generated_le_of_subset (hL.dvd.trans ((dvd_mul_left L M).mul_right _)) m)).2
    (norm_sq_mul_pow_le_sum_of_squares η n x' hx' rfl) (norm_sq_mul_pow_le_sum_of_squares _ (mul_mem n (generated_le_of_subset lie_word_functional_list m)) x hx (by rw [analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, ← k])))
  rw [map_mul, map_mul, show (Int.castRingHom ℚ).mapMatrix (of v) = _ from wed_100, mul_smul_comm, smul_mul_assoc] at cm
  obtain ⟨δ, u1, mem_subfield_of_algebraic_sequence, -⟩ := rational_matrix_denominator_bound_1 i hh.1 hd hq (fun g A a e _ x hx => h.adjoin_generator_comparison (Nat.cast_pos.2 e0) (by
    rw [add_zero, ← intertwine_mul_vec (show exists_congruent_lift_of_small_coordinates ℝ g * exists_positive_trace_ratio φ = exists_positive_trace_ratio φ * exists_positive_trace_ratio A by rw [← integral_matrix_cast_eq, ← matrix_transform_mul_1, ← matrix_transform_mul_1, e])]
    exact matrix_action_mem_of_maps_le a (rational_matrix_bound_base hh hx))) m (smul_right_injective _ (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne') cm)
  exact ⟨δ, mem_restricted_projection_iff.2 ⟨generated_le_of_subset (dvd_mul_right M L) u1, γ, m, mem_subfield_of_algebraic_sequence⟩, h.inj (k.trans (arithmetic_action_intertwines_1 mem_subfield_of_algebraic_sequence x))⟩

end PolynomialMethods.AdjointGeneratingTriple.LocalPolynomialHeights
