import P.PowerBasisDifferentBound_M46156

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.Y
open Matrix K A MvPowerSeries IsLocalRing
open BoundedLieFiltration (map_aeval_matrix eval_fixed_of_mem analytic_at_det_of_entries siegel_arithmetic_action_mul one_action_witt_lift induced_homology_map exists_leibniz_correction exists_nonzero_product_inv_mem map_weighted_eval_sum_iff map_canonical_polynomial)
open MonotoneOrbitBounds hiding adjoin_eq_top_of_cover
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p N : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {P Q P' Q' : WittCoordinateLift e} {r : BoundedProductRing e.toLoc} {Λ : growth_subalgebra.IntegralLieBracketBasis e.l}
theorem norm_sq_mul_pow_le_sum_of_squares {g : transform_compatible e.s.N ℂ} {T : transform_compatible e.s.N e.w.V} (q : commuting_span_involution_bound e T = (p : ℂ) ^ N • g) (i j) : e.v.ν (g i j) ≤ p ^ N := by
  have := valuation_bound_of_derivation_basis (T i j)
  rwa [show (T i j : ℂ) = p ^ N * g i j from congrFun₂ q i j, map_mul, map_pow, e.v.hp.2, inv_pow,
    inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.2 (prod_vars_is_homogeneous (p := p)).pos) _), mul_one] at this
theorem coordinate_derivative_of_simple_root {n : ℕ} (n0 : 0 < n) : ∃ t : e.w.V, t ^ n = p ∧ t ≠ 0 ∧ e.v.ν t < 1 ∧ e.v.ν t = (p : ℝ) ^ (-1 / n : ℝ) ∧
    ∀ d < n, (p : ℝ)⁻¹ < e.v.ν t ^ d := by
  obtain ⟨t, q⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) n0
  have u : e.v.ν t ^ n = (p : ℝ)⁻¹ := by rw [← map_pow, q, e.v.hp.2]
  have l : e.v.ν t < 1 := (pow_lt_one_iff_of_nonneg (e.v.ν.nonneg t) n0.ne').1 (u ▸ analytic_composition_bound (e := e.toLoc))
  have z : t ≠ 0 := fun z => (prod_vars_is_homogeneous (p := p)).ne_zero (Nat.cast_eq_zero.1 (by rw [← q, z, zero_pow n0.ne']))
  refine ⟨⟨t, (e.valuation_le_pow_of_mem_pow t).2 l.le⟩, Subtype.ext (by simpa using q), fun w => z (congrArg Subtype.val w), l, ?_,
    fun d c => u ▸ pow_lt_pow_right_of_lt_one₀ (e.v.ν.pos z) l c⟩
  rw [div_eq_mul_inv, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_neg_one, ← u, Real.pow_rpow_inv_natCast (e.v.ν.nonneg t) n0.ne']
theorem exists_quartic_duplication_matrix (E : AdicFiberLiftingHypotheses e) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) {ideal_bound_of_congruent_lifts : matrix_ideal_hypothesis} (abs_sum_le_of_forall_le : local_basis_condition ideal_bound_of_congruent_lifts e.toLoc) {ideal_bound_of_adic_lifting : differential_system_prime_ideal_lifting} (fd : matrix_algebra_property ideal_bound_of_adic_lifting e) {etale_section_comparison : prime_ideal_reduction_condition} (rc : matrix_algebra_property etale_section_comparison e) {valuation_eq_one_and_power_bound : ideal_reduction_condition}
    (real_imag_entry_realizations : matrix_algebra_property valuation_eq_one_and_power_bound e) {exists_local_automorphic_expansion : subspace_weight_under_matrix_action} (exists_integral_regular_representation : matrix_algebra_property exists_local_automorphic_expansion e) {derivation_triple : ideal_condition_6} (nb : local_basis_condition derivation_triple e.toLoc) (not_countable_image_ball : finite_scale_index.E.UnitRatioConditions D) (ψ : LaurentSeriesSpecialization e) (𝔟 : period_map_absolute_value_bound r N)
    (st : 𝔟.RationalBoxApproximation P' Q') (polynomial_degree_bound_1 : P'.a ∈ exists_subgroup_matrix_decomposition D p 3) (h_loc_16070 : Q'.a ∈ exists_subgroup_matrix_decomposition D p 3) (Δ : PowerSeriesFrobeniusLift Λ P) (Δ' : PowerSeriesFrobeniusLift Λ Q) (h_loc_4849 : CompatibleValuationFamily P P') (rho_sq_eq : CompatibleValuationFamily Q Q')
    (pr : Pair p e.H e.μ Λ r.φ₁ (2 * N) 𝔟.G (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (coordinate_bounds_double_dim r.φ₁ 𝔟.G 𝔟.Γ N)) (h_loc_3301 : CoordinateComplexityBounds (2 * N) Λ (coordinate_bounds_double_dim r.φ₁ 𝔟.G 𝔟.Γ N))
    {ξ : BasePointFreeForms Δ.m e.W →+* BasePointFreeForms 1 e.W} {coordinate_values : BasePointFreeForms Δ'.m e.W →+* BasePointFreeForms 1 e.W} {κ κ'} (a : valuation_transform_condition e.H Λ κ) (a' : valuation_transform_condition e.H Λ κ') (f' : RingBifiltration e.H e.μ κ')
    (h_arg_7976 : CoordinateComplexityBounds 0 Λ κ) (h_arg_11829 : CoordinateComplexityBounds 0 Λ κ') (m : dist_le_of_observable_family_close (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ))
    (m' : dist_le_of_observable_family_close (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp coordinate_values)) (t : witt_matrix_compatibility Δ.c r P' 𝔟.h 𝔟.G (ξ.comp Δ.F) (κ * Δ.k.map ξ))
    (t' : witt_matrix_compatibility Δ'.c r Q' (e.twisted_mul_iterate 𝔟.b N 𝔟.h') (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (coordinate_values.comp Δ'.F) (κ' * Δ'.k.map coordinate_values)) {j n : ℕ}
    (chart_linear_comp_eq_transition : r.idempotent_transform_condition Λ j (coordinate_bounds_double_dim r.φ₁ 𝔟.G 𝔟.Γ N)) (l : 2 * j < n) (mono : Monotone r.A) (mem : ∀ d s, r.ι s ∈ r.A d) {u π : r.A (2 * j)}
    (hu : u.1 = p * r.τ⁻¹.1 ^ (2 * j)) (hπ : π.1 = p * r.τ⁻¹.1 ^ j) (pd : BoundedMatrixComparison p (Ideal.span {u}) π)
    (definable_exists_coordinates : ∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ (2 * j) → ∃ ev, r.IntegralMatrixHypotheses (2 * j) t ev) :
    ∃ U U' ev eval_sum_eq_zero_map g, Δ.power_series_evaluation_condition (p ^ (-1 / n : ℝ)) U ev 1 ∧ Δ'.power_series_evaluation_condition (p ^ (-1 / n : ℝ)) U' eval_sum_eq_zero_map g ∧ orbit_approximation (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N) := by
  have h3 := E.binary_cubic_covariant_holds
  obtain ⟨s, s1, s0, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := coordinate_derivative_of_simple_root (e := e) (Nat.zero_lt_of_lt l)
  obtain ⟨ev, v⟩ := definable_exists_coordinates s s2 (determinant_product_equations_of_pos _ l)
  rw [← mul_vec_eq_zero_of_det_ne_zero]
  have sp : s ∣ p := s1 ▸ dvd_pow_self s (Nat.zero_lt_of_lt l).ne'
  have cont_diff_at_smul_fderiv_apply : s ∈ maximalIdeal e.w.V := (e.w.V.valuation_lt_one_iff _).2 (e.toLoc.weight_lt_of_boundary_bound.2 s2)
  obtain ⟨i, hi⟩ : ∃ i : BasePointFreeForms 1 e.W →+* r.A (2 * j), (r.A (2 * j)).subtype.comp i = r.ι := ⟨r.ι.codRestrict _ (mem _), rfl⟩
  have exists_uniform_adjoint_residual_bound : ∀ x, i x = ⟨r.ι x, mem _ x⟩ := fun x => Subtype.ext (RingHom.congr_fun hi x)
  have iX : ∀ b, ev (i (X b)) = s := fun b => by
    rw [Subsingleton.elim b 0, exists_uniform_adjoint_residual_bound, ← v.2.2.2 (r.exists_uniform_valuation_bound_of_is_algebraic.2.2 ▸ mem _ _)]; exact congrArg ev (Subtype.ext r.exists_uniform_valuation_bound_of_is_algebraic.2.2.symm)
  have iC : (ev.comp i).comp C = e.ι := RingHom.ext fun x => (congrArg ev (exists_uniform_adjoint_residual_bound _)).trans (v.2.2.1 x _)
  have n : dist_le_of_observable_family_close (Ideal.span {s}) (e.ι.comp constantCoeff) (ev.comp i) := mab_100 zero_free_polydisc_iff_ring_bifiltration prod_vars_is_homogeneous E.coordinate_weight (has_lift E) iC.symm (fun b => by simp)
    fun b => (iX b).symm ▸ Ideal.mem_span_singleton_self s
  have h_loc_10545 : variables_mem_maximal_ideal_and_extension (ev.comp i) := ⟨fun b => (iX b).symm ▸ cont_diff_at_smul_fderiv_apply, e.K.subtype, iC.symm ▸ rfl⟩
  have h_loc_6495 : π.1 * r.τ.1 ^ j = p := by rw [hπ, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
  have n' : ev π ∈ Ideal.span {s} := Ideal.mem_span_singleton.2 ((mul_dvd_mul_iff_right (pow_ne_zero j s0)).1 (by
    rw [← pow_succ', ← iX 0, ← map_pow ev _ j, ← map_mul, show π * i (X 0) ^ j = p from Subtype.ext (by
      rw [exists_uniform_adjoint_residual_bound]; exact (congrArg (π.1 * · ^ j) r.exists_uniform_valuation_bound_of_is_algebraic.2.2.symm).trans h_loc_6495),
      map_natCast, iX, ← s1]
    exact pow_dvd_pow s (by omega)))
  have com_124 : ∀ {P : WittCoordinateLift e} (Δ : PowerSeriesFrobeniusLift Λ P), Δ.c ∈ e.𝒜 3 ∧ valuation_transform_condition e.H ⊤ Δ.k := fun Δ =>
    ⟨Δ.frobenius_constant_coeff_compatibility.2.elim fun _ w => w.2.1, Δ.iso.1, fun _ _ _ => trivial⟩
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := id chart_linear_comp_eq_transition
  obtain ⟨h_loc_14354, Y, dyadic_quadratic_valuation_bound, ty, fl⟩ := exists_filtered_projection (E.K Λ) Δ'.ok.1 pd (i.comp coordinate_values) (Z := fun b => ⟨_, mono (by omega) (unit_equation_ratio_height_le b)⟩) (map_aeval_matrix a' i) (induced_homology_map f' i)
    (fun b w => map_zeta_ratio_inv_action b fun z => w (Subtype.ext (by simp [z]))) (Γ := (coordinate_bounds_double_dim r.φ₁ 𝔟.G 𝔟.Γ N).map i) fun b b' w => Subtype.ext ((by
      rw [Matrix.map_mul, ((E.K Λ).g_of_lefschetz_and_symmetric_operators _ _ pd.2.2.1 pd.2.2.2.1).map_exp_sub_of_intertwines]
      convert determinant_product_equations_of_fintype
      · exact funext fun b => (mul_assoc π.1 _ _).symm.trans (congrArg (· * Z b) h_loc_6495)
      · rw [← hi]; rfl : RingBifiltration e.H e.μ (Matrix.map (_ * _) (r.A (2 * j)).subtype)) b b' w)
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, -⟩ := ((E.K Λ).ty _ _ _ Δ'.ok.1 _ _ _ _ _ pd dyadic_quadratic_valuation_bound).2 Y ty
  have ty' := pull (E.K Λ) Δ'.ok.1 (E.K ⊤) (projective_chart_valuation_estimate (com_124 Δ').1) (com_124 Δ').2 (inverse_transform_compatible E nb Δ' _) pd dyadic_quadratic_valuation_bound ty
  have lv := fun M q U U' F F' => hom_congruence_of_trace_nondegenerate (M := M) E zero_free_polydisc_iff_ring_bifiltration abs_sum_le_of_forall_le fd rc real_imag_entry_realizations exists_integral_regular_representation ψ 𝔟 q st polynomial_degree_bound_1 h_loc_16070 (com_124 Δ).1 (com_124 Δ').1 ⟨⟨continuity_implies_filtration pr.wn.1, continuity_implies_filtration pr.wn.2⟩, padic_subfield_top pr.up, pr.adjoint_commutator_estimate⟩
    t t' ⟨Z, fun b w => ⟨(map_zeta_ratio_inv_action b w).1, trivial⟩, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ le_rfl hi hu hπ pd (fun w => dyadic_quadratic_valuation_bound (Δ'.F w)) (fun _ => self_adjoint_projection_replace ty' _ _)
      (U := U) (U' := U') (F := F) (F' := F') (s := s) (ev := ev)
  obtain ⟨Γ', h_arg_2863⟩ := pr.up.2.1
  generalize coordinate_bounds_double_dim r.φ₁ 𝔟.G 𝔟.Γ N = Γ at *
  obtain ⟨g₀, symmetric_shear_conjugation, q0⟩ := (h_loc_3301.mul h_arg_7976) _ h_loc_10545
  obtain ⟨g₂, g2, definable_formula_exists_arrays⟩ := h_arg_11829 _ h_loc_10545
  rw [pow_zero, one_smul] at definable_formula_exists_arrays
  have g1 := mul_mem (mul_mem (involution_mem_growth_group E (map_aeval_matrix mixed_anticommutator_eq_scaled_delta ev) fun b b' => (Ideal.span_singleton_le_iff_mem _).2 cont_diff_at_smul_fderiv_apply (by
    obtain ⟨w, z⟩ := Ideal.mem_span_singleton'.1 (y2 b b')
    rw [← supported_monomial_degree_bound ev, ← Matrix.map_sub _ (map_sub ev), map_apply, ← z, map_mul]
    exact Ideal.mul_mem_left _ _ n')) (inv_mem_and_lie_automorphism e.hH.1 g2).1) symmetric_shear_conjugation
  have bracket_quadratic_form_le : commuting_span_involution_bound e ((Y * (κ'.map i)⁻¹ * (Γ * κ).map i).map ev) = (p : ℂ) ^ (2 * N) • (commuting_span_involution_bound e (Y.map ev) * g₂⁻¹ * g₀) := by
    rw [Matrix.map_mul, Matrix.map_mul, map_mul, map_mul, ← Matrix.mul_smul, ← definable_formula_exists_arrays, map_weighted_eval_sum_iff (analytic_at_det_of_entries (map_aeval_matrix a' i))]
    exact congrArg₂ (_ * · * ·) (map_weighted_eval_sum_iff (analytic_at_det_of_entries (map_aeval_matrix (map_aeval_matrix a' i) ev)) _) q0
  generalize commuting_span_involution_bound e (Y.map ev) * g₂⁻¹ * g₀ = g at g1 bracket_quadratic_form_le
  have is_unit_det_of_mem_group := (isUnit_iff_isUnit_det _).1 (inv_mem_and_lie_automorphism e.hH.1 g1).2.1
  have n0 : (p : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (prod_vars_is_homogeneous (p := p)).ne_zero)
  have eva_104 : commuting_span_involution_bound e (((κ⁻¹ * Γ').map i * (κ'.map i * Y⁻¹)).map ev) = (p : ℂ) ^ (2 * N) • g⁻¹ := by
    rw [← nonsing_inv_mul_cancel_left _ (commuting_span_involution_bound e _) is_unit_det_of_mem_group, ← Matrix.mul_one (_ • _), Matrix.smul_mul, ← Matrix.mul_smul]
    refine congrArg _ (smul_right_injective _ n0 ?_)
    simp only
    rw [← Matrix.smul_mul, ← bracket_quadratic_form_le, ← map_mul, ← Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.map _ _), ← Matrix.map_mul,
      Matrix.mul_assoc Γ, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries a), h_arg_2863, matrix_map_smul, supported_monomial_degree_bound, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix a' i)), auxiliary_quartic_bounds mixed_anticommutator_eq_scaled_delta, matrix_map_smul, supported_monomial_degree_bound, smul_smul, ← pow_add, ← two_mul]
    exact (matrix_map_smul _ _ _).trans (by rw [supported_monomial_degree_bound]; simp)
  have e2 : (Δ'.k.map h_loc_14354)⁻¹ * Y * Δ'.k.map (i.comp coordinate_values) * ((κ' * Δ'.k.map coordinate_values)⁻¹ * Γ * (κ * Δ.k.map ξ)).map i =
      (Δ'.k.map h_loc_14354)⁻¹ * (Y * (κ'.map i)⁻¹ * Γ.map i * (κ * Δ.k.map ξ).map i) := by
    simp only [Matrix.mul_inv_rev, Matrix.map_mul, Matrix.mul_assoc, map_weighted_eval_sum_iff (analytic_at_det_of_entries a'), map_weighted_eval_sum_iff (analytic_at_det_of_entries (map_aeval_matrix (com_124 Δ').2 coordinate_values))]
    rw [show (Δ'.k.map coordinate_values).map i = Δ'.k.map (i.comp coordinate_values) from rfl, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix (com_124 Δ').2 _))]
  rw [e2] at lv
  have pm : e.ι p ∈ Ideal.span {s} := map_natCast e.ι p ▸ Ideal.mem_span_singleton.2 sp
  have n₂ : dist_le_of_observable_family_close (Ideal.span {s}) (e.ι.comp (constantCoeff.comp coordinate_values)) (ev.comp h_loc_14354) := weighted_partial_coeff_matrix (fun w => n (coordinate_values w)) (map_derivation_det ev dyadic_quadratic_valuation_bound n')
  have c1 := eval_constant_and_variable_bound E s2 sp (ε := ev.comp (i.comp ξ)) (weighted_partial_coeff_matrix (map_derivation_det e.ι m pm) fun w => n (ξ w))
  have c2 := eval_constant_and_variable_bound E s2 sp (weighted_partial_coeff_matrix (map_derivation_det e.ι m' pm) n₂)
  obtain ⟨⟨_, -, -, f1, -⟩, E₀, h_loc_18639, w₀⟩ := t
  obtain ⟨E₁, o₁, w₁⟩ := t'.2
  obtain ⟨U, r1, u1⟩ := exists_compatible_etale_solution_1 h3 (P := P') (etale_solution_of_power_series (com_124 Δ).1 (by rw [← w₀]; exact polynomial_eq_self) polynomial_degree_bound_1 h_loc_18639) (x' := ev.comp (i.comp (ξ.comp Δ.F)))
    (valuation_sub_lt_one_iff.1 (valuation_sub_lt_one_of_analytic_matrix_bounds s2 fun w => n (ξ (Δ.F w)))) (1 * commuting_span_involution_bound e (Δ.k.map (ev.comp (i.comp ξ))))
  obtain ⟨U', r2, mem_subfield_of_algebraic_sequence⟩ := exists_compatible_etale_solution_1 h3 (P := Q') (etale_solution_of_power_series (com_124 Δ').1 (by rw [← w₁]; exact polynomial_eq_self) h_loc_16070 o₁) (x' := ev.comp (h_loc_14354.comp Δ'.F))
    (valuation_sub_lt_one_iff.1 (valuation_sub_lt_one_of_analytic_matrix_bounds s2 fun w => n₂ (Δ'.F w))) (g⁻¹ * commuting_span_involution_bound e (Δ'.k.map (ev.comp h_loc_14354)))
  obtain ⟨y, b, F, e1, shifted_commutator_sandwich_eq_zero, def_101⟩ := exists_data_of_etale_solution u1
  obtain ⟨y', b', F', h_loc_19995, mul_106, ist_100⟩ := exists_data_of_etale_solution mem_subfield_of_algebraic_sequence
  replace lv := fun M q => lv M q _ _ _ _ (exists_leibniz_correction (exists_nonzero_product_inv_mem (induced_homology_map Δ'.iso.2.1 _) (analytic_at_det_of_entries (map_aeval_matrix (com_124 Δ').2 _))) (exists_leibniz_correction fl (induced_homology_map f1 i))) v n n'
    (residue_map_eq_of_prime r1 e1) (residue_map_eq_of_prime r2 h_loc_19995) shifted_commutator_sandwich_eq_zero mul_106 def_101 ist_100
  obtain ⟨α, hk, distinguished_group_element, -, w⟩ := lv 1 (Nat.coprime_one_left p)
  refine ⟨_, _, _, _, g⁻¹, ⟨combine_submodule_power_bounds h3 h_loc_4849 (residue_map_eq_of_prime r1 e1), c1.1, c1.2, s2, one_mem _, etale_solution_reindex_iff u1 e1⟩,
    ⟨combine_submodule_power_bounds h3 rho_sq_eq (residue_map_eq_of_prime r2 h_loc_19995), c2.1, c2.2, s2, (inv_mem_and_lie_automorphism e.hH.1 g1).1, etale_solution_reindex_iff mem_subfield_of_algebraic_sequence h_loc_19995⟩, ⟨α, hk, distinguished_group_element, eq_of_congruent_coprime_levels h3 fun M _ q => ?_,
      smul_right_injective _ n0 ?_⟩, fun b b' => ⟨norm_sq_mul_pow_le_sum_of_squares eva_104 b b', (nonsing_inv_nonsing_inv _ is_unit_det_of_mem_group).symm ▸ norm_sq_mul_pow_le_sum_of_squares bracket_quadratic_form_le b b'⟩⟩
  · obtain ⟨β, -, -, cg, w'⟩ := lv M q
    rw [eq_of_transformed_eq not_countable_image_ball (Δ'.c.fr _ _ _ ist_100).2.1 (smul_right_injective _ n0 (w.trans w'.symm))]
    exact is_symm_congr (conjugate_lattice_of_inclusion (mul_dvd_mul_left 3 (dvd_pow_self M two_ne_zero)) cg)
  simp only
  rw [Matrix.mul_assoc, ← Matrix.mul_smul, w, Matrix.map_mul (L := κ), ← Matrix.mul_assoc _ (κ.map i), Matrix.mul_assoc _ (Γ.map i),
    ← Matrix.map_mul (L := Γ), ← Matrix.mul_assoc, Matrix.mul_assoc g⁻¹, ← map_mul,
    show Δ'.k.map (ev.comp h_loc_14354) = (Δ'.k.map h_loc_14354).map ev from rfl, ← Matrix.map_mul,
    mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix (com_124 Δ').2 _)), Matrix.map_mul, map_mul, bracket_quadratic_form_le, Matrix.smul_mul, Matrix.mul_smul,
    nonsing_inv_mul_cancel_left _ _ is_unit_det_of_mem_group, Matrix.smul_mul, Matrix.one_mul]
  rfl
theorem prime_ideal_lifting_criterion (ty : ranked_value_intermediate_field_condition) (nat : padic_intertwiner_criterion) (exists_congruent_lift_of_small_coordinates : is_admissible_selector) (fb : ComplexMatrixHypotheses) (weighted_projectors_mul_inverse : growth_subalgebra.zilber_pink_height_bound_13) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (red : valuation_reduction_principle) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (ideal_bound_of_congruent_lifts : matrix_ideal_hypothesis) (derivation_triple : ideal_condition_6)
    (exists_primitive_element_over_basis : pair_lift_with_constant_coefficients) (analytic_at_orbit_coordinates : polynomial_atlas_prime_condition) (den : prime_ideal_congruence_condition) (ideal_condition_of_translation : prime_ideal_lifting_condition_1) (exists_generators_and_derivations : exists_compatible_level_operators) (ideal_bound_of_adic_lifting : differential_system_prime_ideal_lifting) (exists_local_automorphic_expansion : subspace_weight_under_matrix_action) (etale_section_comparison : prime_ideal_reduction_condition) (valuation_eq_one_and_power_bound : ideal_reduction_condition) (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2)
    (prime_condition_of_matrix_lifting : rational_box_approximation_transfer) : exists_matrix_and_inverse_with_valuation_bounds := fun D 𝒞 g complexity_select_option => by
  obtain ⟨c0, -, analytic_at_orbit_coordinates⟩ := analytic_at_orbit_coordinates g.toHomogeneousMonomialCircuit
  obtain ⟨c1, -, den⟩ := den c0 g.toHomogeneousMonomialCircuit
  obtain ⟨c2, -, E⟩ := prime_bound_of_valuation_reduction ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D 𝒞 g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, galois_valuation_estimate⟩ := integral_prime_property_1 ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D 𝒞 g complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, abs_sum_le_of_forall_le⟩ := ideal_bound_of_congruent_lifts _ _ g.H g.hH.1
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, nb⟩ := derivation_triple _ _ g.H g.hH.1
  obtain ⟨valuation_extension_of_approximation, -, exists_primitive_element_over_basis⟩ := exists_primitive_element_over_basis _ _ g.H g.hH.1
  obtain ⟨polynomial_reduction_of_finite_count, -, ideal_condition_of_translation⟩ := ideal_condition_of_translation g.toHomogeneousMonomialCircuit
  obtain ⟨polynomial_criterion_of_valuation_bounds, -, fd⟩ := ideal_bound_of_adic_lifting D 𝒞 g complexity_select_option
  obtain ⟨polynomial_elimination_of_local_criteria, -, exists_integral_regular_representation⟩ := exists_local_automorphic_expansion D 𝒞 g complexity_select_option
  obtain ⟨coeff_add_2, -, rc⟩ := etale_section_comparison D 𝒞 g complexity_select_option
  obtain ⟨valuation_det_le_of_span, -, real_imag_entry_realizations⟩ := valuation_eq_one_and_power_bound D 𝒞 g complexity_select_option
  obtain ⟨cd, -, eventually_analytic_orbit_relation⟩ := eventually_analytic_orbit_relation D 𝒞 g complexity_select_option
  obtain ⟨ce, -, prime_condition_of_matrix_lifting⟩ := prime_condition_of_matrix_lifting D 𝒞 g complexity_select_option
  obtain ⟨c, hc⟩ : ∃ c, c = c0 + c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation + polynomial_reduction_of_finite_count + polynomial_criterion_of_valuation_bounds + polynomial_elimination_of_local_criteria + coeff_add_2 + valuation_det_le_of_span + cd + ce + 1 := ⟨_, rfl⟩
  refine ⟨c, by omega, ?_⟩
  rintro p _ e rfl l r ψ N P h b h' Q Λ Δ Δ' m ⟨𝔞, P₁, Q₁, n1, power_growth_estimate_of_le_pow, ⟨h₂, mQ⟩, sl, st⟩ x x'
  replace E := E p e rfl (by omega)
  obtain ⟨auxiliary_polynomial_substitution_1, galois_valuation_estimate⟩ := galois_valuation_estimate p e rfl (by omega)
  replace auxiliary_polynomial_substitution_1 := fun P Q n => (auxiliary_polynomial_substitution_1 P Q n).1
  replace abs_sum_le_of_forall_le : local_basis_condition ideal_bound_of_congruent_lifts e.toLoc := fun Λ => abs_sum_le_of_forall_le Λ p e.μ prod_vars_is_homogeneous (by omega) (MonotoneOrbitBounds.finsupp_weight_bound e.toHomogeneousMonomialCircuit)
  replace nb : local_basis_condition derivation_triple e.toLoc := fun Λ => nb Λ p e.μ prod_vars_is_homogeneous (by omega) (MonotoneOrbitBounds.finsupp_weight_bound e.toHomogeneousMonomialCircuit)
  replace exists_primitive_element_over_basis := exists_primitive_element_over_basis Λ p e.μ prod_vars_is_homogeneous (by omega) (MonotoneOrbitBounds.finsupp_weight_bound e.toHomogeneousMonomialCircuit)
  obtain ⟨⟨k₁, shifted_commutator_sandwich_eq_zero, -, m1⟩, ⟨k₂, mul_106, -, dot_product_singleton_words⟩, -⟩ := id st
  obtain ⟨rfl, s1⟩ := ((galois_valuation_estimate _ _ _ m).2.2.2.2.1 _ _ _ m1).1 n1
  obtain ⟨-, s2⟩ := ((galois_valuation_estimate _ _ _ dot_product_singleton_words).2.2.2.2.1 _ _ _ mQ).1 power_growth_estimate_of_le_pow
  obtain ⟨a1, -, a3⟩ := analytic_at_orbit_coordinates p e.toLoc rfl (by omega) r Λ 𝔞.b
  obtain ⟨k₃, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, _, w'⟩ := a1 h' x'
  obtain ⟨-, mul_vec_eq_zero_of_det_ne_zero, w⟩ := frobenius_constant_coeff_compatibility E zero_free_polydisc_iff_ring_bifiltration auxiliary_polynomial_substitution_1 Δ m
  have determinant_product_equations_of_pos : e.transform_relation 𝔞.h' (h' * k₃) := transform_relation_trans (transform_relation_symm sl) ⟨k₃, growth_subalgebra.filtration_antitone le_top ad_mul_vec_eq_inclusion_mul_ad_mul_projection, rfl⟩
  obtain ⟨G, G', Γ, extend_integer_vector, d1, d2⟩ := a3 N _ _ _ _ x w w' (hom_100 E 𝔞.ok (transform_relation_trans (transform_relation_trans (transform_relation_symm mul_vec_eq_zero_of_det_ne_zero) s1) (transform_relation_symm ⟨k₁, shifted_commutator_sandwich_eq_zero, rfl⟩)) determinant_product_equations_of_pos)
  obtain ⟨j, chart_linear_comp_eq_transition, exists_uniform_bound_of_bounded_displacement⟩ := den p e.toLoc rfl (by omega) r Λ N _ _ _ _ _ _ extend_integer_vector
  obtain ⟨_, _, γ, w, w', q, transfer_functional, ar, -⟩ := id extend_integer_vector
  obtain ⟨pr, rfl, rfl, -⟩ := (exists_primitive_element_over_basis _ _ N _ _ _ E.coordinate_weight transfer_functional).2.2 1 _ _ _ _ r.exists_uniform_valuation_bound_of_is_algebraic.1 ar
  have integral_realization := (exists_primitive_element_over_basis _ _ N _ _ _ (zero_free_polydisc_iff_ring_bifiltration p 1 _ _ prod_vars_is_homogeneous E.coordinate_weight (has_lift E)).2.2.1 pr).1
  have w₃ := twisted_iterate_lie_congruences (N := N) (mem_group_of_core x) w'
  rw [local_number_field_estimate _ (pow_comp_eq_comp_pow (block_mem_lie_algebra_iff zero_free_polydisc_iff_ring_bifiltration prod_vars_is_homogeneous r.exists_uniform_valuation_bound_of_is_algebraic.1) N)] at w₃
  obtain ⟨ξ, κ, P', evr_100, -, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, t⟩ := transport_level_correspondence (r := r) E zero_free_polydisc_iff_ring_bifiltration nb abs_sum_le_of_forall_le auxiliary_polynomial_substitution_1 Δ m mul_vec_eq_zero_of_det_ne_zero pr.wn.1 w
  obtain ⟨coordinate_values, κ', Q', f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, trace_matrix_mul_vec_eq_zero, t'⟩ := transport_level_correspondence (r := r) E zero_free_polydisc_iff_ring_bifiltration nb abs_sum_le_of_forall_le auxiliary_polynomial_substitution_1 Δ' mQ
    (transform_relation_trans (transform_relation_trans (transform_relation_symm s2) (transform_relation_symm ⟨k₂, mul_106, rfl⟩)) (transform_relation_twisted_iterate determinant_product_equations_of_pos)) integral_realization.wn.2 w₃
  obtain ⟨𝔟, e1, e2, spe_100, st'⟩ := eventually_analytic_orbit_relation p e rfl (by omega) r ψ N 𝔞 _ _ P' Q' _ _ _ st (E.trans (auxiliary_polynomial_substitution_1 _ _ n1) auxiliary_height_bound) (E.trans power_growth_estimate_of_le_pow bracket_eq_zero_of_fixed) ideal_polynomial_data
    (compatible_congruences_top w') determinant_product_equations_of_pos trace_matrix_mul_vec_eq_zero
  obtain ⟨mono, mem, -, ad⟩ := ideal_condition_of_translation p e.toLoc rfl (by omega) r
  obtain ⟨u, π, hu, hπ, pd, definable_exists_coordinates, -⟩ := ad (2 * j) j le_rfl
  obtain ⟨_, _, _, _, β, -, a2, -, -, -, -, a7⟩ := ar
  have h_loc_3301 := (theta_auxiliary_polynomial_bound E zero_free_polydisc_iff_ring_bifiltration (a2 β (by simp)).1 (by rw [(a2 β (by simp)).2, map_one]; exact one_mem _)).mul (coordinate_bounds_constant_map (N := N) (γ := γ)
    (mul_mem (inv_mem_and_lie_automorphism e.hH.1 w'.1).1 w.1) (by rw [← Matrix.mul_smul, ← q, nonsing_inv_mul_cancel_left _ _ (is_unit_det_of_mem_group w'.1)]; rfl))
  rw [← a7, zero_add] at h_loc_3301
  have := exists_quartic_duplication_matrix (ideal_bound_of_adic_lifting := ideal_bound_of_adic_lifting) (etale_section_comparison := etale_section_comparison) (valuation_eq_one_and_power_bound := valuation_eq_one_and_power_bound) (exists_local_automorphic_expansion := exists_local_automorphic_expansion) (n := c * p ^ (N + 1)) E zero_free_polydisc_iff_ring_bifiltration abs_sum_le_of_forall_le (fd p e rfl (by omega))
    (rc p e rfl (by omega)) (real_imag_entry_realizations p e rfl (by omega)) (exists_integral_regular_representation p e rfl (by omega)) nb (exists_generators_and_derivations D _ complexity_select_option e.exi_138).1 ψ ⟨_, _, _, _, _, _, prime_ideal_condition_top extend_integer_vector⟩
    (prime_condition_of_matrix_lifting p e rfl (by omega) r ψ N 𝔟 _ _ _ e1 e2 spe_100 st') polynomial_matrix_data_1 bracket_map_of_fixed_vector Δ Δ' auxiliary_height_bound.1 bracket_eq_zero_of_fixed.1 integral_realization ((coordinate_bounds_of_congruences E zero_free_polydisc_iff_ring_bifiltration (mem_group_of_core x) pr.wn.1 w).coordinate_bounds_double_dim r.exists_uniform_valuation_bound_of_is_algebraic.1 h_loc_3301)
    evr_100 f1 f2 def_100 map_ring_bifiltration_exp_mul_exp par_102 lie_bracket_matrix_intertwine t t' chart_linear_comp_eq_transition (by
      have := exists_uniform_bound_of_bounded_displacement d1 d2
      have : c1 * p ^ N < c * p ^ N := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (prod_vars_is_homogeneous (p := p)).pos N)
      have := Nat.mul_le_mul_left (c * p ^ N) (prod_vars_is_homogeneous (p := p)).two_le
      rw [pow_succ, ← mul_assoc]; omega) mono mem hu hπ pd definable_exists_coordinates
  rwa [Nat.cast_mul, Nat.cast_pow] at this

end finite_scale_index.RankedValueSpace.Y
