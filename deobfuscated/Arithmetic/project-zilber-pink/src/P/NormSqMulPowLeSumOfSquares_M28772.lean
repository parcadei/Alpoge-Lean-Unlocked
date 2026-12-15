import P.DistLeOfRareResidueError_M33054
import P.SumPullbackEqOfBilinearFormEq_M47845

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.N.monodromy_comparison_condition
open Matrix Complex Filter Topology finite_scale_index.L
open NormedSpace (exp)
variable {D : IsHypersurfacePresentation} {m : ℕ} (N : Fin m → complex_coordinate_condition D.n ℤ)

theorem matrix_transform_complexity (z : Fin m → ℂ) : (∑ j, z j • fun i => (N j i : ℂ)) =
    block_mem_lie_algebra_iff (∑ j, (z j).re • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j))) + I • block_mem_lie_algebra_iff (∑ j, (z j).im • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j))) :=
  funext fun i => Complex.ext (by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]) (by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero])
theorem sum_imaginary_smul_eq (t : Fin m → ℝ) : (∑ j, (I * t j) • fun i => (N j i : ℂ)) = I • block_mem_lie_algebra_iff (∑ j, t j • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j))) :=
  funext fun i => Complex.ext (by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]) (by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero])
theorem ad_int_cast_real (x : complex_coordinate_condition D.n ℤ) : ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x)) = (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ x) :=
  Matrix.ext fun p q => by
    simp only [ad, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id, Rat.cast_intCast]

variable {N} {x₀ E w : complex_coordinate_condition D.n ℝ} (M : matrix_family_regular_at D) (m0 : x₀ ∈ D.X) (T : A.IndicatorDecomposition (coordinate_field_condition_matrix D x₀) x₀ E w)
include M m0 T
theorem matrix_submodule_bound_combined {a b c : complex_coordinate_condition D.n ℝ} (ha : a ∈ A.ev w 2) (hb : b ∈ A.ev w 2) (hc : c ∈ A.ev w 2) :
    ad D.L ℝ a * ad D.L ℝ b * ad D.L ℝ c = 0 ∧ ad D.L ℂ (block_mem_lie_algebra_iff a) * ad D.L ℂ (block_mem_lie_algebra_iff b) * ad D.L ℂ (block_mem_lie_algebra_iff c) = 0 := by
  have : ad D.L ℝ a * ad D.L ℝ b * ad D.L ℝ c = 0 := mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact T.mem_of_coordinate_extension (M.minimal_prime_eq_ker_aeval x₀ m0) ha hb hc v)
  have k := congrArg ofRealHom.mapMatrix this
  rw [map_mul, map_mul, map_zero] at k
  rw [ad_complexification, ad_complexification, ad_complexification]
  exact ⟨this, k⟩

variable (hN : ∀ j, cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) ∈ A.uniformized_torsion_subgroup (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D x₀) x₀ w 0)
include hN
theorem adjoint_commutator_estimate (i j k : Fin m) : ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0 := by
  have a : ad D.L ℝ _ *ᵥ _ = 0 := T.norm_bound_operator_action (hN i).1 (hN j).1
  have b := (matrix_submodule_bound_combined M m0 T (hN i).1 (hN j).1 (hN k).1).1
  rw [ad_int_cast_real, ad_int_cast_real, ad_int_cast_real, ← map_mul, ← map_mul] at b
  rw [ad_int_cast_real, show cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) = Int.castRingHom ℝ ∘ N j from funext fun _ => Rat.cast_intCast _] at a
  exact ⟨funext fun p => Int.cast_eq_zero.1 (((Int.castRingHom ℝ).map_mulVec _ _ p).trans (congrFun a p)),
    Matrix.ext fun p q => (Int.cast_eq_zero (α := ℝ)).1 (congrFun (congrFun b p) q)⟩

variable {B : ℝ} (g_of_lefschetz_and_symmetric_operators : ∀ x ∈ D.X, ∀ Y ∈ A.uniformized_torsion_subgroup (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D x₀) x₀ w 0, ∃ y, D.PeriodUniformization (I • block_mem_lie_algebra_iff Y) x y ∧
  A.ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D x) (y + (2 : ℝ)⁻¹ • Y) (y + (2 : ℝ)⁻¹ • Y) ≤ B)
include g_of_lefschetz_and_symmetric_operators
theorem localized_indicator_weight_sub_eq (ev : continuous_independence_condition_1) (z : Fin m → ℂ) (h : ∀ j, 0 ≤ (z j).im) : ∀ x ∈ D.X, ∃ y, D.PeriodUniformization (∑ j, z j • fun i => (N j i : ℂ)) x y := by
  intro x hx
  have a : ∑ j, (z j).re • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) ∈ A.ev w 2 := sum_mem fun j _ => Submodule.smul_mem _ _ (hN j).1
  have b := A.nonneg_sum_mem_torsion_subgroup hN h
  rw [matrix_transform_complexity]
  generalize ∑ j, (z j).re • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) = S at a
  generalize ∑ j, (z j).im • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) = Y at b
  obtain ⟨y, k, -⟩ := g_of_lefschetz_and_symmetric_operators x hx Y b
  have c : ad D.L ℂ (block_mem_lie_algebra_iff S) *ᵥ block_mem_lie_algebra_iff Y = 0 := (complex_structure_intertwines_adjoint S Y).trans ((congrArg block_mem_lie_algebra_iff (T.norm_bound_operator_action a b.1)).trans (map_zero (complexify_coordinates _)))
  have e : D.e2 (block_mem_lie_algebra_iff S + I • block_mem_lie_algebra_iff Y) = D.e2 (block_mem_lie_algebra_iff S) * D.e2 (I • block_mem_lie_algebra_iff Y) := (congrArg scaled_matrix_intertwining (ad_add_3 _ _)).trans (scaled_intertwining_add
    (sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, mulVec_smul, c, smul_zero, ad_zero_2]))
    (by simp only [ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul, (matrix_submodule_bound_combined M m0 T a b.1 b.1).2, smul_zero])
    (by simp only [ad_smul_of_comm_ring, Matrix.mul_smul, (matrix_submodule_bound_combined M m0 T a a b.1).2, smul_zero]))
  have := real_pair_transform_of_vanishing (g := D.e2 (I • block_mem_lie_algebra_iff Y)) k S
  rw [(ev.2 D).2 S ((pow_three' _).trans (matrix_submodule_bound_combined M m0 T a a a).1), ← e] at this
  exact ⟨_, this⟩

theorem norm_sq_mul_pow_le_sum_of_squares (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (exists_uniform_theta_exponent : valuation_tuple_number_field_condition) {K : Set (complex_coordinate_condition D.n ℝ)} (cp : IsCompact K ∧ K ⊆ D.X) : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
    ∀ x ∈ K, ∀ y, D.PeriodUniformization (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B := by
  obtain ⟨c, c0, hc⟩ := exists_uniform_theta_exponent D K cp.2 cp.1
  refine ⟨√(B / c), fun t h x hx y k => (le_abs_self _).trans (Real.abs_le_sqrt ((le_div_iff₀' c0).2 ((hc x hx _).trans ?_)))⟩
  have b := A.nonneg_sum_mem_torsion_subgroup hN h
  obtain ⟨y', k', q⟩ := g_of_lefschetz_and_symmetric_operators x (cp.2 hx) _ b
  rw [sum_imaginary_smul_eq] at k
  obtain rfl := (((weighted_projectors_mul_inverse D).2.2 x (cp.2 hx)).2.2.2 _ y ((weighted_projectors_mul_inverse D).1 _ (by
    rw [ad_smul_of_comm_ring, smul_pow, pow_three' (ad D.L ℂ _), (matrix_submodule_bound_combined M m0 T b.1 b.1 b.1).2, smul_zero])) k).1 y' k'
  rw [quotient_mk_eq_of_eventually_eq] at q
  rwa [show (∑ j, (t j / 2) • fun i => (N j i : ℝ)) = (2 : ℝ)⁻¹ • ∑ j, t j • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) from
    funext fun i => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Finset.mul_sum, div_eq_inv_mul, mul_assoc]]

omit M m0 T hN g_of_lefschetz_and_symmetric_operators
theorem exists_polynomial_testing_sequence (s2 : SiegelGeometry.paired_coordinate_locus_1) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (sp : special_locus_height_condition) (sl : joint_eigenvalue_integrality_and_bound) (tr : complexity_derivative_condition) (ev : continuous_independence_condition_1) (lt : LT) (exists_uniform_theta_exponent : valuation_tuple_number_field_condition) (cn : smooth_continuity_condition_2) :
    analytic_on_complex_ball.period_uniformization_near_ultrafilter_limit := fun D P c U y₁ 𝒰 c0 galois_valuation_estimate h => by
  have M : matrix_family_regular_at D := mollify_support_and_fderiv sp sl tr ev lt
  obtain ⟨φ, R⟩ := definable_coordinate_bounds (D := D)
  obtain ⟨bs, χ, C, mul_pow_add_sq_le, h0, pow_100⟩ := dist_le_of_rare_residue_error s2 P c0
  obtain ⟨x₀, E, w, r, V, s, O, B, m0, z0, T, bracket_eq_zero_of_fixed, local_congruence_of_intertwining, v0, vr, weighted_product_pos_and_bound, hs, g_of_lefschetz_and_symmetric_operators, fin⟩ := M.prime_specialization_of_uniformizer bs 𝒰 c0 h0 (S := derivation_residue_set U) (lie_sub_of_sub galois_valuation_estimate.2.1)
    (ad_mem_of_mem_derivation_residue galois_valuation_estimate.2.2) (h.mono fun y k => ⟨k.1.1, k.1.2, pow_100 y k.2⟩) R mul_pow_add_sq_le
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := T.exists_bounded_integral_realization (M.minimal_prime_eq_ker_aeval x₀ m0) rfl bracket_eq_zero_of_fixed
  have cp : IsCompact (D.analytic_sequence_of_auxiliary_hypotheses U y₁ ∩ Metric.closedBall x₀ 1) ∧ D.analytic_sequence_of_auxiliary_hypotheses U y₁ ∩ Metric.closedBall x₀ 1 ⊆ D.X :=
    ⟨(isCompact_closedBall x₀ 1).inter_left (M.cl.inter ((derivation_residue_set U).closed_of_finiteDimensional.preimage
      (continuous_sub_right y₁))), fun _ k => k.1.1⟩
  have k : ∀ U', U ≤ U' → ∃ a : D.CompactDomainData, a.K = D.analytic_sequence_of_auxiliary_hypotheses U y₁ ∩ Metric.closedBall x₀ 1 ∧ ∃ (k : Fin a.m → ℕ)
      (c : Fin a.m → complex_coordinate_condition D.n ℝ →ₗ[ℝ] ℝ), (∀ j, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j) ∈ U' ∧ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j)) ∈ A.ev w 2) ∧
      (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ V (k j) ⊓ derivation_residue_set U', c j v = 0) ∧
      ∀ v ∈ V r ⊓ derivation_residue_set U', v = ∑ j, c j v • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j)) := fun U' le => by
    have e : ∀ k, derivation_residue_set (exists_subst_hom_preserving_constant (V k) ⊓ U') = V k ⊓ derivation_residue_set U' := fun k => by rw [derivation_residue_inf, residue_set_subst_hom (weighted_product_pos_and_bound k)]
    obtain ⟨m, N, k, c, a1, a2, a3⟩ := cn _ r (fun k => exists_subst_hom_preserving_constant (V k) ⊓ U') s O (fun _ _ u _ v => ⟨local_congruence_of_intertwining u v.1, v.2⟩)
      (le_bot_iff.1 (derivation_residue_set_le_iff.1 ((e 0).le.trans (inf_le_left.trans (v0.le.trans bot_le))))) fun i u =>
        ⟨(e _).ge ⟨(hs i u).1.1, derivation_residue_set_le_iff.2 le (hs i u).1.2⟩, fun n => (hs i u).2.1 ((e _).le n).1, (hs i u).2.2.1⟩
    have hN : ∀ j, cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N j)) ∈ A.uniformized_torsion_subgroup (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D x₀) x₀ w 0 := fun j =>
      let ⟨t, t0, u⟩ := (a2 j).2.2.1
      (hs _ (a2 j).1).2.2.2 _ (a2 j).2.1.1 t t0 u
    exact ⟨⟨m, N, _, cp, a1, adjoint_commutator_estimate M m0 T hN, localized_indicator_weight_sub_eq M m0 T hN g_of_lefschetz_and_symmetric_operators ev, norm_sq_mul_pow_le_sum_of_squares M m0 T hN g_of_lefschetz_and_symmetric_operators weighted_projectors_mul_inverse exists_uniform_theta_exponent cp⟩, rfl, k, c,
      fun j => ⟨(a2 j).2.1.2, (hN j).1⟩, fun j => ⟨(a2 j).1, (a2 j).2.2.2.1, fun v u => (a2 j).2.2.2.2 v ((e _).ge u)⟩,
      fun v u => a3 v ((e _).ge u)⟩
  obtain ⟨a, h_loc_19056, mem_level_three_of_related, coeff_add_2, a1, a2, a3⟩ := k U le_rfl
  obtain ⟨b, -, -, valuation_det_le_of_span, evr_100, -, def_100⟩ := k ⊤ le_top
  have nb := Metric.closedBall_mem_nhds x₀ one_pos
  refine ⟨a, b, x₀, (2 : ℝ)⁻¹ • w, ⟨⟨m0, (mem_fiber_iff (mem_homogeneous_system_1 m0)).2 p1⟩, ?_, mulVec_injective (funext fun v => ?_), fun v =>
    (projection_eq_of_bracket_eq_zero v).trans ⟨fun u => ?_, fun u => Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (evr_100 j).2) u⟩⟩,
    fun j => (a1 j).imp_right (projection_eq_of_bracket_eq_zero _).2, h_loc_19056.le.trans Set.inter_subset_left, h_loc_19056.ge ⟨⟨m0, z0⟩, mem_of_mem_nhds nb⟩,
    h_loc_19056 ▸ inter_mem_nhdsWithin _ nb, fun R O' o => (fin _ mem_level_three_of_related coeff_add_2 a2 R _ (inter_mem o nb)).mono
      fun y ⟨x, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, Y, u4, h_loc_20248, h_loc_7277⟩ => ⟨x, ⟨u1.1, h_loc_19056.ge ⟨⟨mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩, u1.2⟩⟩, _, h_loc_20248, ?_⟩⟩
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    exact p2
  · simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, pow_two, one_mulVec, zero_mulVec]
    exact transpose_mul_form_eq_form_mul v
  · rw [def_100 v ⟨vr.ge u, mem_derivation_residue_set_top⟩]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, sum_imaginary_smul_eq, ← a3 Y u4]
    exact h_loc_7277

end finite_scale_index.N.monodromy_comparison_condition
