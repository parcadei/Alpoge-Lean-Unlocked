import P.ExistsPartialSpecializationLift_M70831
import P.MatrixMeasureMulLe_M94434
import P.ContDiffAtSmulFderivApply_M33808

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PolynomialMethods.AnalyticCoordinates.AnalyticCoordinates_2
open Matrix finite_scale_index finite_scale_index.IsHypersurfacePresentation MvPolynomial PolynomialMethods.K
variable {D : IsHypersurfacePresentation} {R a b k r r' M M' : ℕ} {F : ℕ → ℕ}

theorem bounded_analytic_chart_mono {c : analytic_matrix_data.ScaledLaurentMonomialData D} (h : adjoint_mem_and_neg_eigenvalue.BoundedAnalyticChart D c a) (l : a ≤ b) : adjoint_mem_and_neg_eigenvalue.BoundedAnalyticChart D c b :=
  have l' : (a : ℝ) ≤ b := Nat.cast_le.2 l
  ⟨⟨h.sz.1.trans l', fun i p => (h.sz.2 i p).imp (·.trans l') (·.trans l')⟩, fun y u => ⟨(h.block_diagonal_adjoint y u).1.trans l', fun v w => (h.block_diagonal_adjoint y u).2 v
    (Metric.closedBall_subset_closedBall (inv_anti₀ (multivariate_polynomial_condition_29.annihilator_bound_pos (b := a) (y := y)) (multivariate_polynomial_condition_29.annihilator_bound_mono l)) w)⟩,
    let ⟨e, Ψ, p, q, s, t, u⟩ := h.mid; ⟨e, Ψ, p, q, s, t, fun i j => (u i j).imp (·.trans l') (·.trans l')⟩⟩
theorem wt {η : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (h : analytic_matrix_data.AnalyticParametrization M k η) : RationalBoxApproximation.DifferentialHeightData D M η k := ⟨h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨_, p, q⟩ =>
  polynomial_differential_condition_15.K.tripotent_decomposition_congr (polynomial_differential_condition_15.K.homogeneous_eval_tripotent_decomposition (wt := 1) (fun o => (mul_one k).symm ▸ h.2.2.1 o) p) q⟩⟩
theorem map_one_automorphism (D : IsHypersurfacePresentation) : ThetaOrbitSeparation D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.subobject_of_weighted_submodule 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [exists_positive_trace_ratio, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
theorem joint_value_automorphy {S : DerivationEmbeddingInvariance} (nm : ExplicitInequalities_1 F S) (h : HeightGrowthBounds D R) (l : Ari_100 M R) (l' : Ari_100 M' R) : bounded_automorphy_condition (F R) (joint_value_condition D.X ((S.C D).θ M) ((S.C D).θ M')) := by
  have maximal_valuation_difference : 1 ≤ R := l.1.trans_le l.2.2
  have d := nm.transfer_invariant_valuation_predicate D D 1 0 M M' R h h l l' (fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [by simpa using AckermannBounds_1.exists_int_eq_coordinate (K := ℚ) (c := 1) (by simpa using maximal_valuation_difference) maximal_valuation_difference, AckermannBounds_1.zero_is_dependent maximal_valuation_difference]) (fun _ => AckermannBounds_1.zero_is_dependent maximal_valuation_difference) (map_one_automorphism D)
  simpa only [exists_positive_trace_ratio, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero] using d
theorem append_coordinate_locus (B : ContainsSpecialLinear_1 R) {T : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (h : bounded_automorphy_condition a T) (l : a ≤ R) (u : r ≤ R) (u' : r' ≤ R) :
    bounded_automorphy_condition (A 9 R) (· ∈ {p : Fin (r + r') → ℂ | ∃ x x', T (x, x') ∧ p = Fin.append x x'}) := by
  have : ScaleDominates (coordinate_row_pairing B) a 0 := ⟨l⟩
  have : ScaleDominates (coordinate_row_pairing B) r 0 := ⟨u⟩
  have : ScaleDominates (coordinate_row_pairing B) r' 0 := ⟨u'⟩
  have d := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing B) h).comp (Fin (r + r') → ℂ) (fun p => (p ∘ Fin.castAdd r', p ∘ Fin.natAdd r)) _
  refine ((d.up (j := 9)).symplectic_similitude_restriction fun _ p => ⟨?_, fun t => ⟨_, _, t, Fin.append_castAdd_natAdd.symm⟩⟩).h
  rintro ⟨x, x', t, rfl⟩
  exact (congrArg T (Prod.ext (_root_.funext (Fin.append_left x x')) (_root_.funext (Fin.append_right x x')))).mpr t

theorem integral_of_theta (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance) : paired_differential_integrality F S := fun zp tendsto_coeff_sum_smul g nm wr ge pow_100 nu scaled_det_eq_of_mem_span eval_complexity_bound lo D M R h exists_uniform_length_of_degree_growth => by
  obtain ⟨-, c, hB, bounded_analytic_chart_of_prime⟩ := ge D R _ h le_rfl
  have exi_119 : ∀ x, ContainsSpecialLinear_1 x → Ari_100 3 x := fun x u => ⟨by decide, dvd_rfl, le_trans (by decide) u⟩
  have polynomial_bound_by_sixth_power := nm.nm D 3 R h (exi_119 R h.1)
  have valuation_prime_pow_mul_le := nm.nm D M R h exists_uniform_length_of_degree_growth
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, bs⟩ := polynomial_bound_by_sixth_power.bs
  have r1 := J.id_le_prime_power_window g R
  have r2 := J.id_le_prime_power_window g (F R)
  have h1 := multivariate_polynomial_condition_29.height_growth_bounds_mono_1 h r1
  have B := (multivariate_polynomial_condition_29.height_growth_bounds_mono_1 h1 r2).1
  obtain ⟨t, Q, -, hQ⟩ := wr D 3 _ h1 (exi_119 _ h1.1) c.toHomogeneousConePresentation k shifted_commutator_sandwich_eq_zero bs
  have zero_free_polydisc_iff_ring_bifiltration : ∀ J, ∀ x, F (F R) ≤ x → ZeroFreePolydisc x (Q J) := fun J x u => ⟨((hQ J).1.totalDegree_le.trans ((NumberFieldPolynomials_5.ad h1.1 (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter h1.1 (NumberFieldPolynomials_5.polynomial_sum_range_bound shifted_commutator_sandwich_eq_zero) (NumberFieldPolynomials_5.ad h1.1
    (NumberFieldPolynomials_5.polynomial_sum_range_bound ((period_index_le_exp c.toHomogeneousConePresentation).trans h1.2.1.1)) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations h1.1 (by decide)))) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations h1.1 (by decide))).trans (g.le _))).trans u,
    fun m => AckermannBounds_1.is_dependent_over_set_mono_1 ((hQ J).2.1 m) u⟩
  have t1 := tendsto_coeff_sum_smul D _ c.toHomogeneousConePresentation _ _ k t Q h1.1 r2 (polynomial_bound_by_sixth_power.r.trans r2) (shifted_commutator_sandwich_eq_zero.trans r2) bounded_analytic_chart_of_prime.sz.1 hB polynomial_bound_by_sixth_power.sc (eval_complexity_bound D _ _ h1 le_rfl) (lo D _ _ h1 le_rfl)
    fun J => ⟨zero_free_polydisc_iff_ring_bifiltration J _ le_rfl, (hQ J).2.2 _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients⟩
  obtain ⟨ζ, N, z, is_compatible_lie_extension, exists_symplectic_action_with_shift, pairing_condition_of_abs_det_le, pt⟩ := zp _ (NumberFieldPolynomials_5.exi_138 (j := 9) B)
  have pa := pt _ _ (append_coordinate_locus B (joint_value_automorphy nm h (exi_119 R h.1) exists_uniform_length_of_degree_growth) r2 (polynomial_bound_by_sixth_power.r.trans r2) (valuation_prime_pow_mul_le.r.trans r2))
  rw [NumberFieldPolynomials_5.iterate_bound_add] at z exists_symplectic_action_with_shift pairing_condition_of_abs_det_le pa
  have L : A 12 (F (F R)) ≤ mem_succ_of_bounded_iteration F R := multivariate_polynomial_condition_29.iterate_mono_3 g R (i := 2) (k := 99)
  have add_le_mul_add_div : F R ≤ A 12 (F (F R)) := NumberFieldPolynomials_5.polynomial_sum_range_bound r2
  have exists_subst_hom_preserving_constant := multivariate_polynomial_condition_29.height_growth_bounds_mono_1 h1 add_le_mul_add_div
  have n0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  refine ⟨c, ζ, AckermannBounds_1.is_dependent_over_set_mono_1 z ((NumberFieldPolynomials_5.level_bound_mono (by decide)).trans L), _, L, ⟨exists_subst_hom_preserving_constant.1, exists_subst_hom_preserving_constant.2.1, ⟨exists_uniform_length_of_degree_growth.1, exists_uniform_length_of_degree_growth.2.1, exists_uniform_length_of_degree_growth.2.2.trans (r1.trans add_le_mul_add_div)⟩, polynomial_bound_by_sixth_power.r.trans add_le_mul_add_div,
    valuation_prime_pow_mul_le.r.trans add_le_mul_add_div, bounded_analytic_chart_mono bounded_analytic_chart_of_prime add_le_mul_add_div⟩, ⟨k, shifted_commutator_sandwich_eq_zero.trans add_le_mul_add_div, wt bs, t / N, fun J => (N : ℂ) • Q J, t1.trans ?_, fun J =>
      ⟨(homogeneousSubmodule _ ℂ _).smul_mem _ (hQ J).1, integral_lattice_functional_subadditive (pairing_condition_of_abs_det_le _ _ (zero_free_polydisc_iff_ring_bifiltration J _ (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl))) (NumberFieldPolynomials_5.level_bound_mono (by decide)), fun y u => ?_⟩⟩,
    ⟨nu D R _ h add_le_mul_add_div, scaled_det_eq_of_mem_span D R _ h add_le_mul_add_div⟩, fun γ u => ?_, pa⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.level_bound_mono (j := 6) (by decide)) exists_symplectic_action_with_shift)) (norm_nonneg _))
    rw [norm_div, Complex.norm_natCast, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne')]
  · rw [(hQ J).2.2 y u, smul_eval, ← mul_assoc, div_mul_cancel₀ _ n0]
  · obtain ⟨x, p, -, q⟩ := ((pow_100 D R h).2.2 M exists_uniform_length_of_degree_growth.1 exists_uniform_length_of_degree_growth.2.2).2 γ ((show D.norm_kronecker_eq_mul 3 ≤ D.norm_kronecker_eq_mul 1 from
      Subgroup.closure_mono fun _ v => And.intro v.1 fun _ _ => one_dvd _) u)
    exact ⟨x, multivariate_polynomial_condition_29.quadratic_form_le_of_wronskian_bound p add_le_mul_add_div, q⟩

end PolynomialMethods.AnalyticCoordinates.AnalyticCoordinates_2
