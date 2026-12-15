import P.CommutingSpanInvolutionBound_M69043
import P.PowerSeriesMapOfDerivations_M77652
import P.ExistsFractionOfAdjoinEq_M67010
import P.PairingRadicalEqZero_M95035

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix Complex Metric finite_scale_index.L finite_scale_index.Z.PolynomialDifferentials_2
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.polynomial_differentiation_condition_1 (com_124)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
variable {D : IsHypersurfacePresentation}

def GeometricallyPrimeLinearPresentation {κ : Type} (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (V : RootCorootAxioms D.n) (y : complex_coordinate_condition D.n ℝ) (e : ℕ) (W : ℝ) (Y : ℕ) : Prop :=
  ∃ (m : ℕ) (I : Fin (e + 1) → κ) (Ψ : (Fin m → ℂ) → Fin e → ℂ), m ≤ D.n ∧ DifferentiableOn ℂ Ψ (ball 0 W⁻¹) ∧
    (∀ z ∈ ball (0 : Fin m → ℂ) W⁻¹, ‖Ψ z‖ ≤ 3) ∧ (∀ τ, ∃ c, fderiv ℂ Ψ 0 c = τ ∧ ‖c‖ ≤ W * ‖τ‖) ∧
    ∀ (ν : Fin m → ℕ) (Q : ℕ), 0 < Q → (fun l => (ν l : ℂ) / Q) ∈ ball (0 : Fin m → ℂ) W⁻¹ → ∃ (α : transform_compatible D.n ℚ) (N : ℕ),
      (N : ℝ) ≤ ((Q ^ Y * W) ^ 2) ^ D.n ∧ RationalAutomorphismLevel D N α ∧ exists_positive_trace_ratio α *ᵥ y - y ∈ derivation_residue_set V ∧
        SiegelGeometry.HomogeneousEliminationData (θ (exists_positive_trace_ratio α *ᵥ y) ∘ I) (Fin.cons 1 (Ψ fun l => (ν l : ℂ) / Q))

theorem RationalAutomorphismLevel.bounded_relation_complexity_of_section_coordinate {N : ℕ} {α : transform_compatible D.n ℚ} (h : RationalAutomorphismLevel D N α) : differential_height_family_condition D (exists_positive_trace_ratio α) := by
  have := h.det.isUnit.map (Rat.castHom ℝ)
  rw [RingHom.map_det] at this
  exact ⟨⟨this, hom_intertwines_ad h.hom⟩, h.hom.2⟩
theorem exists_embedding_tensor_retraction {n m : ℕ} {V : RootCorootAxioms n} {a : Fin m → complex_coordinate_condition n ℤ} {E : ℝ} (decode_assignment : 1 ≤ E) (exi_136 : m ≤ n) (b : ∀ l i, |(a l i : ℝ)| ≤ E)
    (li : LinearIndependent ℚ fun l => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a l)) (sp : V ≤ Submodule.span ℚ (Set.range fun l => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a l))) {μ : Fin m → ℕ}
    (mu_ne_zero : ∀ l, 0 < μ l) {ξ : complex_coordinate_condition n ℂ} (h : ξ ∈ exists_uniform_bound_of_small_sq_integral V) : ∃ w : Fin m → ℂ, (∑ l, (w l * μ l) • fun i => (a l i : ℂ)) = ξ ∧
      ‖w‖ ≤ n * (n.factorial * E ^ n) * ‖ξ‖ := by
  have le : exists_uniform_bound_of_small_sq_integral V ≤ Submodule.span ℂ (Set.range fun l i => (a l i : ℂ)) := Submodule.span_le.2 (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp hx)
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => r l, funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Finset.sum_apply]⟩)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (le h)
  refine ⟨fun l => c l / μ l, Finset.sum_congr rfl fun l _ => by rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (mu_ne_zero l).ne')],
    le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun l => ?_) ((coefficient_norm_le_combination_norm a decode_assignment b li c).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.2 exi_136) (mul_le_mul (Nat.cast_le.2 (Nat.factorial_le exi_136)) (pow_le_pow_right₀ decode_assignment exi_136) (by positivity)
        (by positivity)) (by positivity) (by positivity)) (norm_nonneg _)))⟩
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (Nat.one_le_cast.2 (mu_ne_zero l))).trans (norm_le_pi_norm c l)

open Polynomial in
theorem exists_uniform_cone_exponent (c : HomogeneousConePresentation D) : ∃ k : ℕ, ∀ (κ : Type) [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) V y (E : ℝ) (Y m : ℕ) (a : Fin m → complex_coordinate_condition D.n ℤ),
    2 ≤ E → D.lie_subspace_compatible V y → 1 + ‖y‖ ≤ E → Y + 1 ≤ E → m ≤ D.n →
    (∀ l, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a l) ∈ V ∧ (∀ i, |(a l i : ℝ)| ≤ E) ∧ ∃ G q μ, BoundedPolynomialMatrixData D (a l) Y G q μ) → LinearIndependent ℚ (fun l => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a l)) →
    V ≤ Submodule.span ℚ (Set.range fun l => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a l)) → (∀ t, differential_height_family_condition D t → t *ᵥ D.y₀ = y → ∃ (i₀ : κ) (I : Fin c.N → κ),
      AnalyticOnNhd ℂ (fun v => exists_intermediate_field_with_indep_generators θ i₀ (t *ᵥ c.pt v) ∘ I) (ball (c.cd D.y₀) E⁻¹) ∧
      (∀ v ∈ ball (c.cd D.y₀) E⁻¹, θ (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖exists_intermediate_field_with_indep_generators θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      E⁻¹ ≤ ‖(fderiv ℂ (fun v => exists_intermediate_field_with_indep_generators θ i₀ (t *ᵥ c.pt v) ∘ I) (c.cd D.y₀)).det‖) → GeometricallyPrimeLinearPresentation θ V y (D.dyadic_quadratic_valuation_bound V y) (E ^ k) Y := by
  obtain ⟨Φ, T, ε, K, ε0, K0, fderiv_coordinate_map, h_arg_737, h_loc_15118, h_arg_10000⟩ := translated_threshold_lie_estimate c
  obtain ⟨S, hS⟩ := analytic_on_complex_ball.P.large_degree_power_bounds (D := D)
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin D.n × Fin c.N => ‖c.B p.1 p.2‖
  obtain ⟨k, hk⟩ := exists_pow_ge_polynomial (4 * X ^ 2 + 2 * (C (D.n : ℝ) * (C |S| * X) * (C (D.n : ℝ) * (C (D.n : ℝ) * (2 * X ^ 2) + 1) ^ D.n * (C |S| * X))) *
    (4 * X ^ 2) * (C ε⁻¹ + C K * X) + C (D.n : ℝ) * (C (D.n.factorial : ℝ) * X ^ D.n) * (C (D.n : ℝ) * (C |S| * X) * (C (c.N : ℝ) * C |B| *
      (X * (C (c.N : ℝ) * (C (c.N.factorial : ℝ) * (6 * X) ^ c.N) * C (D.n : ℝ))))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun κ _ θ V y E Y m a E2 h mixed_anticommutator_eq_scaled_delta AnalyticPolynomials_1 exi_136 ha li sp hu => ?_⟩
  replace hk := hk E E2
  have decode_assignment : 1 ≤ E := one_le_two.trans E2
  have inverse_matrix_relations : 0 < E := one_pos.trans_le decode_assignment
  have eventually_zero_of_wronskian_eq_zero : 0 < E ^ k := pow_pos inverse_matrix_relations k
  generalize E ^ k = W at hk eventually_zero_of_wronskian_eq_zero ⊢
  obtain ⟨g, g', bounded_relation_complexity_of_section_coordinate, ra', e, hg⟩ := exists_matrix_transport h.1
  have e' := mul_eq_one_comm.1 e
  have gb : ∀ i j, ‖g.map ofReal i j‖ ≤ |S| * E ∧ ‖g'.map ofReal i j‖ ≤ |S| * E := fun i j => by
    have s := hS g bounded_relation_complexity_of_section_coordinate.1 i j
    have t := mul_le_mul (le_abs_self S) mixed_anticommutator_eq_scaled_delta (by positivity) (abs_nonneg S)
    rw [hg, inv_eq_right_inv e] at s
    exact ⟨(norm_real _).trans_le (s.1.trans t), (norm_real _).trans_le (s.2.trans t)⟩
  choose G q μ hc using fun l => (ha l).2.2
  have hT : ((Y : ℝ) + 1) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) AnalyticPolynomials_1 2
  obtain ⟨P, semiring_polynomial, h_loc_4849⟩ := exists_invariant_siegel_sum (V := V) (y := y) (fun l => exists_paired_siegel_actions_and_conjugation_sum (hc l) hT l) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at semiring_polynomial h_loc_4849
  have bounded_degree_functions := (Inv_100.const (by positivity) fun i j => (gb i j).2).mul ((semiring_polynomial.mono (K' := (D.n * (2 * E ^ 2) + 1) ^ D.n)
    ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) m).trans (pow_le_pow_right₀
      (le_add_of_nonneg_left (by positivity)) exi_136))).mul (Inv_100.const (by positivity) fun i j => (gb i j).1))
  have eA : ∀ w : Fin m → ℂ, g'.map ofReal * ((∑ l, (w l * μ l) • ad D.L ℂ fun i => (a l i : ℂ)) * g.map ofReal) =
      ad D.L ℂ (g'.map ofReal *ᵥ ∑ l, (w l * μ l) • fun i => (a l i : ℂ)) := fun w => by
    rw [SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq (product_automorphism_of_real_1 ra'.1).2 (map_of_real_mul_eq_one e'), ad_sum_1, mul_assoc]
    simp only [ad_smul_of_comm_ring]
  simp only [one_mul, zero_mul, mul_zero, zero_add, add_zero, map_of_real_mul_eq_one e', eA] at bounded_degree_functions
  have local_pair_relation := bounded_degree_functions.norm_sq_mul_pow_le_sum_of_squares.1
  generalize D.n * (|S| * E) * (D.n * (D.n * (2 * E ^ 2) + 1) ^ D.n * (|S| * E)) = R at bounded_degree_functions hk local_pair_relation
  obtain ⟨i₀, I₀, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := hu g bounded_relation_complexity_of_section_coordinate hg
  obtain ⟨U, hU⟩ : ∃ U, U = fun v => exists_intermediate_field_with_indep_generators θ i₀ (g *ᵥ c.pt v) ∘ I₀ := ⟨_, rfl⟩
  rw [← hU] at u1 triple_sub_one_mul_eq_zero
  have ub : ∀ v ∈ ball (c.cd D.y₀) E⁻¹, ‖U v‖ ≤ 3 := fun v wed_100 => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i => by
    rw [hU]; exact (norm_le_pi_norm (exists_intermediate_field_with_indep_generators θ i₀ (g *ᵥ c.pt v)) (I₀ i)).trans (mem_subfield_of_algebraic_sequence v wed_100).2
  have t1 : 0 ≤ E ^ 2 := by positivity
  have t2 : 0 ≤ 2 * R * (4 * E ^ 2) * ε⁻¹ := by positivity
  have matrix_submodule_bound_combined : 0 ≤ K * (2 * R * (4 * E ^ 2)) * E := by positivity
  obtain ⟨J, blo_104⟩ : ∃ J : ℝ, J = D.n * (|S| * E) * (c.N * |B| * (E * (c.N * (c.N.factorial * (6 * E) ^ c.N)))) := ⟨_, rfl⟩
  have complex_block_matrix : 0 ≤ J := by rw [blo_104]; positivity
  have integral_base_of_positive_level : 0 ≤ D.n * (D.n.factorial * E ^ D.n) * (J * D.n) := by positivity
  replace hk : 4 * E ^ 2 + 2 * R * (4 * E ^ 2) * ε⁻¹ + K * (2 * R * (4 * E ^ 2)) * E + D.n * (D.n.factorial * E ^ D.n) * (J * D.n) ≤ W :=
    le_of_eq_of_le (by rw [blo_104]; ring) hk
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := power_series_map_of_derivations bounded_degree_functions (by positivity) ε0 K0 fderiv_coordinate_map h_arg_737 (inv_pos.2 inverse_matrix_relations) u1.differentiableOn eventually_zero_of_wronskian_eq_zero (by rw [inv_inv]; linarith only [hk, t2, matrix_submodule_bound_combined, integral_base_of_positive_level])
    (by rw [div_inv_eq_mul]; linarith only [hk, t1, matrix_submodule_bound_combined, integral_base_of_positive_level]) (by rw [div_inv_eq_mul, inv_inv]; linarith only [hk, t1, t2, integral_base_of_positive_level])
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, ∀ ξ, fderiv ℂ U (c.cd D.y₀) (T (g'.map ofReal *ᵥ ξ)) = Λ ξ :=
    ⟨(fderiv ℂ U (c.cd D.y₀)).toLinearMap ∘ₗ T ∘ₗ (g'.map ofReal).mulVecLin, fun _ => rfl⟩
  simp only [(h_loc_15118 _).1, hΛ] at curve_point_vanishing_of_fiber_hypotheses
  have lb : ∀ ξ ∈ D.slice V y, ‖ξ‖ ≤ J * ‖Λ ξ‖ := fun ξ ⟨_, x, hx⟩ => by
    have p1 : D.pm y *ᵥ ξ = ξ := by rw [← hx]; exact fib_100.Ab.projection_mul_vec_idempotent h.1 x
    have p2 := fib_100.Ab.automorphism_intertwines_projection ra'.1 y
    rw [← hg, mulVec_mulVec, e', one_mulVec, hg] at p2
    have projection_eq_of_bracket_eq_zero : g.map ofReal *ᵥ c.B *ᵥ T (g'.map ofReal *ᵥ ξ) = ξ := by
      rw [(h_loc_15118 _).2, mulVec_mulVec ξ, ← p2, ← mulVec_mulVec, p1, mulVec_mulVec, map_of_real_mul_eq_one e, one_mulVec]
    have evr_100 := norm_mul_vec_le_card_mul (by positivity) (fun i j => (gb i j).1) (c.B *ᵥ T (g'.map ofReal *ᵥ ξ))
    have blm_100 := norm_mul_vec_le_card_mul (abs_nonneg B) (fun i j => (hB (i, j)).trans (le_abs_self B)) (T (g'.map ofReal *ᵥ ξ))
    have def_100 := norm_le_of_derivative_det_lower_bound decode_assignment u1.differentiableOn ub triple_sub_one_mul_eq_zero (T (g'.map ofReal *ᵥ ξ))
    rw [projection_eq_of_bracket_eq_zero, Fintype.card_fin] at evr_100
    rw [Fintype.card_fin] at blm_100
    rw [hΛ] at def_100
    exact (evr_100.trans (mul_le_mul_of_nonneg_left (blm_100.trans (mul_le_mul_of_nonneg_left def_100 (by positivity))) (by positivity))).trans_eq
      (by rw [blo_104]; ring)
  obtain ⟨I', hI⟩ := exists_interpolating_coordinates _ (slice_finrank_eq h) Λ fun ξ m z => norm_le_zero_iff.1 ((lb ξ m).trans_eq (by rw [z, norm_zero, mul_zero]))
  have en : (D.dyadic_quadratic_valuation_bound V y : ℝ) ≤ D.n := Nat.cast_le.2 ((slice_finrank_eq h).symm.trans_le ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)))
  refine ⟨m, Fin.cons i₀ (I₀ ∘ I'), fun z => U (Φ (fif_100 (g'.map ofReal * (P z * g.map ofReal)))) ∘ I', exi_136,
    differentiableOn_pi.2 fun i => differentiableOn_pi.1 c2 (I' i), fun z hz => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i =>
      (norm_le_pi_norm _ (I' i)).trans (ub _ (c1 z hz).2.2), fun τ => ?_, fun ν Q entry_condition hz => ?_⟩
  · obtain ⟨ξ, x1, deformed_anticommutator, cubic_parameter_bound⟩ := hI τ
    obtain ⟨w, tez_100, twm_100⟩ := exists_embedding_tensor_retraction decode_assignment exi_136 (fun l => (ha l).2.1) li sp (fun l => (hc l).sz.1) x1.1
    have d := ((ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (I' i) : (Fin c.N → ℂ) →L[ℂ] ℂ)).hasFDerivAt.comp 0
      (c2.differentiableAt (ball_mem_nhds _ (inv_pos.2 eventually_zero_of_wronskian_eq_zero))).hasFDerivAt).fderiv
    refine ⟨w, (congrArg (· w) d).trans ((congrArg (· ∘ I') ((curve_point_vanishing_of_fiber_hypotheses w).trans (congrArg Λ tez_100))).trans deformed_anticommutator), twm_100.trans
      ((mul_le_mul_of_nonneg_left ((lb ξ x1).trans (mul_le_mul_of_nonneg_left (cubic_parameter_bound.trans (mul_le_mul_of_nonneg_right en
        (norm_nonneg τ))) complex_block_matrix)) (by positivity)).trans ?_)⟩
    rw [← mul_assoc J, ← mul_assoc _ (J * _)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk, t1, t2, matrix_submodule_bound_combined]) (norm_nonneg τ)
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := c1 _ hz
  obtain ⟨α, N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := h_loc_4849 _ _ fun l => addition_law_at_rescaled_level (hc l) hT h (ha l).1 (ν l) entry_condition
    ((norm_le_pi_norm (fun l => (ν l : ℂ) / Q) l).trans_lt map_zeta_ratio_inv_action)
  have common_divisor_coordinates : (g' * (exists_positive_trace_ratio α * g)).map ofReal = g'.map ofReal * (P (fun l => (ν l : ℂ) / Q) * g.map ofReal) := by
    rw [real_matrix_cast_mul, real_matrix_cast_mul, ← polynomial_bound_by_sixth_power, show (exists_positive_trace_ratio α).map ofReal = com_124 α from Matrix.ext fun i j => ofReal_ratCast _]
  have p := congrArg (g *ᵥ ·) (h_arg_10000 _ (finite_family_condition_mul ra' (finite_family_condition_mul power_growth_estimate_of_le_pow.bounded_relation_complexity_of_section_coordinate bounded_relation_complexity_of_section_coordinate)) (by rwa [common_divisor_coordinates]))
  beta_reduce at p
  rw [common_divisor_coordinates, mulVec_mulVec, ← mul_assoc g, e, one_mul, ← mulVec_mulVec D.y₀, hg] at p
  have nz := (mem_subfield_of_algebraic_sequence _ unit_equation_ratio_height_le).1
  have has_maximal_galois_displacement : (1 : ℝ) ≤ Q ^ Y := one_le_pow₀ (Nat.one_le_cast.2 entry_condition)
  refine ⟨α, N, n1.trans ((pow_le_pow_right₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le has_maximal_galois_displacement (one_le_pow₀ decode_assignment))) exi_136).trans
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (by linarith only [hk, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level]) (by positivity)) 2) _)), power_growth_estimate_of_le_pow, eight_mul_sq_le_add_three_cube y (by rw [sub_self]; exact zero_mem _), ?_⟩
  rw [hU, ← p]
  exact ⟨_, inv_ne_zero nz, funext (Fin.cases (inv_mul_cancel₀ nz).symm fun i => div_eq_inv_mul _ _)⟩

end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
