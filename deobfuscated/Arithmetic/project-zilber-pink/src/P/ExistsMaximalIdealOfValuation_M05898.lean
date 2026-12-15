import P.ExistsBoundedRationalWitness_M81721
import P.ActionMatrixMulVec_M56142

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.MatrixContinuity
open finite_scale_index Matrix Complex Filter Topology Metric finite_scale_index.L finite_scale_index.Z.PolynomialDifferentials_2
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition)
open analytic_on_complex_ball (differential_height_family_condition sum_100)
variable {D : IsHypersurfacePresentation} (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (a : D.CompactDomainData)

theorem exists_maximal_ideal_of_valuation {T : transform_compatible D.n ℝ} {ε : ℝ} (ε0 : 0 ≤ ε) (shifted_commutator_sandwich_eq_zero : ∀ j, T *ᵥ (fun i => (a.N j i : ℝ)) = ε • fun i => (a.N j i : ℝ)) : ∃ B : ℝ,
    ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.PeriodUniformization (a.complex_linear_combination_1 fun j => I * t j) x y → ‖T *ᵥ y‖ ≤ B + ε * ‖y‖ := by
  obtain ⟨B, hB⟩ := a.norm_sq_mul_pow_le_sum_of_squares
  obtain ⟨U, hU⟩ : ∃ U : complex_coordinate_condition D.n ℝ →L[ℝ] complex_coordinate_condition D.n ℝ, ∀ v, U v = T *ᵥ v := ⟨LinearMap.toContinuousLinearMap T.mulVecLin, fun _ => rfl⟩
  refine ⟨‖U‖ * B + ε * B, fun x hx t t0 y ht => ?_⟩
  have b := hB t t0 x hx y ht
  have mul_106 : U (∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = ε • ∑ j, (t j / 2) • fun i => (a.N j i : ℝ) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hU, shifted_commutator_sandwich_eq_zero, smul_comm]
  generalize (∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = S at b mul_106
  have e1 : T *ᵥ y = U (y + S) - ε • S := by rw [map_add, mul_106, add_sub_cancel_right, hU]
  have e2 := norm_sub_le (y + S) y
  rw [add_sub_cancel_left] at e2
  have integral_polynomial_hypothesis_of_aux_conditions := norm_sub_le (U (y + S)) (ε • S)
  rw [norm_smul, Real.norm_of_nonneg ε0] at integral_polynomial_hypothesis_of_aux_conditions
  rw [e1]
  linarith [U.le_opNorm_of_le b, mul_le_mul_of_nonneg_left (e2.trans (add_le_add b le_rfl)) ε0]
theorem top {π : Fin 5 → transform_compatible D.n ℚ} (p1 : ∀ j, π 4 *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j)) (projection_eq_of_bracket_eq_zero : ∀ i j, π i * π j = if i = j then π i else 0) (s : ℚ) (j) :
    exists_positive_trace_ratio (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) *ᵥ (fun i => (a.N j i : ℝ)) = ((s : ℝ) * s)⁻¹ • fun i => (a.N j i : ℝ) := by
  have k : (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) * π 4 = (s * s)⁻¹ • π 4 := by
    rw [Finset.sum_mul, Finset.sum_eq_single 4 (fun b _ hb => by rw [smul_mul_assoc, projection_eq_of_bracket_eq_zero, if_neg hb, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), smul_mul_assoc, projection_eq_of_bracket_eq_zero, if_pos rfl,
      show (2 - ((4 : Fin 5).val : ℤ)) = -2 from rfl, _root_.zpow_neg, _root_.zpow_two]
  rw [show (fun i => (a.N j i : ℝ)) = cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j)) from funext fun i => (Rat.cast_intCast _).symm, lifted_matrix_mul_vec, ← p1 j, mulVec_mulVec, k,
    smul_mulVec]
  exact funext fun i => by simp [cartier_operator_of_perfect_field]

theorem valuation_of_directional_difference (ν : Fin a.m → ℚ) {α : transform_compatible D.n ℚ} (e : α = 1 + ad D.L ℚ (∑ j, ν j • fun i => (a.N j i : ℚ)) +
    (2 : ℚ)⁻¹ • ad D.L ℚ (∑ j, ν j • fun i => (a.N j i : ℚ)) ^ 2) :
    D.OrderedFamilyIso D α ∧ ∀ z x y, D.PeriodUniformization (a.complex_linear_combination_1 z) x y → D.PeriodUniformization (a.complex_linear_combination_1 fun j => z j + ν j) x (exists_positive_trace_ratio α *ᵥ y) := by
  have matrix_relation_of_mem : ∀ x : complex_coordinate_condition D.n ℚ, (Rat.castHom ℂ).mapMatrix (ad D.L ℚ x) = ad D.L ℂ fun i => x i := fun x => by
    ext i j; simp [ad, Matrix.sum_apply]
  have e1 : (Rat.castHom ℂ).mapMatrix α = D.e2 (a.complex_linear_combination_1 fun j => ν j) := by
    rw [e, map_add, map_add, map_one, IsHypersurfacePresentation.e2, show (a.complex_linear_combination_1 fun j => ν j) = fun i => (((∑ j, ν j • fun i => (a.N j i : ℚ)) i : ℚ) : ℂ) from
      funext fun i => by simp [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, Finset.sum_apply], ← matrix_relation_of_mem, ← map_pow]
    congr 1
    ext i j; simp
  have e2 : (exists_positive_trace_ratio α).map ofReal = D.e2 (a.complex_linear_combination_1 fun j => ν j) := .trans (Matrix.ext fun i j => ofReal_ratCast _) e1
  have weighted_projectors_mul_inverse := analytic_on_complex_ball.Y.product_automorphism_of_coordinates zilber_pink_height_bound_holds_2 a fun j => ν j
  have mem_span_variables_of_constant_coeff_zero : ∀ y ∈ D.X, exists_positive_trace_ratio α *ᵥ y ∈ D.X := fun y hy => by
    obtain ⟨y', h⟩ := a.pos (fun j => ν j) (fun j => by simp) y hy
    exact analytic_on_complex_ball.Y.eq_mul_vec_of_real_pair (g := exists_positive_trace_ratio α) (by rw [e2]; exact h) ▸ h.1
  refine ⟨⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det α).2 (Ne.isUnit fun z => weighted_projectors_mul_inverse.1.ne_zero ?_))).trans (Fintype.card_fin _), rfl,
    fun x => Matrix.map_injective (Rat.castHom ℂ).injective ?_, mem_span_variables_of_constant_coeff_zero⟩, fun z x y h => ⟨mem_span_variables_of_constant_coeff_zero y h.1, ?_⟩⟩
  · rw [← e1, ← RingHom.map_det, z, map_zero]
  · show (Rat.castHom ℂ).mapMatrix _ = (Rat.castHom ℂ).mapMatrix _
    rw [map_mul, map_mul, matrix_relation_of_mem, matrix_relation_of_mem, e1, weighted_projectors_mul_inverse.2, ← e1]
    exact congrArg (ad D.L ℂ · * _) (funext fun i => ((Rat.castHom ℂ).map_mulVec α x i).symm)
  have c : D.e2 (a.complex_linear_combination_1 fun j => ν j) * D.complex_structure_intertwine y = D.complex_structure_intertwine (exists_positive_trace_ratio α *ᵥ y) * D.e2 (a.complex_linear_combination_1 fun j => ν j) := by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, IsHypersurfacePresentation.complex_structure_intertwine, ← analytic_on_complex_ball.Y.map_of_real_mul_vec_eq_complexify, e2]; exact weighted_projectors_mul_inverse.2 _
  rw [show (fun j => z j + ν j) = (fun j => (ν j : ℂ)) + z from add_comm z _, (zilber_pink_height_bound_holds_2 D).2.1, ← analytic_on_complex_ball.Y.map_of_real_mul_vec_eq_complexify, e2, ← mulVec_mulVec,
    ← mulVec_sub, mulVec_mulVec, show D.exi_101 (exists_positive_trace_ratio α *ᵥ y) * D.e2 (a.complex_linear_combination_1 fun j => ν j) = D.e2 (a.complex_linear_combination_1 fun j => ν j) * D.exi_101 y by
      rw [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.exi_101, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sq, sq,
        ← mul_assoc, c, mul_assoc, mul_assoc, c], ← mulVec_mulVec, h.2]

include cn
theorem affine_row_derivative : ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ D.X, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.PeriodUniformization (a.complex_linear_combination_1 fun j => I * t j) x y →
    ∀ h, differential_height_family_condition D h → (∀ j, ∃ i, 1 ≤ |(h *ᵥ fun i => (a.N j i : ℝ)) i|) → ∀ j, t j ≤ K * (1 + ‖h *ᵥ y‖) := by
  obtain ⟨C, c', h1, h2⟩ := (cn D).2.2.2.2
  obtain ⟨E, inverse_matrix_relations, hE⟩ := norm_le_projection_of_ad_cube_zero (D := D)
  have valuation_det_le_of_span : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C := fun y hy => (h1 y hy).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (valuation_det_le_of_span _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)
  have K0 : 0 ≤ D.n * C * (E * C) := by positivity
  refine ⟨1 + D.n * C * (E * C), le_add_of_nonneg_right K0, fun x hx t t0 y ht h exists_residue_hom hi j => ?_⟩
  rcases (t0 j).eq_or_lt with z | z
  · rw [← z]; positivity
  obtain ⟨g, g', bounded_relation_complexity_of_section_coordinate, ra', e, hg⟩ := exists_matrix_transport ht.1
  have e' := mul_eq_one_comm.1 e
  have h3 : ad D.L ℝ (g' *ᵥ fun i => (a.N j i : ℝ)) ^ 3 = 0 := by
    rw [SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq ra'.1.2 e']
    exact exists_frame_representative e (by rw [analytic_on_complex_ball.Y.ad_int_cast_2, ← map_pow, pow_three', (a.adjoint_commutator_estimate j j j).2, map_zero])
  have h_le_2638 : ad D.L ℂ (block_mem_lie_algebra_iff (g' *ᵥ fun i => (a.N j i : ℝ))) ^ 3 = 0 := by
    rw [ad_complexification]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [h3, map_zero])
  have b := (hE _ h3).trans (mul_le_mul_of_nonneg_left
    (one_le_inverse_branch_jacobian_bound valuation_det_le_of_span h_le_2638 z (scaled_ball_mean_le_integral a t0 hx bounded_relation_complexity_of_section_coordinate ra' e' (by rw [hg]; exact ht) j)) inverse_matrix_relations.le)
  obtain ⟨i, hi⟩ := hi j
  have r := fun i j => (h2 _ (finite_family_condition_mul exists_residue_hom bounded_relation_complexity_of_section_coordinate) i j).1
  rw [← mulVec_mulVec, hg] at r
  have k := abs_mul_vec_apply_le r (g' *ᵥ fun i => (a.N j i : ℝ)) i
  rw [mulVec_mulVec, mul_assoc _ g, e, mul_one] at k
  have mul_106 := (hi.trans k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) D.n.cast_nonneg)
  rw [show D.n * (C * (1 + ‖h *ᵥ y‖) * (E * (C / t j))) = D.n * C * (E * C) * (1 + ‖h *ᵥ y‖) / t j by ring, one_le_div₀ z] at mul_106
  linarith [norm_nonneg (h *ᵥ y)]

theorem trdeg_of_independent_coordinate_polynomials {c : ℝ} (h : ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ c * (z j).im) → ∃ y, D.PeriodUniformization (a.complex_linear_combination_1 z) x y) (t : ℝ) : ∀ᶠ u : ℝ in atTop,
    ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ c * (z j).im) → ‖z‖ ≤ t → ∀ y, D.PeriodUniformization (a.complex_linear_combination_1 z) x y →
      ‖y‖ ≤ u ∧ ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ ≤ u ∧ 1 ≤ u * ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ := by
  obtain ⟨C, c', h1, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h1 _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients).2.2.2.2
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : Continuous fun z => D.e2 (a.complex_linear_combination_1 z) := analytic_on_complex_ball.P.negated_matrix_parameter_bound.comp (by unfold IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1; fun_prop)
  have Q : IsCompact (a.K ×ˢ (closedBall 0 t ∩ ⋂ j, {z : Fin a.m → ℂ | -1 ≤ c * (z j).im})) := a.exists_finite_valuation_cover_2.1.prod
    ((isCompact_closedBall 0 t).inter_right (isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)))
  have hQ : ∀ p ∈ a.K ×ˢ (closedBall 0 t ∩ ⋂ j, {z : Fin a.m → ℂ | -1 ≤ c * (z j).im}), p.1 ∈ D.X ∧ ∃ y, D.PeriodUniformization (a.complex_linear_combination_1 p.2) p.1 y :=
    fun p m => ⟨a.exists_finite_valuation_cover_2.2 m.1, h _ m.1 _ (Set.mem_iInter.1 m.2.2)⟩
  have exists_alg_equiv_of_fixed_values : ∀ G : complex_coordinate_condition D.n ℂ × (Fin a.m → ℂ) → transform_compatible D.n ℂ, Continuous G →
      ContinuousOn (fun p : complex_coordinate_condition D.n ℝ × _ => ‖D.automorphy_factor_pow_ne_zero_and_continuous (G (D.co D.y₀ p.1, p.2)) p.1‖) _ := fun G g =>
    ((((continuous_const.matrix_mul g).matrix_mul (analytic_on_complex_ball.P.negated_matrix_parameter_bound.comp continuous_fst)).matrix_mul continuous_const).add
      continuous_const).matrix_det.norm.comp_continuousOn
        ((((hypersurface_analytic_matrix_condition D).1 _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients).1.comp continuousOn_fst fun p m => (hQ p m).1).prodMk continuousOn_snd)
  have c1 := exists_alg_equiv_of_fixed_values (fun p => D.e2 (a.complex_linear_combination_1 p.2)) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.comp continuous_snd)
  have c2 := exists_alg_equiv_of_fixed_values (fun p => D.e2 (-star p.1) * (D.e2 (a.complex_linear_combination_1 (-p.2))).map star * D.e2 (a.complex_linear_combination_1 p.2))
    (((analytic_on_complex_ball.P.negated_matrix_parameter_bound.comp continuous_fst.star.neg).matrix_mul ((prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.comp continuous_snd.neg).matrix_map continuous_star)).matrix_mul
      (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.comp continuous_snd))
  have k : ∀ x ∈ D.X, ∀ z y, D.PeriodUniformization (a.complex_linear_combination_1 z) x y → 0 < ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ ∧ sum_100 D y * ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ ^ 2 =
      ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (-star (D.co D.y₀ x)) * (D.e2 (a.complex_linear_combination_1 (-z))).map star * D.e2 (a.complex_linear_combination_1 z)) x‖ := fun x hx z y q => by
    obtain ⟨u, -, v⟩ := (cn D).1 _ (analytic_on_complex_ball.Y.product_automorphism_of_coordinates zilber_pink_height_bound_holds_2 a z) x hx y q
    have i : (D.e2 (a.complex_linear_combination_1 (-z))).map star * (D.e2 (a.complex_linear_combination_1 z)).map star = 1 := (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans (by
      rw [← (zilber_pink_height_bound_holds_2 D).2.1 a (-z) z, neg_add_cancel, show a.complex_linear_combination_1 0 = 0 by simp [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1], analytic_on_complex_ball.Y.e_two_zero]
      exact Matrix.map_one _ (map_zero _) (map_one _))
    rw [inv_eq_left_inv i] at v
    exact ⟨norm_pos_iff.2 u, v⟩
  obtain ⟨U, hU⟩ := Q.bddAbove_image (((continuousOn_const (c := C)).mul (c1.pow 2)).div c2 (fun p m => (hQ p m).2.elim fun y q =>
    ((mul_pos (h1 y q.1).1 (pow_pos (k _ (hQ p m).1 _ _ q).1 2)).trans_eq (k _ (hQ p m).1 _ _ q).2).ne') |>.add c1 |>.add
      (c1.inv₀ fun p m => (hQ p m).2.elim fun y q => (k _ (hQ p m).1 _ _ q).1.ne'))
  filter_upwards [eventually_ge_atTop U] with u l x hx z map_zeta_ratio_inv_action determinant_product_equations_of_fintype y q
  have b : C * _ ^ 2 / _ + _ + _⁻¹ ≤ u := (hU ⟨(x, z), ⟨hx, mem_closedBall_zero_iff.2 determinant_product_equations_of_fintype, Set.mem_iInter.2 map_zeta_ratio_inv_action⟩, rfl⟩).trans l
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := k x (a.exists_finite_valuation_cover_2.2 hx) z y q
  obtain ⟨g1, -, g2, -⟩ := h1 y q.1
  beta_reduce at b
  rw [← mul_106, mul_div_mul_right _ _ (pow_pos shifted_commutator_sandwich_eq_zero 2).ne'] at b
  have := (le_div_iff₀ g1).2 g2
  have i := inv_pos.2 shifted_commutator_sandwich_eq_zero
  exact ⟨by linarith, by linarith [norm_nonneg y], (div_le_iff₀ shifted_commutator_sandwich_eq_zero).1 (by rw [one_div]; linarith [norm_nonneg y])⟩

end PolynomialMethods.multivariate_polynomial_condition_29.MatrixContinuity
