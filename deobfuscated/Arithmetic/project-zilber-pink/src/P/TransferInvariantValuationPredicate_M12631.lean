import P.HeightGrowthBoundsMono_M77963
import P.MatrixBoundsOfEntrywiseApprox_M43356
import P.ContDiffAtSmulFderivApply_M33808
import P.DefinableFormulaBlockMatrixData_M25579

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.PolynomialAbsoluteValue_4
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.K
open PadicLieComparison.Q (mab_100 ordered_family_iso_of_weighted_pullback automorphy_factor_of_weighted_pullback weighted_transform_composition weighted_pullback_invariant exists_invariant_restriction_space)
open analytic_on_complex_ball (sum_100)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)
variable {D : IsHypersurfacePresentation} {R d k a b e K W L : ℕ} {α : transform_compatible D.n ℚ} {f : complex_coordinate_condition D.n ℝ → ℂ} {x y : complex_coordinate_condition D.n ℝ}

theorem exists_independent_subfamily_span_eq {ι : Type} (T : Finset ι) (u : ι → ℂ) : ∃ c ≤ T.card, ∀ t ∈ T, 1 ≤ ‖(2 * c : ℂ) - u t‖ := by
  by_contra! h
  have : Nonempty ι := ⟨(h 0 (Nat.zero_le _)).choose⟩
  choose! g g1 g2 using h
  obtain ⟨p, p1, q, bracket_quadratic_form_le, n, z⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (T.card + 1)) (t := T) (f := g)
    (by simp) fun c m => g1 c (Finset.mem_range_succ_iff.1 m)
  have u1 := g2 p (Finset.mem_range_succ_iff.1 p1)
  have mem_subfield_of_algebraic_sequence := g2 q (Finset.mem_range_succ_iff.1 bracket_quadratic_form_le)
  have := norm_sub_le_norm_sub_add_norm_sub (2 * p : ℂ) (u (g q)) (2 * q)
  rw [norm_sub_rev (u _), show (2 * p - 2 * q : ℂ) = ((2 * p - 2 * q : ℤ) : ℂ) by push_cast; rfl, Complex.norm_intCast] at this
  rw [z] at u1
  have w : |(2 * p - 2 * q : ℤ)| < 2 := by exact_mod_cast (by linarith : |((2 * p - 2 * q : ℤ) : ℝ)| < 2)
  rw [abs_lt] at w
  omega
theorem tendsto_of_flat_valuation_transfer {ι : Type} {S : Finset ι} {w : ι → ℝ} {τ c : ℝ} (t : 0 < τ) (h : ∀ i ∈ S, τ ≤ w i) {i} (m : i ∈ S)
    (l : ∏ i ∈ S, w i ≤ c * τ ^ S.card) : w i ≤ c * τ := by
  classical
  rw [← Finset.mul_prod_erase _ _ m, ← Finset.card_erase_add_one m, pow_succ', ← mul_assoc] at l
  refine le_of_mul_le_mul_right (le_trans (mul_le_mul_of_nonneg_left ?_ (t.le.trans (h i m))) l) (pow_pos t _)
  exact (Finset.prod_const τ).ge.trans (Finset.prod_le_prod₀ (fun _ _ => t.le) fun j n => h j (Finset.mem_of_mem_erase n))
theorem mat_110 {E : Type} {s : Set E} {u : E → ℝ} (c : BddAbove (u '' s)) :
    (∀ p ∈ s, u p ≤ 0) ∨ ∃ q ∈ s, 0 < u q ∧ ∀ p ∈ s, u p ≤ 2 * u q := by
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  obtain ⟨p, m, v⟩ := h
  have l := fun p (m : p ∈ s) => le_csSup c (Set.mem_image_of_mem u m)
  obtain ⟨_, ⟨q, n, rfl⟩, w⟩ := exists_lt_of_lt_csSup ⟨_, Set.mem_image_of_mem u m⟩ (half_lt_self (v.trans_le (l p m)))
  exact ⟨q, n, by linarith [l p m], fun p m => by linarith [l p m]⟩

theorem entry_bound_and_exists_pullback (B : ContainsSpecialLinear_1 R) (n : D.n ≤ R) (h : tangent_size D R α) : (∀ i j, |(α i j : ℝ)| ≤ R + 1) ∧ ∃ d ≤ A 6 R, WeightedPullbackData D D d α := by
  have l := fun i j => PolynomialMethods.K.box_parametrization_principle.arithmetic_valuation_condition_holds R _ (PolynomialMethods.K.P.dependent_map (Rat.castHom ℂ) (h.2 i j))
  have s : ∀ i j, |(α i j : ℝ)| ≤ R + 1 := fun i j => (Complex.norm_ratCast _).ge.trans (l i j).1
  obtain ⟨Z, z⟩ := (is_integral_adjoin_iff_monic_eval_eq_zero (d := R.factorial) (α := α)).1 fun i j => by
    obtain ⟨k, e⟩ := Nat.dvd_factorial (α i j).den_pos ((l i j).2.2.2.2.2.2 (α i j) rfl).1
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  have u := finite_scale_index.Z.Ari_100.is_unit_det_of_ordered_family_iso h.1
  have d0 : Z.det ≠ 0 := fun o => by
    have : (pairing_condition_of_abs_det_le Z).det = 0 := (Int.cast_det Z).symm.trans (by rw [o, Int.cast_zero])
    rw [z, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 R.factorial_ne_zero)) u.ne_zero this
  have c : ((R.factorial * Z.det.natAbs ^ 2 : ℕ) : ℚ) = Z.det ^ 2 * R.factorial := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm]
  have cont_diff_at_smul_fderiv_apply : ∀ (t : ℤ) (Y : transform_compatible D.n ℤ), pairing_condition_of_abs_det_le (t • Y) = (t : ℚ) • pairing_condition_of_abs_det_le Y := fun t Y => Matrix.ext fun _ _ => Int.cast_mul _ _
  have j : (R.factorial : ℚ) • pairing_condition_of_abs_det_le Z.adjugate = (Z.det : ℚ) • α⁻¹ := by
    have := congrArg (α⁻¹ * pairing_condition_of_abs_det_le ·) Z.mul_adjugate
    simp only [coordinate_map_mul_vec, cont_diff_at_smul_fderiv_apply, det_bound_one, z] at this
    rwa [smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_one, ← mul_assoc, nonsing_inv_mul _ u, one_mul] at this
  refine ⟨s, R.factorial * Z.det.natAbs ^ 2, ?_, weighted_pullback_self_iff.2 ⟨mul_pos R.factorial_pos (pow_pos (Int.natAbs_pos.2 d0) 2),
    mul_nonsing_inv _ u, h.1.2.2, (finite_scale_index.Z.Ari_100.ordered_family_iso_inv h.1).2.2, ⟨Z.det ^ 2 • Z, ?_⟩, (Z.det * R.factorial * R.factorial) • Z.adjugate, ?_⟩⟩
  · have f := NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B (j := 0) le_rfl
    have t := det_le (A := Z) (abv := AbsoluteValue.abs) (x := (R.factorial * (R + 1) : ℕ)) fun i j => by
      have v : ((Z i j : ℤ) : ℝ) = R.factorial * (α i j : ℝ) := by exact_mod_cast (congrFun₂ z i j : ((Z i j : ℤ) : ℚ) = R.factorial * α i j)
      have w := mul_le_mul_of_nonneg_left (s i j) (Nat.cast_nonneg R.factorial)
      rw [← Nat.abs_cast R.factorial, ← abs_mul, ← v, Nat.abs_cast] at w
      rw [AbsoluteValue.abs_apply]
      exact_mod_cast w
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, Int.abs_eq_natAbs] at t
    exact NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.up f) (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (le_trans (by exact_mod_cast t) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.up (NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B (j := 0) n))
      (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B f (NumberFieldPolynomials_5.ad B (j := 0) le_rfl (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))) (NumberFieldPolynomials_5.polynomial_sum_range_bound n)))) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))
  · rw [cont_diff_at_smul_fderiv_apply, z, c, smul_smul, Int.cast_pow]
  · rw [cont_diff_at_smul_fderiv_apply, c, Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_smul, j, smul_smul]
    congr 1
    ring
theorem matrix_norm_bound_of_entry_bound (h : ∀ i j, |(α i j : ℝ)| ≤ e) (n : D.n ≤ e) : ‖trdeg_of_independent_coordinate_polynomials (D' := D) α x‖ ≤ e ^ 2 * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le .univ fun j => (α i j : ℝ) * x j).trans
    ((Finset.sum_le_card_nsmul _ _ (e * ‖x‖) fun j _ => ?_).trans ?_)
  · exact (norm_mul _ _).trans_le (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) e.cast_nonneg)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two, mul_assoc]
    gcongr

variable (cn : analytic_on_complex_ball.smooth_continuity_condition_2)
include cn
theorem transfer_invariant_valuation_predicate (h : WeightedPullbackData D D d α) (m : x ∈ D.X) : sum_100 D (trdeg_of_independent_coordinate_polynomials α x) * ‖D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) x‖ ^ 2 = sum_100 D x := by
  have a : N.ProductFieldAutomorphism D (exists_positive_trace_ratio α) := ⟨isUnit_det_of_right_inverse (B := exists_positive_trace_ratio α⁻¹) (by rw [← finite_scale_index.L.matrix_transform_mul_1, mul_inv_eq_one_of_weighted_pullback h, finite_scale_index.L.trace_ratio_one]),
    finite_scale_index.L.hom_intertwines_ad h.2.1⟩
  have u := (fib_100.Ab.product_automorphism_of_real a).1
  have := ((cn D).1 _ (fib_100.Ab.product_automorphism_of_real a) x m _ (((cn D).2.1 _ ⟨a, h.2.1.2⟩).2 x m)).2.2
  rw [show (exists_positive_trace_ratio α).map Complex.ofReal = intermediate_field_of_polynomial_hypotheses α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this u
  rwa [show (intermediate_field_of_polynomial_hypotheses α).map star = intermediate_field_of_polynomial_hypotheses α from Matrix.ext fun i j => star_ratCast _, mul_assoc, nonsing_inv_mul _ u, mul_one] at this
variable (sl : fib_100.SL)
include sl
theorem tripotent_decomposition_pullback (h : WeightedPullbackData D D d α) (w : D.OrthogonalTripotentDecomposition 3 k f) : D.OrthogonalTripotentDecomposition (3 * d ^ 2) k (PadicLieComparison.Q.sq_le_sum_norm_pow_sq k α f) := by
  refine ⟨(((sl D _ (ordered_family_iso_of_weighted_pullback h)).1 3 three_pos).choose_spec.2 k f w).1, fun γ g y m => ?_⟩
  obtain ⟨Z, z⟩ := (weighted_pullback_self_iff.1 h).2.2.2.2.1
  obtain ⟨δ, u, v⟩ := mab_100 (M := 3) ((mul_one d).subst (motive := fun d => WeightedPullbackData D D d _) (weighted_pullback_comp h (exists_intertwining_congruence_element g))) h (A := Z * γ.1)
    (by rw [coordinate_map_mul_vec, z, smul_mul_assoc]; rfl) z fun i j => by
      rw [← mul_sub_one, mul_apply]
      exact Finset.dvd_sum fun l _ => ((mem_congruence_image_iff.1 g).2 l j).mul_left _
  rw [← matrix_action_eq_arithmetic_action, weighted_transform_composition cn (exists_intertwining_congruence_element g) m, v, weighted_pullback_invariant cn w u h m, complex_matrix_eq_int_cast]

theorem exists_quartic_duplication_matrix (auxiliary_polynomial_substitution_1 : weight_submonoid.substitution_intermediate_valuation_condition) {C : D.LevelIndexedCoordinateFamily} (h : WeightedPullbackData D D d α) (s : ∀ i j, |(α i j : ℝ)| ≤ e) (n : D.n ≤ e) (bs : analytic_matrix_data.AnalyticParametrization 3 k (C.θ 3))
    (adjoin_image_eq_top_of_base_change : uniform_size_condition D (3 * d ^ 2) b) (exists_simultaneous_valuation_decomposition : global_growth_of_local_norm_bound D b) (co : analytic_derivation_condition_1 D b) (cm : analytic_differential_condition_93 a e C) (l1 : b ≤ a) (exists_square_decomposition_of_quartic : a ≤ e)
    (exi_119 : ((2 * b + 1) ^ D.n) ^ D.n ≤ a) (exists_affine_fourth_power_repr : (b * (1 + e ^ 5)) ^ b ≤ K) (count_le_succ_height_mul_pi : K ^ (k + 1) ≤ W) (height_succ_le_pow_two : 2 * a ≤ W)
    (base_le_threshold : e * (4 * W ^ 2) ^ a + W ≤ L) (m : y ∈ D.X) (i) : ‖PadicLieComparison.Q.sq_le_sum_norm_pow_sq k α (C.θ 3 · i) y‖ ≤ L * ‖C.θ 3 y‖ := by
  classical
  obtain ⟨-, com_109, exists_valuation_comparison_family, -, transform_polynomial_pair⟩ := bs
  have : Nonempty _ := ⟨i⟩
  obtain ⟨o, homogeneous_relation_matrix⟩ := Finite.exists_max fun i => ‖C.θ 3 y i‖
  have t : ‖C.θ 3 y‖ = ‖C.θ 3 y o‖ := ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 homogeneous_relation_matrix).antisymm (norm_le_pi_norm _ o)
  have t0 : 0 < ‖C.θ 3 y o‖ := t ▸ norm_pos_iff.2 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  obtain z | ⟨x, x1, deformed_anticommutator, cubic_parameter_bound⟩ := mat_110 (s := polar_bilinear_form D b) (u := fun x => ‖C.θ 3 x‖) (by
    choose c p q using fun i => (exists_valuation_comparison_family i).1.2
    refine ⟨∑ i, |c i| * (1 + b) ^ p i, ?_⟩
    rintro _ ⟨x, v, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => le_trans ((q i x v.1).trans ?_)
      (Finset.single_le_sum (f := fun i => |c i| * (1 + b : ℝ) ^ p i) (fun _ _ => by positivity) (Finset.mem_univ i))
    have := v.2
    gcongr
    exact le_abs_self _)
  · exact absurd (exists_simultaneous_valuation_decomposition k _ 0 (exists_valuation_comparison_family o) (fun p v => (norm_le_pi_norm _ o).trans (z p v)) y m) (by rw [zero_mul]; exact t0.not_ge)
  let T := Fintype.piFinset fun _ : Fin D.n => Fintype.piFinset fun _ : Fin D.n => Finset.Icc (-(b : ℤ)) b
  have relation_witness_compatible : T.card ≤ a := by
    refine le_trans (le_of_eq ?_) exi_119
    simp only [T, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 2
    omega
  obtain ⟨c, c1, c2⟩ := exists_independent_subfamily_span_eq T fun Z => PadicLieComparison.Q.sq_le_sum_norm_pow_sq k (α * pairing_condition_of_abs_det_le Z) (C.θ 3 · i) y / C.θ 3 y o
  have curve_point_vanishing_of_fiber_hypotheses : ‖(2 * c : ℂ)‖ ≤ W := by exact_mod_cast (by omega : 2 * c ≤ W)
  have spec_sup_to_inverse := tripotent_decomposition_pullback cn sl h (exists_valuation_comparison_family i)
  have fg : D.OrthogonalTripotentDecomposition (3 * d ^ 2) k fun p => 2 * c * C.θ 3 p o - PadicLieComparison.Q.sq_le_sum_norm_pow_sq k α (C.θ 3 · i) p :=
    have u := polynomial_differential_condition_15.K.tripotent_decomposition_const_mul_1 (2 * c) (polynomial_differential_condition_15.K.orthogonal_decomposition_of_dvd (exists_valuation_comparison_family o) (dvd_mul_right 3 (d ^ 2)))
    ⟨(analytic_on_complex_ball.P.intertwining_condition D).sub_mem u.1 spec_sup_to_inverse.1, fun γ g p v => (congrArg₂ (· - ·) (u.2 γ g p v) (spec_sup_to_inverse.2 γ g p v)).trans (mul_sub ..).symm⟩
  obtain ⟨S, s0, s1, s2⟩ := exists_invariant_restriction_space cn sl (mul_pos three_pos (pow_pos h.1 2)) fg
  obtain ⟨P, -, p1, p2, projection_eq_of_bracket_eq_zero⟩ := auxiliary_polynomial_substitution_1 D 3 k 1 _ _ S ⟨com_109, fun j f => ⟨transform_polynomial_pair j f, fun ⟨P, u, v⟩ => polynomial_differential_condition_15.K.tripotent_decomposition_congr
    (polynomial_differential_condition_15.K.homogeneous_eval_tripotent_decomposition (wt := 1) (fun o => (mul_one k).symm.subst (motive := fun k => D.OrthogonalTripotentDecomposition 3 k _) (exists_valuation_comparison_family o)) u) v⟩⟩ (by rw [mul_one]; exact s2)
  have valuation_bound_polynomial_eval : ∀ p : D.X, ‖MvPolynomial.eval (C.θ 3 p) (P.coeff 0)‖ = ∏ G ∈ S, ‖G p‖ := fun p => by
    rw [← Polynomial.eval₂_at_zero, projection_eq_of_bracket_eq_zero, norm_prod]
    simp only [zero_sub, norm_neg]
  have eventually_residue_span_bound : ∀ G ∈ S, ∃ Z ∈ T, WeightedPullbackData D D 1 (pairing_condition_of_abs_det_le Z) ∧
      G = D.X.restrict fun p => 2 * c * C.θ 3 p o - PadicLieComparison.Q.sq_le_sum_norm_pow_sq k (α * pairing_condition_of_abs_det_le Z) (C.θ 3 · i) p := fun G v => by
    obtain ⟨γ, g, rfl⟩ := (s0 G).1 v
    obtain ⟨τ, u1, -, mem_subfield_of_algebraic_sequence⟩ := adjoin_image_eq_top_of_base_change.2 γ⁻¹ (inv_mem (generated_le_of_subset (one_dvd 3) g))
    have triple_sub_one_mul_eq_zero : τ⁻¹ ∈ D.norm_kronecker_eq_mul 3 := by simpa using mul_mem (generated_le_of_subset (dvd_mul_right 3 _) mem_subfield_of_algebraic_sequence) g
    refine ⟨τ⁻¹.1, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 (abs_le.1 (u1 i j).2),
      exists_intertwining_congruence_element triple_sub_one_mul_eq_zero, funext fun p => ?_⟩
    have u4 := weighted_pullback_invariant cn fg (inv_mem mem_subfield_of_algebraic_sequence) (exists_intertwining_congruence_element triple_sub_one_mul_eq_zero) p.2
    rw [← matrix_cast_mul_1, show (τ⁻¹ * γ⁻¹)⁻¹ * τ⁻¹ = γ by group] at u4
    refine u4.trans ((div_eq_iff (pow_ne_zero _ (automorphy_factor_of_weighted_pullback cn (exists_intertwining_congruence_element triple_sub_one_mul_eq_zero) p.2).1)).2 ?_)
    have h_loc_20248 : C.θ 3 (arithmeticAction_1 τ⁻¹ p) o = _ * C.θ 3 p o := (exists_valuation_comparison_family o).2 _ triple_sub_one_mul_eq_zero p p.2
    beta_reduce
    rw [weighted_transform_composition cn (exists_intertwining_congruence_element triple_sub_one_mul_eq_zero) p.2, matrix_action_eq_arithmetic_action, h_loc_20248, complex_matrix_eq_int_cast]
    change _ = (2 * c * C.θ 3 p o - PadicLieComparison.Q.sq_le_sum_norm_pow_sq k (α * inv_height_bound_iff_mul_mem τ⁻¹) (C.θ 3 · i) p) * _
    ring
  have Sc : S.card ≤ a := (Finset.card_le_card fun G v => let ⟨Z, u, _, w⟩ := eventually_residue_span_bound G v
    Finset.mem_image.2 ⟨Z, u, w.symm⟩).trans (Finset.card_image_le.trans relation_witness_compatible)
  have e1 : 1 ≤ e := ((Nat.one_le_pow _ _ (by positivity)).trans exi_119).trans exists_square_decomposition_of_quartic
  have norm_sq_mul_pow_le_sum_of_squares : ∀ p ∈ D.X, ‖p‖ ≤ (e ^ 5 : ℕ) → exi_101 b p ≤ K ∧ ∀ j, ‖C.θ 3 p j‖ ≤ 2 * ‖C.θ 3 x‖ * W := fun p v w =>
    ⟨valuation_entry_le_factor_mul_norm_sq w exists_affine_fourth_power_repr, fun j => (exists_simultaneous_valuation_decomposition k _ _ (exists_valuation_comparison_family j) (fun q u => (norm_le_pi_norm _ j).trans (cubic_parameter_bound q u)) p v).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ annihilator_bound_pos.le (valuation_entry_le_factor_mul_norm_sq w exists_affine_fourth_power_repr) _).trans (by exact_mod_cast count_le_succ_height_mul_pi)) (by positivity))⟩
  have := cm S.card Sc (P.coeff 0) ((4 * W ^ 2 * ‖C.θ 3 x‖) ^ S.card) (by simpa [p1] using p2 0) (fun p v => by
    refine (valuation_bound_polynomial_eval ⟨p, v.1⟩).trans_le ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun G u => ?_).trans_eq (Finset.prod_const _))
    obtain ⟨Z, u1, mem_subfield_of_algebraic_sequence, rfl⟩ := eventually_residue_span_bound G u
    have q := weighted_pullback_comp h mem_subfield_of_algebraic_sequence
    obtain ⟨evr_100, blm_100⟩ := norm_sq_mul_pow_le_sum_of_squares p v.1 (v.2.trans (Nat.cast_le.2 (Nat.le_self_pow (by decide) e)))
    have def_100 := (norm_sq_mul_pow_le_sum_of_squares (trdeg_of_independent_coordinate_polynomials (α * pairing_condition_of_abs_det_le Z) p) (q.2.1.2 p v.1) (by
      rw [action_iff_mul_action]
      refine (matrix_norm_bound_of_entry_bound s n).trans ((mul_le_mul_of_nonneg_left ((matrix_norm_bound_of_entry_bound (fun i j => ?_) n).trans
        (mul_le_mul_of_nonneg_left v.2 (by positivity))) (by positivity)).trans_eq (by push_cast; ring))
      have := (abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 u1 i) j))).trans (Nat.cast_le.2 (l1.trans exists_square_decomposition_of_quartic))
      change |(((Z i j : ℤ) : ℚ) : ℝ)| ≤ _
      exact_mod_cast this)).2 i
    obtain ⟨_, _, valuation_det_le_of_span, -⟩ := (cn D).2.2.2.2
    have g1 := transfer_invariant_valuation_predicate cn q v.1
    have g2 := (valuation_det_le_of_span _ (q.2.1.2 p v.1)).2.1
    have lift_compatibility_of_intertwining := (co.1 p v.1).2.1.trans (mul_le_mul_of_nonneg_right evr_100 (valuation_det_le_of_span p v.1).1.le)
    have eventually_eq_of_equal_invariants := norm_pos_iff.2 (automorphy_factor_of_weighted_pullback cn q v.1).1
    have K1 : (1 : ℝ) ≤ K := one_le_aeval_annihilator_bound.trans evr_100
    have level_subgroup_of_matrix_and_polynomial : 1 ≤ W * ‖D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses (α * pairing_condition_of_abs_det_le Z)) p‖ ^ k := by
      refine le_trans (le_trans (one_le_pow₀ ?_) (mul_pow _ _ _).le) (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ K1 k.le_succ).trans (by exact_mod_cast count_le_succ_height_mul_pi)) (by positivity))
      replace lift_compatibility_of_intertwining := lift_compatibility_of_intertwining.trans (mul_le_mul_of_nonneg_left (g1.ge.trans (mul_le_of_le_one_left (sq_nonneg _) g2)) K.cast_nonneg)
      by_contra! w
      nlinarith
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_mul _ _).trans_le (mul_le_mul curve_point_vanishing_of_fiber_hypotheses (blm_100 o) (norm_nonneg _) W.cast_nonneg))
      (show _ ≤ 2 * ‖C.θ 3 x‖ * W * W from ?_)).trans_eq (by ring))
    rw [PadicLieComparison.Q.sq_le_sum_norm_pow_sq, norm_div, norm_pow, div_le_iff₀ (pow_pos eventually_eq_of_equal_invariants k), mul_assoc]
    exact def_100.trans (le_mul_of_one_le_right (by positivity) level_subgroup_of_matrix_and_polynomial)) x (weierstrass_bound_mono l1 x1) y m
  rw [valuation_bound_polynomial_eval ⟨y, m⟩, mul_pow, ← mul_assoc, mul_right_comm, t] at this
  have r := tendsto_of_flat_valuation_transfer t0 (fun G u => by
    obtain ⟨Z, u1, -, rfl⟩ := eventually_residue_span_bound G u
    have := mul_le_mul_of_nonneg_right (c2 Z u1) t0.le
    rwa [one_mul, ← norm_mul, sub_mul, div_mul_cancel₀ _ (norm_pos_iff.1 t0)] at this) s1 (le_of_mul_le_mul_right this (pow_pos deformed_anticommutator _))
  have singleton_height_bound_iff : 1 ≤ W := by have := (Nat.one_le_pow _ _ (by positivity)).trans exi_119; omega
  have l : (e * (4 * W ^ 2) ^ S.card + W : ℝ) ≤ L := by
    exact_mod_cast le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left e (Nat.pow_le_pow_right (by positivity) Sc)) W) base_le_threshold
  rw [t]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l t0.le)
  rw [add_mul, ← sub_sub_cancel (2 * c * C.θ 3 y o) (PadicLieComparison.Q.sq_le_sum_norm_pow_sq ..), add_comm]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right curve_point_vanishing_of_fiber_hypotheses t0.le)) r)

theorem exists_congruent_factor (auxiliary_polynomial_substitution_1 : weight_submonoid.substitution_intermediate_valuation_condition) {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (g : GradedFractionGenerators F) (red : valuation_reduction_principle F) (co : smooth_continuity_condition_2 F) (exists_simultaneous_valuation_decomposition : analytic_field_condition F) (cm : general_type_finite_sup_condition F S) : siegel_uniformization_of_galois_compatibility (mem_succ_of_bounded_iteration F) S := by
  intro D R b s l α q k h_le_427 bs y m
  obtain ⟨a1, d, d1, h⟩ := entry_bound_and_exists_pullback s.1 s.2.1.1 q
  have B := (height_growth_bounds_iterate g s 4).1
  have differential_field_condition_11 := (height_growth_bounds_iterate g s 2).1
  have r : ∀ j, R ≤ F^[j] R := fun j => J.iterate_le_succ_level g j.zero_le R
  have power_growth_estimate_of_le_pow : ∀ j, D.n ≤ A j (F^[2] R) := fun j => NumberFieldPolynomials_5.polynomial_sum_range_bound (s.2.1.1.trans (r 2))
  have par_102 : ∀ j, F^[2] R ≤ A j (F^[4] R) := fun j => NumberFieldPolynomials_5.polynomial_sum_range_bound (J.iterate_le_succ_level g (by decide) R)
  have le_one_sub_inv_mul : ∀ j, F^[3] R ≤ A j (F^[4] R) := fun j => NumberFieldPolynomials_5.polynomial_sum_range_bound (J.iterate_le_succ_level g (by decide) R)
  have c := exists_quartic_duplication_matrix cn sl auxiliary_polynomial_substitution_1 (K := A 4 (F^[4] R)) (W := A 5 (F^[4] R)) (L := A 10 (F^[4] R)) h
    (fun i j => (a1 i j).trans (by exact_mod_cast (NumberFieldPolynomials_5.ad s.1 (j := 0) le_rfl (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations s.1 (by decide))).trans (iterate_mono_3 g (i := 0) (k := 4) R)))
    (s.2.1.1.trans (r 4)) bs
    ((red D _ (height_growth_bounds_iterate g s 1)).2.2 _ (mul_pos three_pos (pow_pos h.1 2))
      ((NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter s.1 (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations s.1 (by decide)) (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic s.1 d1 (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations s.1 (by decide)))).trans (iterate_mono_3 g (i := 0) (k := 1) R)))
    (valuation_derivation_principle.at exists_simultaneous_valuation_decomposition g s 0 2) (valuation_derivation_principle.at co g s 0 2) (valuation_derivation_principle.at cm g s 3 4) (J.iterate_le_succ_level g (a := 2) (by decide) R) (le_one_sub_inv_mul 0)
    ((NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic differential_field_condition_11 (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic differential_field_condition_11 (NumberFieldPolynomials_5.ad differential_field_condition_11 (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter differential_field_condition_11 (j := 0) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations differential_field_condition_11 (by decide)) le_rfl) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations differential_field_condition_11 (by decide))) (power_growth_estimate_of_le_pow _)) (power_growth_estimate_of_le_pow _)).trans
      (iterate_mono_3 g (i := 2) (k := 3) R))
    (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (par_102 _) (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (j := 0) le_rfl (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide))))) (par_102 _))
    (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B le_rfl (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.polynomial_sum_range_bound (h_le_427.trans (r 4))) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) (le_one_sub_inv_mul _))
    (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B le_rfl (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))) (le_one_sub_inv_mul _)))
      (NumberFieldPolynomials_5.up le_rfl)) m
  have u : ((A 10 (F^[4] R) : ℕ) : ℝ) ^ 2 ≤ b := by
    exact_mod_cast ((NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B le_rfl (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide : 2 ≤ _))).trans (iterate_mono_3 g (i := 4) (k := 6) R)).trans (iterate_le_of_le_ninety_nine g l)
  obtain ⟨_, _, valuation_det_le_of_span, -⟩ := (cn D).2.2.2.2
  have symmetric_shear_conjugation := (valuation_det_le_of_span y m).1
  have g1 := (valuation_det_le_of_span _ (h.2.1.2 y m)).1
  have v : ‖(S.C D).θ 3 (trdeg_of_independent_coordinate_polynomials α y)‖ ≤ A 10 (F^[4] R) * ‖(S.C D).θ 3 y‖ * ‖D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) y‖ ^ k :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have := c i
      rwa [PadicLieComparison.Q.sq_le_sum_norm_pow_sq, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (automorphy_factor_of_weighted_pullback cn h m).1) k)] at this
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) v 2) (pow_pos g1 k).le).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right u (by positivity)))
  rw [← transfer_invariant_valuation_predicate cn h m]
  change _ * sum_100 D (trdeg_of_independent_coordinate_polynomials α y) ^ k = _
  ring

end PolynomialMethods.multivariate_polynomial_condition_29.PolynomialAbsoluteValue_4
