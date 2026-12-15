import P.DifferentialIntegrality_M03930
import P.ExistsExponentialCountingParameters_M64142
import P.CoordinateMapMulVec_M48485

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.PolynomialMatrixSpaces
open finite_scale_index finite_scale_index.IsHypersurfacePresentation finite_scale_index.L finite_scale_index.fib_100.int_102 Matrix Filter Topology MvPolynomial
open W (aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 bifiltration_and_deriv_compatibility_of_over)
open polynomial_differentiation_condition_1 (FilteredRationalSection Sig_100)
open analytic_on_complex_ball.P (intertwining_condition)
open fib_100 (pairing_condition_of_abs_det_le int_mul_vec_cast_rat)
variable {D : IsHypersurfacePresentation} {β β' : transform_compatible D.n ℚ} {d d' M : ℕ}

theorem exists_common_denominator (h : ∀ i j, (β i j).den ∣ d) : ∃ A : transform_compatible D.n ℤ, pairing_condition_of_abs_det_le A = (d : ℚ) • β := by
  choose c hc using h
  refine ⟨of fun i j => c i j * (β i j).num, Matrix.ext fun i j => ?_⟩
  rw [Matrix.smul_apply, hc i j, Nat.cast_mul, smul_eq_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  simp
theorem exists_alg_equiv_of_fixed_values (h : ∀ x, β * ad D.L ℚ x = ad D.L ℚ (β *ᵥ x) * β) (im : (exists_positive_trace_ratio β).mulVec '' D.X = D.X) (i : β * β' = 1) (i' : β' * β = 1)
    (a : ∀ i j, (β i j).den ∣ d) (b : ∀ i j, (β' i j).den ∣ d') {γ} (g : γ ∈ D.norm_kronecker_eq_mul (M * (d * d'))) :
    ∃ δ ∈ D.norm_kronecker_eq_mul M, exists_congruent_lift_of_small_coordinates ℝ δ * exists_positive_trace_ratio β = exists_positive_trace_ratio β * exists_congruent_lift_of_small_coordinates ℝ γ := by
  obtain ⟨A, a⟩ := exists_common_denominator a
  obtain ⟨B, b⟩ := exists_common_denominator b
  have o : ∀ (c : ℕ) (Z : transform_compatible D.n ℤ), pairing_condition_of_abs_det_le (1 + (c : ℤ) • Z) = 1 + (c : ℚ) • pairing_condition_of_abs_det_le Z := fun c Z => by
    ext i j; simp [one_apply, -zsmul_eq_mul, -natCast_zsmul]
  have k : ∀ γ ∈ D.norm_kronecker_eq_mul (M * (d * d')), ∃ G : transform_compatible D.n ℤ, ConjugatePeriodLattice M G 1 ∧ pairing_condition_of_abs_det_le G = β * inv_height_bound_iff_mul_mem γ * β' := fun γ g => by
    choose Z z using (((canonical_heights D _).1 γ).1 g).2
    refine ⟨1 + (M : ℤ) • (A * of Z * B), fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl, ?_⟩
    have : inv_height_bound_iff_mul_mem γ = pairing_condition_of_abs_det_le (1 + ((M * (d * d') : ℕ) : ℤ) • of Z) := congrArg pairing_condition_of_abs_det_le (eq_add_of_sub_eq' (Matrix.ext z))
    rw [this, o, o, coordinate_map_mul_vec, coordinate_map_mul_vec, a, b]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul,
      mul_comm (d : ℚ)]
  obtain ⟨G, c, f⟩ := k γ g
  obtain ⟨G', -, f'⟩ := k _ (inv_mem g)
  have s : pairing_condition_of_abs_det_le G * β = β * inv_height_bound_iff_mul_mem γ := by rw [f, Matrix.mul_assoc, i', Matrix.mul_one]
  have gg : G * G' = 1 := representation_ext (by
    rw [coordinate_map_mul_vec, f', ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_assoc β, show inv_height_bound_iff_mul_mem γ * inv_height_bound_iff_mul_mem γ⁻¹ = 1 from (lift_mul_inv_and_inv_mul γ).1,
      Matrix.mul_one, i]
    exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  have weighted_projectors_mul_inverse := (((canonical_heights D _).1 γ).1 g).1
  have s' : exists_congruent_lift_of_small_coordinates ℝ (⟨G, G', gg, mul_eq_one_comm.1 gg⟩ : matrix_transformation_group D.n) * exists_positive_trace_ratio β = exists_positive_trace_ratio β * exists_congruent_lift_of_small_coordinates ℝ γ := by
    have q : ∀ γ : matrix_transformation_group D.n, exists_congruent_lift_of_small_coordinates ℝ γ = exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ) := fun γ => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [q, q, ← matrix_transform_mul_1, ← matrix_transform_mul_1]; exact congrArg exists_positive_trace_ratio s
  refine ⟨_, ((canonical_heights D M).1 _).2 ⟨⟨fun x => representation_ext ?_, ?_⟩, c⟩, s'⟩
  · rw [coordinate_map_mul_vec, coordinate_map_mul_vec, map_ad_int_rat, map_ad_int_rat, int_mul_vec_cast_rat, f]
    exact height_prod_le_add (matrix_condition_inverse_2 h i i') (height_prod_le_add ((canonical_heights D M).2 γ weighted_projectors_mul_inverse).2.2.1 h) _
  · refine (congrArg _ im.symm).trans (.trans ?_ ((congrArg _ weighted_projectors_mul_inverse.2).trans im))
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) s').trans (mulVec_mulVec _ _ _).symm)
theorem affine_pullback_mem_of_differentiable {g : transform_compatible D.n ℝ} (h : ∀ y ∈ D.X, g *ᵥ y ∈ D.X) {f : complex_coordinate_condition D.n ℝ → ℂ} (m : f ∈ D.affine_pullback_mem) (a : D.DifferentiablePointGerm fun y => f (g *ᵥ y)) :
    (fun y => f (g *ᵥ y)) ∈ D.affine_pullback_mem := by
  obtain ⟨-, C, k, b⟩ := m
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨a, |C| * (1 + A) ^ k, k, fun y hy => (b _ (h y hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)
theorem exists_bounded_automorphy_factor_1 (exists_bounded_integer_kernel_generators : polynomial_differentiation_condition_1.zilber_pink_height_conjecture) (tr : polynomial_differentiation_condition_1.monomial_parameter_count_condition) (D : IsHypersurfacePresentation) (α : transform_compatible D.n ℚ) (N : ℕ) (h : D.OrderedFamilyIso D α) (a : rational_matrix_bound_2 N α) (b : rational_matrix_bound_2 N α⁻¹) :
    ∃ (q : ℕ) (j : _ → ℂ), 0 < q ∧ q ≤ N ^ 2 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧ ∀ M k f, D.OrthogonalTripotentDecomposition M k f →
      (D.OrthogonalTripotentDecomposition (M * q) k fun y => j y ^ k * f (aeval_eq_zero_iff_of_prime_relation α y)) ∧ ∃ g, D.OrthogonalTripotentDecomposition (M * q) k g ∧ ∀ y ∈ D.X, f y = j y ^ k * g (aeval_eq_zero_iff_of_prime_relation α y) := by
  obtain ⟨d, d0, d1, a⟩ := a
  obtain ⟨d', h_loc_19278, h_loc_7169, b⟩ := b
  obtain ⟨α', i, i'⟩ := exists_inverse_with_denominator_1 h.1 h.2.1
  rw [inv_eq_right_inv i] at b
  have v : ∀ y, exists_positive_trace_ratio α' *ᵥ exists_positive_trace_ratio α *ᵥ y = y := fun y => by rw [mulVec_mulVec, ← matrix_transform_mul_1, i', trace_ratio_one, one_mulVec]
  obtain ⟨exists_uniform_bound_of_bounded_displacement, -, -, ho, j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound⟩ := tr D D (exists_positive_trace_ratio α) ⟨(rank_of_isUnit _ (mulVec_injective_iff_isUnit.1 (bijective_mul_vec_and_image_cover h).1.1)).trans
    (Fintype.card_fin _), rfl, hom_intertwines_ad h.2.2, h.2.2.2 _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients⟩
  have imaginary_part_valuation : (exists_positive_trace_ratio α').mulVec '' D.X = D.X := by
    conv_lhs => rw [← exists_uniform_bound_of_bounded_displacement.image_eq, Set.image_image]
    simp only [v, Set.image_id']
  have eventually_eq_of_equal_invariants : ∀ y ∈ D.X, j y ≠ 0 := fun y m z => ((exists_bounded_integer_kernel_generators D y m).2.2.1 y m).2.1 (by rw [(exists_bounded_integer_kernel_generators D y m).2.1, ← (tensor_valuation_bound y m).1, z]; simp)
  have co : ∀ {L} γ, ∀ δ ∈ D.norm_kronecker_eq_mul L, exists_congruent_lift_of_small_coordinates ℝ δ * exists_positive_trace_ratio α = exists_positive_trace_ratio α * exists_congruent_lift_of_small_coordinates ℝ γ → ∀ y ∈ D.X, arithmeticAction_1 δ (exists_positive_trace_ratio α *ᵥ y) = exists_positive_trace_ratio α *ᵥ arithmeticAction_1 γ y ∧
      D.automorphy_factor_pow_ne_zero_and_continuous (exists_congruent_lift_of_small_coordinates ℂ δ) (exists_positive_trace_ratio α *ᵥ y) * j y = j (arithmeticAction_1 γ y) * D.automorphy_factor_pow_ne_zero_and_continuous (exists_congruent_lift_of_small_coordinates ℂ γ) y := fun γ δ m e y hy => by
    have u := (((canonical_heights D _).1 δ).1 m).1
    have := (coordinate_ratio_bound _ _ e).2.2 ⟨analytic_on_complex_ball.P.automorphism_of_congruent_lift u, fun y hy => u.2.le ⟨y, hy, rfl⟩⟩ y hy
    simp only [polynomial_differentiation_condition_1.ad_intertwine_mul_vec, exists_congruent_lift_of_small_coordinates, Matrix.map_map, Function.comp_def, Complex.ofReal_intCast] at this
    exact ⟨(mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) e).trans (mulVec_mulVec _ _ _).symm), this⟩
  refine ⟨d * d', fun y => (j y)⁻¹, Nat.mul_pos d0 h_loc_19278, (Nat.mul_le_mul d1 h_loc_7169).trans_eq (sq N).symm, fun y m => inv_ne_zero (eventually_eq_of_equal_invariants y m),
    fun M k f m => ⟨⟨(intertwining_condition D).mul_mem ((intertwining_condition D).pow_mem deriv_eq_sub_base_value k) (affine_pullback_mem_of_differentiable exists_uniform_bound_of_bounded_displacement.mapsTo m.1 ((ho f).1 m.1.1)), fun γ g y hy => ?_⟩,
      fun x => (j ^ k * f) (exists_positive_trace_ratio α' *ᵥ x), ⟨?_, fun δ g x hx => ?_⟩, fun y hy => ?_⟩⟩
  · obtain ⟨δ, g', e⟩ := exists_alg_equiv_of_fixed_values h.2.2.1 exists_uniform_bound_of_bounded_displacement.image_eq i i' a b g
    obtain ⟨e1, e2⟩ := co γ δ g' e y hy
    have z := eventually_eq_of_equal_invariants _ (((((canonical_heights D _).1 γ).1 g).1).2.le ⟨y, hy, rfl⟩)
    show _ * f (exists_positive_trace_ratio α *ᵥ _) = _ * (_ * f (exists_positive_trace_ratio α *ᵥ _))
    rw [← e1, m.2 δ g' _ (exists_uniform_bound_of_bounded_displacement.mapsTo hy), eq_mul_inv_iff_mul_eq₀ (eventually_eq_of_equal_invariants y hy) |>.2 e2, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow,
      mul_assoc (j _), inv_mul_cancel_left₀ z]
  · have u := (intertwining_condition D).mul_mem ((intertwining_condition D).pow_mem derivation_coordinate_eq_sum k) m.1
    exact affine_pullback_mem_of_differentiable (fun y hy => imaginary_part_valuation.le ⟨y, hy, rfl⟩) u ((ho _).2 (by simpa only [v] using u.1))
  · obtain ⟨y, hy, rfl⟩ := exists_uniform_bound_of_bounded_displacement.surjOn hx
    obtain ⟨γ, g', e⟩ := exists_alg_equiv_of_fixed_values (matrix_condition_inverse_2 h.2.2.1 i i') imaginary_part_valuation i' i b a (mul_comm d d' ▸ g)
    obtain ⟨e1, e2⟩ := co γ δ g (by
      rw [← mul_one (exists_positive_trace_ratio α * _), ← trace_ratio_one, ← i', matrix_transform_mul_1, mul_assoc, ← mul_assoc (exists_congruent_lift_of_small_coordinates ℝ γ), e, ← mul_assoc, ← mul_assoc, ← matrix_transform_mul_1, i, trace_ratio_one,
        one_mul]) y hy
    simp only [e1, v, Pi.mul_apply, Pi.pow_apply]
    rw [m.2 γ g' y hy, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, e2]
  · show _ = _ * (j ^ k * f) (exists_positive_trace_ratio α' *ᵥ exists_positive_trace_ratio α *ᵥ y)
    rw [v, Pi.mul_apply, Pi.pow_apply, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero k (eventually_eq_of_equal_invariants y hy))]

theorem derivative_in_chart (hc : Lie.bounded_convex_lie_chart_laws) (D : IsHypersurfacePresentation) (y) (hy : y ∈ D.X) : ∀ᶠ p in 𝓝 (y, y), p.1 ∈ D.X → ∀ γ ∈ D.norm_kronecker_eq_mul 3, p.2 = arithmeticAction_1 γ p.1 → γ = 1 := by
  obtain ⟨C, C0, h⟩ := analytic_on_complex_ball.P.exists_arithmetic_entry_bound (D := D) hc
  obtain ⟨B, hB⟩ := exists_nat_ge (C * ((1 + (‖y‖ + 1)) * (1 + (‖y‖ + 1))))
  have f : {γ : matrix_transformation_group D.n | ∀ i j, γ.1 i j ∈ Set.Icc (-B : ℤ) B}.Finite := (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
    Set.finite_Icc (-B : ℤ) B).preimage (f := fun γ : matrix_transformation_group D.n => γ.1) Units.val_injective.injOn
  filter_upwards [(eventually_all_finite f).2 fun γ _ => eventually_all.2 fun n : y - arithmeticAction_1 γ y ≠ 0 =>
    (show ContinuousAt (fun p : complex_coordinate_condition D.n ℝ × complex_coordinate_condition D.n ℝ => p.2 - exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ p.1) (y, y) by fun_prop).eventually_ne n,
    (continuousAt_fst.norm.eventually_lt continuousAt_const (lt_add_one ‖y‖)),
    (continuousAt_snd.norm.eventually_lt continuousAt_const (lt_add_one ‖y‖))] with p a b c m γ g e
  refine congrArg Subtype.val (analytic_on_complex_ball.P.exists_embedding_transcendental_image canonical_heights dvd_rfl hy ⟨γ, g⟩ (by_contra fun n => a γ (fun i j => abs_le.1 ?_)
    (sub_ne_zero.2 (Ne.symm n)) (sub_eq_zero.2 e)))
  have := h γ (((canonical_heights D 3).1 γ).1 g).1 _ m i j
  rw [← e] at this
  exact_mod_cast this.trans (le_trans (by gcongr) hB)

theorem norm_eval_homogeneous_le {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ} (h : P.IsHomogeneous k) (v : ι → ℂ) :
    ‖eval v P‖ ≤ (∑ m ∈ P.support, ‖P.coeff m‖) * ‖v‖ ^ k := by
  rw [eval_eq, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m a => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [h.degree_eq_sum_deg_support a, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _)
theorem norm_root_le_coeff_sum {n : ℕ} {a : ℕ → ℂ} {c : ℕ → ℝ} {z : ℂ} {t : ℝ} (t0 : 0 ≤ t) (c0 : ∀ m, 0 ≤ c m) (h : ∀ m, ‖a m‖ ≤ c m * t ^ (n - m))
    (e : ∑ m ∈ Finset.range n, a m * z ^ m + z ^ n = 0) : ‖z‖ ≤ (∑ m ∈ Finset.range n, c m + 1) * t := not_lt.1 fun l => by
  have s := mul_nonneg (Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) => c0 m) t0
  rw [add_mul, one_mul] at l
  have z0 : 0 < ‖z‖ := by linarith
  have : ‖z‖ ^ n * ‖z‖ ≤ ‖z‖ ^ n * ((∑ m ∈ Finset.range n, c m) * t) := by
    conv_lhs => rw [← norm_pow, eq_neg_of_add_eq_zero_right e, norm_neg, ← norm_mul, Finset.sum_mul]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun m k => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 k)
    have := h m
    have u : t ^ r ≤ ‖z‖ ^ r := pow_le_pow_left₀ t0 (by linarith) r
    have := c0 m
    rw [show m + r + 1 - m = r + 1 by omega] at *
    calc _ = ‖a m‖ * (‖z‖ ^ m * ‖z‖) := by rw [norm_mul, norm_mul, norm_pow, mul_assoc]
      _ ≤ c m * (‖z‖ ^ r * t) * (‖z‖ ^ m * ‖z‖) := by gcongr; exact le_trans ‹_› (by rw [pow_succ]; gcongr)
      _ = _ := by ring
  linarith [le_of_mul_le_mul_left this (pow_pos z0 n)]
theorem growth_of_uniform_domination (bs : absolute_value_hypothesis) (group_action_of_lie_data : is_adjoint_weight_basis.filtered_section_integrality) (D : IsHypersurfacePresentation) (k : ℕ) (κ : Type) [Fintype κ] (u : complex_coordinate_condition D.n ℝ → κ → ℂ) (com_109 : 0 < k)
    (h : ∀ j f, D.OrthogonalTripotentDecomposition 3 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j) : (∀ y ∈ D.X, u y ≠ 0) ∧
    ∀ Γ Y j f, Sig_100 D Γ Y → FilteredRationalSection D Γ 1 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j := by
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  obtain ⟨w, wei_121, transform_polynomial_pair⟩ := b.full
  choose C hC using fun i => h w (fun y => θ y i ^ k) (mul_comm w k ▸ (transform_polynomial_pair k _).2 ⟨X i ^ k, isHomogeneous_X_pow i k, by simp⟩)
  have t : ∀ y ∈ D.X, ‖θ y‖ ^ k ≤ ‖C‖ * ‖u y‖ ^ w := fun y hy => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity)
    (Nat.cast_pos.2 com_109)).1 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _)
      (by positivity) (Nat.cast_pos.2 com_109)).2 (by
        rw [Real.rpow_natCast, ← norm_pow]
        exact (hC i y hy).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (norm_le_pi_norm C i)) (by positivity))))
      |>.trans' (Real.rpow_natCast _ _).ge
  refine ⟨fun y hy z => b.model.ne y hy (by simpa [z, wei_121.ne', com_109.ne'] using (t y hy).antisymm (by simp [z, wei_121.ne'])),
    fun Γ Y j f l s => ?_⟩
  obtain ⟨A, -, hA⟩ := group_action_of_lie_data D 3 w r θ three_pos dvd_rfl wei_121 (fun i => mul_one w ▸ (transform_polynomial_pair 1 _).2 ⟨X i, isHomogeneous_X ℂ i, by simp⟩)
    fun k f m => let ⟨_, p, e⟩ := (transform_polynomial_pair k f).1 m; ⟨_, fun y hy => e y hy ▸ norm_eval_homogeneous_le p _⟩
  have fx : ∀ y ∈ D.X, y ∈ W.ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over 1) := fun y m => ⟨m, by rw [show bifiltration_and_deriv_compatibility_of_over 1 = 1 from trace_ratio_one, one_mulVec]⟩
  have m := (intertwining_condition D).pow_mem (show f ∈ D.affine_pullback_mem from ⟨s.1.1, s.1.2.imp fun _ h => h.imp fun _ h y m => h y (fx y m)⟩) w
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := hA Γ Y (k * j) (f ^ w) l ⟨⟨m.1, m.2.imp fun _ h => h.imp fun _ h y m => h y m.1⟩, fun γ g c y m => by
    rw [Pi.pow_apply, Pi.pow_apply, s.2 γ g c y m, mul_pow, ← pow_mul, mul_comm w]⟩
  obtain ⟨B, constantZero_1, hB⟩ := A.mulVecLin.toContinuousLinearMap.bound
  obtain ⟨E, inverse_matrix_relations, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖f y ^ w‖ ≤ E * ‖A *ᵥ θ y‖ ^ (k * j) := ⟨_, by positivity, fun y hy =>
    norm_root_le_coeff_sum (a := fun m => eval (A *ᵥ θ y) (P.coeff m)) (n := P.natDegree) (by positivity)
      (fun m => Finset.sum_nonneg fun μ (_ : μ ∈ (P.coeff m).support) => norm_nonneg ((P.coeff m).coeff μ))
      (fun m => by rw [← pow_mul, mul_comm (k * j)]; exact norm_eval_homogeneous_le (p2 m).1 _) (by
        simpa [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.leadingCoeff] using projection_eq_of_bracket_eq_zero y hy)⟩
  refine ⟨E * (B ^ k * ‖C‖) ^ j + 1, fun y hy => le_of_pow_le_pow_left₀ wei_121.ne' (by positivity) ?_⟩
  have a : ‖A *ᵥ θ y‖ ≤ B * ‖θ y‖ := hB _
  have := t y hy
  calc _ ≤ E * (B * ‖θ y‖) ^ (k * j) := (norm_pow _ _).ge.trans ((hE y hy).trans (by gcongr))
    _ ≤ E * (B ^ k * (‖C‖ * ‖u y‖ ^ w)) ^ j := by rw [pow_mul, mul_pow]; gcongr
    _ = E * (B ^ k * ‖C‖) ^ j * (‖u y‖ ^ j) ^ w := by ring
    _ ≤ _ := by
      rw [mul_pow _ _ w]; gcongr
      exact (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) wei_121.ne')

end PolynomialMethods.AdjointGeneratingTriple.PolynomialMatrixSpaces
