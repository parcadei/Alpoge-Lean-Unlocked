import P.HeightGrowthBoundsMono_M77963
import P.ExistsBalancingAutomorphism_M16443
import P.MapPowAndAevalOfMapMulRight_M29272
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.PermutedCoordinateValuationGap_M68241

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.matrix_index_family_2
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix Complex Metric K Function
open analytic_on_complex_ball.Y (product_automorphism_of_coordinates action_iff_mul_action)
open SiegelGeometry (ex)
variable {D : IsHypersurfacePresentation} {R b c j k m : ℕ} {F : ℕ → ℕ} {t : Fin m → ℝ}

instance scale_dominates_iterate {g : GradedFractionGenerators F} {B : ContainsSpecialLinear_1 R} : ScaleDominates (product_coordinate_model_of_automorphic_norm g B) (F^[j] R) j := ⟨le_rfl⟩
theorem o153732 (g : GradedFractionGenerators F) (s : HeightGrowthBounds D R) {t : ℕ} (k : ℕ) {j : ℕ} [h : ScaleDominates (product_coordinate_model_of_automorphic_norm g s.1) t j] (l : j ≤ k := by decide) : t ≤ F^[k] R :=
  o097893 (product_coordinate_model_of_automorphic_norm g s.1) t k l
section
variable {E : Type} [SeminormedAddGroup E] {y : E}
theorem annihilator_bound_le_exp : exi_101 b y ≤ Real.exp (b * b * (1 + ‖y‖)) := by
  rw [mul_assoc, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (b * (1 + ‖y‖))]) b
theorem annihilator_bound_le_pow_mul_exp (h : 1 ≤ b) : exi_101 b y ≤ ((2 * b * b) ^ b : ℕ) * Real.exp ((1 + ‖y‖) / 2) := by
  have : (0 : ℝ) < b := Nat.cast_pos.2 h
  rw [show (1 + ‖y‖) / 2 = b * ((1 + ‖y‖) / (2 * b)) by field_simp, Real.exp_nat_mul, Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity))) b
  push_cast
  field_simp
end
theorem dependent_of_bounded_rational {p q : ℕ} (h : 0 < q) (a : p ≤ R) (a' : q ≤ R) : is_dependent_over_set R ((p : ℚ) / q) := by
  refine ⟨Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C (-p : ℤ), fun e => ?_, Polynomial.natDegree_linear_le.trans (by omega), fun i => ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) e
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
    simp at this
    omega
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, abs_le]
    split_ifs <;> omega
  · have : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
    simp [mul_div_cancel₀, this]

def integral_matrix_cast_eq (z : Fin m → ℂ) (j : Fin m) : ℂ := ex (z j / 6)
theorem norm_exponential_coordinate_1 (z : Fin m → ℂ) (j : Fin m) : ‖integral_matrix_cast_eq z j‖ = Real.exp (-(Real.pi / 3 * (z j).im)) := by
  rw [integral_matrix_cast_eq, ex, norm_exp]
  simp
  ring
theorem mem_closed_ball_of_im_nonneg {z : Fin m → ℂ} (h : ∀ j, 0 ≤ (z j).im) : integral_matrix_cast_eq z ∈ closedBall (0 : Fin m → ℂ) (1 + 1 / b) :=
  mem_closedBall_zero_iff.2 (((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (norm_exponential_coordinate_1 z j).trans_le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := h j; positivity)))).trans (le_add_of_nonneg_right (by positivity)))
theorem norm_imaginary_vector_le (t : Fin m → ℝ) : ‖fun j => I * t j‖ ≤ ‖t‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => by simpa using norm_le_pi_norm t j
theorem le_exp_of_pointwise_decay {A W : ℝ} (t0 : ∀ j, 0 ≤ t j) (h0 : A ≤ W) (h : ∀ j, A ≤ W * Real.exp (-t j)) : A ≤ W * Real.exp (-‖t‖) := by
  cases isEmpty_or_nonempty (Fin m)
  · simpa [Subsingleton.elim t 0] using h0
  · obtain ⟨j, u⟩ := Finite.exists_max t
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i => (Real.norm_of_nonneg (t0 i)).trans_le (u i))
      ((le_abs_self _).trans (norm_le_pi_norm t j)) ▸ h j
theorem automorphy_factor_norm_bounds {a : D.CompactDomainData} (n : PeriodGrowthBounds R b a) {x} (hx : x ∈ a.K) {z : Fin a.m → ℂ} (h : ∀ j, 0 ≤ (z j).im) :
    ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ ≤ exi_101 b z ∧ 1 ≤ exi_101 b z * ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ :=
  let ⟨_, _, _, u⟩ := n.tr x hx z fun j => (neg_nonpos.2 (by positivity)).trans (h j); u
theorem ackermann_iterate_bound {A u v : ℝ} (h : 1 ≤ u * v) (a : 0 ≤ A) : A ≤ A * v ^ k * u ^ k :=
  (le_mul_of_one_le_right a (one_le_pow₀ h (n := k))).trans_eq (by ring)

theorem tripotent_period_estimate (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : analytic_on_complex_ball.finite_family_type) {a : D.CompactDomainData} (n : PeriodGrowthBounds R b a) (evr_100 : 1 ≤ b) (l : (b * (1 + 4)) ^ b ≤ c) {x} (hx : x ∈ a.K)
    {f} (h : D.OrthogonalTripotentDecomposition 3 k f) {s : ℝ} (u : ∀ y ∈ polar_bilinear_form D c, ‖f y‖ ≤ s) : ∃ Θ : (Fin a.m → ℂ) → ℂ, DifferentiableOn ℂ Θ (closedBall 0 (1 + 1 / b)) ∧
      (∀ q ∈ closedBall 0 (1 + 1 / b : ℝ), ‖Θ q‖ ≤ s * c ^ k ∧ (analytic_on_complex_ball.SeparatingPolynomialData D k f → (∃ j, q j = 0) → Θ q = 0)) ∧
      ∀ z y, (∀ j, 0 ≤ (z j).im) → D.PeriodUniformization (a.complex_linear_combination_1 z) x y → ‖f y‖ = ‖Θ (integral_matrix_cast_eq z)‖ * ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ ^ k := by
  have tr := n.tr x hx
  have h_le_2666 : (1 / b : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 evr_100) b.cast_nonneg
  have eta_pos : (0 : ℝ) ≤ 1 / b := by positivity
  generalize (1 / b : ℝ) = η at *
  obtain ⟨x', t', -⟩ := tr (fun _ => -(I * η)) fun j => by simp
  have X := a.exists_finite_valuation_cover_2.2 hx
  obtain ⟨η', e0, O, -, o, -, H⟩ := matrix_lattice_of_coprime_level D 3 a {x'} three_pos isCompact_singleton (Set.singleton_subset_iff.2 t'.1)
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  replace o : D.co D.y₀ x' ∈ O := o ⟨x', rfl, rfl⟩
  obtain ⟨eventually_eq_of_equal_invariants, exists_residue_unit_generator, -⟩ := (cn D).1 _ (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _) x X x' t'
  obtain ⟨ρ, e⟩ : ∃ ρ, ρ = Real.exp (Real.pi / 3 * η) := ⟨_, rfl⟩
  have r : 1 + η ≤ ρ := by nlinarith [Real.add_one_le_exp (Real.pi / 3 * η), Real.pi_gt_three]
  have tendsto_inv_pow_at_top_zero : 0 < ρ := by linarith
  have mp : ∀ q ∈ closedBall (0 : Fin a.m → ℂ) ρ, ((ρ : ℂ)⁻¹ • q, D.co D.y₀ x') ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η' / (3 : ℕ))) ×ˢ O :=
    fun q m => ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt (by
      rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg tendsto_inv_pow_at_top_zero.le]
      exact inv_mul_le_one_of_le₀ (mem_closedBall_zero_iff.1 m) tendsto_inv_pow_at_top_zero.le) (Real.one_lt_exp_iff.2 (by positivity))), o⟩
  obtain ⟨T, eT⟩ : ∃ T : (Fin a.m → ℂ) → ℂ, T = fun q => Θ ((ρ : ℂ)⁻¹ • q, D.co D.y₀ x') / D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 fun _ => -(I * η))) x ^ k := ⟨_, rfl⟩
  have d : DifferentiableOn ℂ T (closedBall 0 ρ) := eT ▸ DirectSumDecomposition.differentiable_on_div_const (a1.differentiableOn.comp (by fun_prop) mp) _
  have key : ∀ z y, (∀ j, -η ≤ (z j).im) → D.PeriodUniformization (a.complex_linear_combination_1 z) x y → ‖f y‖ = ‖T (integral_matrix_cast_eq z)‖ * ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ ^ k := fun z y hz t => by
    obtain ⟨z, rfl⟩ : ∃ z', z = z' + fun _ => -(I * η) := ⟨_, (sub_add_cancel _ _).symm⟩
    have e1 := (weighted_projectors_mul_inverse D).2.1 a z fun _ => -(I * η)
    have e2 : (ρ : ℂ)⁻¹ • integral_matrix_cast_eq (z + fun _ => -(I * η)) = fun j => ex (z j / (2 * (3 : ℕ))) := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, e, ofReal_exp, ← exp_neg, integral_matrix_cast_eq, ex, ex, ← exp_add, Pi.add_apply]
      congr 1
      push_cast
      linear_combination (-(Real.pi / 3) * η) * I_sq
    rw [← a2 x' t'.1 o z y (fun j => by have := hz j; simp at this; linarith)
      ((action_iff_mul_action weighted_projectors_mul_inverse X (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _) t' (product_automorphism_of_coordinates weighted_projectors_mul_inverse a z)).2 (e1 ▸ t)), ← norm_pow, ← norm_mul, e1, exists_residue_unit_generator, eT]
    simp only [e2]
    congr 1
    rw [mul_pow]
    field_simp
  have norm_sq_mul_pow_le_sum_of_squares := DirectSumDecomposition.derivation_height_gap_bound tendsto_inv_pow_at_top_zero d (S := s * c ^ k) fun w hw => by
    obtain ⟨z, specialize_integer_variables⟩ : ∃ z : Fin a.m → ℂ, z = fun j => (3 / Real.pi * arg (w j) : ℝ) - I * η := ⟨_, rfl⟩
    have im : ∀ j, -η ≤ (z j).im := fun j => by rw [specialize_integer_variables]; simp only [sub_im, ofReal_im, I_mul_im, ofReal_re, zero_sub, le_refl]
    have nz : ‖z‖ ≤ (4 : ℕ) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
      rw [specialize_integer_variables]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_of_nonneg eta_pos, norm_mul, Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (abs_arg_le_pi (w j)) (by positivity : 0 ≤ 3 / Real.pi)
      rw [div_mul_cancel₀ _ Real.pi_ne_zero] at this
      rw [Real.norm_eq_abs, Nat.cast_ofNat]
      linarith
    have weighted_idempotent_presentation : integral_matrix_cast_eq z = w := funext fun j => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [← norm_mul_exp_arg_mul_I (w j), hw, e, ofReal_exp, ← exp_add, integral_matrix_cast_eq, ex, specialize_integer_variables]
      congr 1
      push_cast
      have i : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ this
      linear_combination (-(Real.pi / 3) * η) * I_sq + (arg (w j) * I) * i
    obtain ⟨y, t, mixed_anticommutator_eq_scaled_delta, -, h_le_4472⟩ := tr z im
    have p := valuation_entry_le_factor_mul_norm_sq nz l
    refine (ackermann_iterate_bound (k := k) (h_le_4472.trans (mul_le_mul_of_nonneg_right p (norm_nonneg _))) (norm_nonneg _)).trans ?_
    rw [← weighted_idempotent_presentation, ← key z y im t]
    exact mul_le_mul_of_nonneg_right (u y ⟨t.1, mixed_anticommutator_eq_scaled_delta.trans p⟩) (by positivity)
  have exists_subst_hom_preserving_constant := closedBall_subset_closedBall (x := (0 : Fin a.m → ℂ)) r
  exact ⟨T, d.mono exists_subst_hom_preserving_constant, fun q m => ⟨norm_sq_mul_pow_le_sum_of_squares q (exists_subst_hom_preserving_constant m), fun v ⟨j, w⟩ => by rw [eT]; simp only [a3 v _ (mp q (exists_subst_hom_preserving_constant m)) ⟨j, by simp [w]⟩, zero_div]⟩,
    fun z y v => key z y fun j => (neg_nonpos.2 eta_pos).trans (v j)⟩

end PolynomialMethods.multivariate_polynomial_condition_29.matrix_index_family_2
