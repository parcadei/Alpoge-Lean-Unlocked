import P.EventuallyScaleEstimateOfLiftAndShadow_M37447
import P.AffineLieMorphismOfTorsionFixed_M56479
import P.DisjointAverageNormDistBounds_M52385
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex Filter Topology
variable {g : ℕ}

def term (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n - y ∘ .inr) ⬝ᵥ τ *ᵥ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n - y ∘ .inr) / 2 + (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)
def period_point_functional (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℂ) : ℂ := ∑' n, term τ y n
def exists_bounded_eliminant_of_invariant_family (m : power_series_order_ideal g → ℤ) : ℂ := ex (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (m ∘ .inl) ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (m ∘ .inr) / 2)
def theta_summand_3 (τ : WittCoordinateLift g) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ := ex (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n ⬝ᵥ τ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n / 2 + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n ⬝ᵥ z)
theorem theta_translate_eq_exp_mul (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℚ) : exists_rational_intertwiner_of_weight_vanishing τ y = period_point_functional τ fun i => (y i : ℂ) := by
  unfold exists_rational_intertwiner_of_weight_vanishing period_point_functional term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, int_family_apply, sub_eq_add_neg, neg_div]
theorem symplectic_pairing_eq_dot_difference (x y : power_series_order_ideal g → ℂ) : exists_integral_adjoint_separator (J (Fin g) ℤ) x y = -((x ∘ .inl) ⬝ᵥ (y ∘ .inr)) + (x ∘ .inr) ⬝ᵥ (y ∘ .inl) := by
  simp [exists_integral_adjoint_separator, J, dotProduct, mulVec, complexify_quadratic_matrix_apply, one_apply]
theorem symplectic_form_chart : CommonFormallyEtaleHypersurfaceChart (J (Fin g) ℤ) := ⟨J_transpose _ _, J_squared _ _⟩
theorem map_symplectic_matrix_real : bifiltration_and_deriv_compatibility_of_over (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, lift_integer_matrix_apply, one_apply]
theorem cast_dot_product {κ : Type} [Fintype κ] (a b : κ → ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b = (a ⬝ᵥ b : ℤ) := by simp [dotProduct, int_family_apply]
theorem symmetric_dot_mul_swap {τ : WittCoordinateLift g} (h : τ.IsSymm) (a b : Fin g → ℂ) : a ⬝ᵥ τ *ᵥ b = b ⬝ᵥ τ *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
theorem complex_function_transform_add_shift (τ : WittCoordinateLift g) (m : power_series_order_ideal g → ℤ) (y : power_series_order_ideal g → ℂ) :
    period_point_functional τ (y + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) = exists_bounded_eliminant_of_invariant_family m * ex (exists_integral_adjoint_separator (J (Fin g) ℤ) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) y / 2) * period_point_functional τ y := by
  rw [period_point_functional, period_point_functional, ← tsum_mul_left, ← (Equiv.addRight (m ∘ .inr)).tsum_eq]
  congr 1; ext n
  have e1 : (y + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) ∘ .inl = y ∘ .inl + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (m ∘ .inl) := rfl
  have e2 : (y + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) ∘ .inr = y ∘ .inr + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (m ∘ .inr) := rfl
  have spe_100 : (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) ∘ .inl = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (m ∘ .inl) := rfl
  have finite_prime_condition_of_max_valuation_diff : (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) ∘ .inr = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (m ∘ .inr) := rfl
  simp only [term, exists_bounded_eliminant_of_invariant_family, ← determinant_product_equations_add, Equiv.coe_addRight, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, map_add, add_sub_add_right_eq_sub, symplectic_pairing_eq_dot_difference]
  refine ex_eq_of_sub_even (n ⬝ᵥ (m ∘ .inl)) ?_
  rw [← cast_dot_product]
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (m ∘ .inl))]
  ring
theorem bounded_period_graph {τ : WittCoordinateLift g} (h : τ.IsSymm) (w : Fin g → ℂ) : bou_100 (J (Fin g) ℤ) (period_point_functional τ) (Sum.elim (τ *ᵥ w) w) := by
  intro y
  rw [period_point_functional, period_point_functional, ← tsum_mul_left]
  congr 1; ext n
  have e1 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inl = y ∘ .inl + τ *ᵥ w := rfl
  have e2 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inr = y ∘ .inr + w := rfl
  simp only [term, ← determinant_product_equations_add, e1, e2, symplectic_pairing_eq_dot_difference, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  generalize prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n - y ∘ .inr = u
  congr 1
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub, mulVec_sub, dotProduct_comm (τ *ᵥ w),
    symmetric_dot_mul_swap h w u]
  ring
theorem coefficient_product_eq_indicator_mul {τ : WittCoordinateLift g} (h : τ.IsSymm) (y : power_series_order_ideal g → ℂ) (n : Fin g → ℤ) : term τ y n =
    ex (((y ∘ .inr) ⬝ᵥ τ *ᵥ (y ∘ .inr) - (y ∘ .inr) ⬝ᵥ (y ∘ .inl)) / 2) * theta_summand_3 τ (y ∘ .inl - τ *ᵥ (y ∘ .inr)) n := by
  simp only [term, theta_summand_3, ← determinant_product_equations_add]
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, mulVec_sub, symmetric_dot_mul_swap h (y ∘ .inr) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n)]
  ring
theorem summable_prod_pi {f : ℤ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hf : Summable f) : Summable fun n : Fin g → ℤ => ∏ i, f (n i) := by
  refine summable_of_sum_le (c := ∏ _i : Fin g, ∑' n, f n) (fun n => Finset.prod_nonneg fun i _ => h0 _) fun s => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
    (fun n hn => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hn)
    fun n _ _ => Finset.prod_nonneg fun i _ => h0 _).trans ?_
  rw [← Finset.prod_univ_sum _ fun _ n => f n]
  gcongr <;> first
    | exact hf.sum_le_tsum _ fun n _ => h0 n
    | exact fun i _ => Finset.sum_nonneg fun n _ => h0 n
    | exact Finset.sum_nonneg fun n _ => h0 n
theorem exists_pos_quadratic_lower_bound_3 {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  obtain ⟨c, hc, H⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_forall_le' (f := fun x => x ⬝ᵥ Y *ᵥ x) (a := 0)
    (by unfold mulVec dotProduct; fun_prop) fun x hx => by
      simpa using h.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)
  refine ⟨c / (g + 1), by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn := norm_pos_iff.2 hx
  have h1 := H (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1
  have h2 : ∑ i, x i ^ 2 ≤ g * ‖x‖ ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => x i ^ 2) (‖x‖ ^ 2) fun i _ =>
      sq_le_sq' (neg_le_of_abs_le (norm_le_pi_norm x i)) (le_of_abs_le (norm_le_pi_norm x i))
    simpa using this
  rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) g),
    mul_pos (mul_pos hn hn) hc]
def exists_uniform_lattice_bound_1 (c R : ℝ) (n : Fin g → ℤ) : ℝ := ∏ i, Real.exp (-Real.pi * (c * (n i) ^ 2 - 2 * R * |n i|))
theorem summable_gaussian_majorant {c : ℝ} (hc : 0 < c) (R : ℝ) : Summable (exists_uniform_lattice_bound_1 (g := g) c R) :=
  summable_prod_pi (f := fun n => Real.exp (-Real.pi * (c * n ^ 2 - 2 * R * |n|))) (fun _ => (Real.exp_pos _).le)
    (by simpa using summable_pow_mul_jacobiTheta₂_term_bound R hc 0)
theorem norm_theta_term_le_majorant {τ : WittCoordinateLift g} {c R : ℝ} (hc : ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x) {z : Fin g → ℂ}
    (hz : ‖z‖ ≤ R) (n : Fin g → ℤ) : ‖theta_summand_3 τ z n‖ ≤ exists_uniform_lattice_bound_1 c R n := by
  rw [theta_summand_3, automorphy_bound_of_finite_cosets, exists_uniform_lattice_bound_1, ← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n ⬝ᵥ τ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n / 2 + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n ⬝ᵥ z).im =
      ((fun i => (n i : ℝ)) ⬝ᵥ τ.map im *ᵥ fun i => (n i : ℝ)) / 2 + ∑ i, n i * (z i).im := by
    simp [dotProduct, mulVec, int_family_apply]
  have h2 : -∑ i, 2 * R * ((|n i| : ℤ) : ℝ) ≤ 2 * ∑ i, n i * (z i).im := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have a := ((abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)).trans hz
    have b := neg_abs_le (n i * (z i).im)
    rw [abs_mul] at b
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left a (abs_nonneg (n i : ℝ))]
  rw [h1]
  nlinarith [hc fun i => (n i : ℝ), Real.pi_pos]
theorem summable_norm_theta_terms {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (z : Fin g → ℂ) : Summable fun n => ‖theta_summand_3 τ z n‖ := by
  obtain ⟨c, hc, H⟩ := exists_pos_quadratic_lower_bound_3 h.2
  exact (summable_gaussian_majorant hc ‖z‖).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_theta_term_le_majorant H le_rfl)
theorem summable_norm_theta_term {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (y : power_series_order_ideal g → ℂ) : Summable fun n => ‖term τ y n‖ := by
  simp only [coefficient_product_eq_indicator_mul h.1, norm_mul]; exact (summable_norm_theta_terms h _).mul_left _
theorem complex_function_condition_of_differentiable {κ : Type} [Fintype κ] {f : (κ → ℂ) → ℂ} (h : Differentiable ℂ f) : complex_function_condition_2 f :=
  ⟨h.continuous, fun p q => h.comp (by fun_prop)⟩
theorem theta_series_function_condition {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : complex_function_condition_2 fun z => ∑' n, theta_summand_3 τ z n := by
  obtain ⟨c, hc, H⟩ := exists_pos_quadratic_lower_bound_3 h.2
  have ht : ∀ n, complex_function_condition_2 fun z => theta_summand_3 τ z n := fun n => complex_function_condition_of_differentiable (by unfold theta_summand_3 dotProduct; fun_prop)
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, fun p q ζ => ?_⟩
  · exact (continuousOn_tsum (s := Metric.ball 0 (‖z‖ + 1)) (fun n => (ht n).1.continuousOn) (summable_gaussian_majorant hc _)
      fun n x hx => norm_theta_term_le_majorant H (mem_ball_zero_iff.1 hx).le n).continuousAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  · refine (differentiableOn_tsum_of_summable_norm (U := Metric.ball 0 (‖ζ‖ + 1))
      (summable_gaussian_majorant hc (‖p‖ + (‖ζ‖ + 1) * ‖q‖)) (fun n => ((ht n).2 p q).differentiableOn) Metric.isOpen_ball
      fun n x hx => norm_theta_term_le_majorant H ((norm_add_le _ _).trans ?_) n).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simp))
    rw [norm_smul]; gcongr; exact (mem_ball_zero_iff.1 hx).le
theorem complex_function_condition_of_mem {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : complex_function_condition_2 (period_point_functional τ) := by
  unfold period_point_functional
  simp only [coefficient_product_eq_indicator_mul h.1, tsum_mul_left]
  refine (complex_function_condition_of_differentiable (by unfold mulVec dotProduct Function.comp; fun_prop)).mul ?_
  have := (theta_series_function_condition h).comp (LinearMap.funLeft ℂ ℂ (Sum.inl : _ → power_series_order_ideal g) - τ.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr) 0
  simp only [add_zero] at this; exact this
theorem complex_transform_ne_zero {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : period_point_functional τ ≠ 0 := by
  intro h0
  have := has_sum_zero_frequency_fiber (summable_norm_theta_terms h 0) id (fun t => by
    refine Eq.trans ?_ (congrFun h0 (Sum.elim (siegel_lattice_integrality t) 0))
    simp [period_point_functional, term, theta_summand_3, determinant_product_equations_add]) 0
  have h2 := this.unique (hasSum_single (0 : Fin g → ℤ) fun b hb => by simp [hb.symm])
  simp [theta_summand_3, ex_zero_2] at h2
theorem eigenvector_iff_support_weight (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (v : power_series_order_ideal g → ℂ) :
    exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) *ᵥ v = I • v ↔ ∃ w, v = Sum.elim (τ *ᵥ w) w := by
  have h1 : ∀ w, exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) *ᵥ Sum.elim (τ *ᵥ w) w = I • Sum.elim (τ *ᵥ w) w := fun w => by
    have := congrArg (· *ᵥ w) ((((l1 g).1 τ h).2.2.2.2 _).2 rfl)
    simp only [← mulVec_mulVec, smul_mulVec, fromRows_mulVec, one_mulVec] at this
    exact this
  refine ⟨fun wed_100 => ⟨v ∘ .inr, ?_⟩, by rintro ⟨w, rfl⟩; exact h1 w⟩
  set z := v ∘ .inl - τ *ᵥ (v ∘ .inr) with hz
  have e : v - Sum.elim (τ *ᵥ (v ∘ .inr)) (v ∘ .inr) = Sum.elim z 0 := by ext (i | i) <;> simp [hz]
  have h2 : exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) *ᵥ Sum.elim z 0 = I • Sum.elim z 0 := by rw [← e, mulVec_sub, wed_100, h1, smul_sub]
  have h3 : exists_nonzero_twisted_power_sum (τ.map im)⁻¹ *ᵥ z = 0 := by
    ext i; simpa [complex_of_rooted_direction_system, mulVec, dotProduct, matrix_entry_apply] using congrFun h2 (.inr i)
  have h4 : z = 0 := by
    have := congrArg (exists_nonzero_twisted_power_sum (τ.map im) *ᵥ ·) h3
    simpa [← map_mul, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit] using this
  rw [← sub_eq_zero, e, h4]; simp
theorem approximate_translations_of_small_range (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : ApproximateRootTranslations (J (Fin g) ℤ) exists_bounded_eliminant_of_invariant_family (complex_of_rooted_direction_system τ) (period_point_functional τ) := by
  have hH : period_point_functional τ ∈ period_comparison_family (J (Fin g) ℤ) (complex_of_rooted_direction_system τ) := ⟨complex_function_condition_of_mem h, fun v wed_100 => by
    obtain ⟨w, rfl⟩ := (eigenvector_iff_support_weight l1 h v).1 wed_100; exact bounded_period_graph h.1 w⟩
  have hL : ∀ m, L (J (Fin g) ℤ) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) (period_point_functional τ) = exists_bounded_eliminant_of_invariant_family m • period_point_functional τ := fun m => translation_eigenvector_iff.2 (complex_function_transform_add_shift τ m)
  have A : ∀ f ∈ period_comparison_family (J (Fin g) ℤ) (complex_of_rooted_direction_system τ), (∀ m, L (J (Fin g) ℤ) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) f = exists_bounded_eliminant_of_invariant_family m • f) →
      complex_function_condition_2 (fun z => f (Sum.elim z 0)) ∧ EquivariantAnalyticProjection (fun z => f (Sum.elim z 0)) ∧
        (paired_frame_bound_of_det (fun z => f (Sum.elim z 0)) 0 = 0 → f = 0) := fun f hf hl => by
    have hx := fun w => hf.2 _ ((eigenvector_iff_support_weight l1 h _).2 ⟨w, rfl⟩)
    have a1 : complex_function_condition_2 (fun z => f (Sum.elim z 0)) := by
      convert hf.1.comp (fromRows (1 : WittCoordinateLift g) (0 : WittCoordinateLift g)).mulVecLin 0 using 3
      ext (i | i) <;> simp
    have a2 : EquivariantAnalyticProjection (fun z => f (Sum.elim z 0)) := fun z m => by
      have := translation_eigenvector_iff.1 (hl (Sum.elim m 0)) (Sum.elim z 0)
      have e : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Sum.elim m 0 : power_series_order_ideal g → ℤ) = Sum.elim (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) 0 := by ext (i | i) <;> simp [int_family_apply]
      rw [e, symplectic_pairing_eq_dot_difference] at this
      simpa [← Sum.elim_add_add, exists_bounded_eliminant_of_invariant_family, ex_zero_2] using this
    refine ⟨a1, a2, fun h0 => funext fun y => ?_⟩
    have a3 := vanishing_of_translation_law a1 a2 (fun n => ⟨ex (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n ⬝ᵥ τ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n / 2), τ *ᵥ (-prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n), fun z => by
      have evr_100 := translation_eigenvector_iff.1 (hl (Sum.elim 0 n)) (Sum.elim z 0)
      have e : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Sum.elim 0 n : power_series_order_ideal g → ℤ) = Sum.elim (0 : Fin g → ℂ) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n) := by ext (i | i) <;> simp [int_family_apply]
      have blm_100 := hx (-prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n) (Sum.elim z (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n))
      rw [e, symplectic_pairing_eq_dot_difference] at evr_100
      rw [symplectic_pairing_eq_dot_difference] at blm_100
      simp only [← Sum.elim_add_add, exists_bounded_eliminant_of_invariant_family, Sum.elim_comp_inl, Sum.elim_comp_inr, add_zero, zero_add, map_zero,
        zero_dotProduct, zero_div, ex_zero_2, neg_zero, one_mul, add_neg_cancel] at evr_100 blm_100
      rw [add_comm, blm_100, evr_100, ← mul_assoc, ← mul_assoc, ← determinant_product_equations_add, ← determinant_product_equations_add]
      congr 2
      simp only [mulVec_neg, neg_dotProduct, dotProduct_comm (τ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n)]
      ring⟩) h0
    have := hx (y ∘ .inr) (Sum.elim (y ∘ .inl - τ *ᵥ (y ∘ .inr)) 0)
    rw [a3, mul_zero, ← Sum.elim_add_add] at this
    simpa using this
  refine ⟨symplectic_form_chart, ((l1 g).1 τ h).1, by rw [map_symplectic_matrix_real]; exact ((l1 g).1 τ h).2.1, fun m => ?_, hH, hL, complex_transform_ne_zero h,
    fun f hf hl => ?_⟩
  · rw [exists_bounded_eliminant_of_invariant_family, ← determinant_product_equations_add, add_halves, cast_dot_product, quadratic_exp_invariant_int_shift]
  · obtain ⟨a1, a2, a3⟩ := A _ hH hL
    obtain ⟨evr_100, blm_100, -⟩ := A f hf hl
    have h0 := fun h' => complex_transform_ne_zero h (a3 h')
    set c := paired_frame_bound_of_det (fun z => f (Sum.elim z 0)) 0 / paired_frame_bound_of_det (fun z => period_point_functional τ (Sum.elim z 0)) 0 with hc
    refine ⟨c, sub_eq_zero.1 ((A _ (sub_mem hf (Submodule.smul_mem _ c hH)) fun m => ?_).2.2 ?_)⟩
    · rw [map_sub, map_smul, hl, hL, smul_sub, smul_comm]
    · have := MeasureTheory.integral_sub (integrable_hat evr_100.1 blm_100 0) ((integrable_hat a1.1 a2 0).const_mul c)
      rw [MeasureTheory.integral_const_mul] at this
      refine this.trans ?_
      change paired_frame_bound_of_det _ 0 - c * paired_frame_bound_of_det _ 0 = 0
      rw [hc, div_mul_cancel₀ _ h0, sub_self]

end SiegelGeometry.number_field_prime_condition_16
