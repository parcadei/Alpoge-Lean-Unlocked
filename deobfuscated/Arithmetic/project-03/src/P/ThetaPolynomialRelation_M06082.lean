module
public import P.PeriodCoordinateLocus_M72827
public import P.ThetaMemSpan_M12407
public import P.PolynomialDegreeConditionHolds_M83496
public import P.MatrixFunctionBoundHolds_M63911

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

variable {g : ℕ}



private def lift_fin_vector {M : ℕ} (q : Fin g → Fin M) : Fin g → ℤ := fun j => ((q j : ℕ) : ℤ)

private lemma complex_integer_vector_smul (m : ℤ) (u : Fin g → ℤ) :
    complex_of_integer_vector (m • u) = (m : ℂ) • complex_of_integer_vector u := by
  ext j; simp [complex_of_integer_vector]

private lemma complex_of_integer_vector_dot_product (u v : Fin g → ℤ) :
    complex_of_integer_vector u ⬝ᵥ complex_of_integer_vector v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [complex_of_integer_vector, dotProduct]

private lemma grid_point_eq_inv_smul {M : ℕ} (a : Fin g → Fin M) :
    grid_point M a = (M : ℂ)⁻¹ • complex_of_integer_vector (lift_fin_vector a) := by
  ext j; simp [grid_point, complex_of_integer_vector, lift_fin_vector, div_eq_inv_mul]

private lemma exp_add_int_mul_two_pi_i_1 (x : ℂ) (k : ℤ) : exp (x + k * (2 * Real.pi * I)) = exp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def theta_derivative_coordinate_1 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g)
    (c : Der_100 g M) (w : Fin g → ℂ) : ℂ :=
  fderiv ℂ (fun x => the_102 M τ x c) w (Pi.single k 1)

private def derivation_matrix_entry (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g)
    (b c : Der_100 g M) (w : Fin g → ℂ) : ℂ :=
  the_102 M τ w b * theta_derivative_coordinate_1 M τ k c w - the_102 M τ w c * theta_derivative_coordinate_1 M τ k b w

private lemma theta_period_lattice {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : Der_100 g M) (q : Fin g → ℤ) (w : Fin g → ℂ) :
    the_102 M τ (w + complex_of_integer_vector ((M : ℤ) • q)) c = the_102 M τ w c := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [theta_value_eq_phase, theta_value_eq_phase, theta_phase_add_integer]
  refine (congrArg (· * _) ?_).trans (one_mul _)
  rw [← Complex.exp_int_mul_two_pi_mul_I (lift_fin_vector c.1 ⬝ᵥ q)]
  congr 1
  rw [grid_point_eq_inv_smul, complex_integer_vector_smul, smul_dotProduct, dotProduct_smul, complex_of_integer_vector_dot_product]
  simp only [smul_eq_mul, Int.cast_natCast]
  field_simp

private lemma theta_lattice_shift_formula {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (c : Der_100 g M) (p : Fin g → ℤ) (w : Fin g → ℂ) :
    the_102 M τ (w + τ *ᵥ complex_of_integer_vector ((M : ℤ) • p)) c =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (complex_of_integer_vector p ⬝ᵥ τ *ᵥ complex_of_integer_vector p)) +
        ((-(2 * Real.pi * I * M)) • complex_of_integer_vector p) ⬝ᵥ w) * the_102 M τ w c := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [theta_value_eq_phase, theta_value_eq_phase,
    theta_phase_add_period hτ]
  congr 1
  rw [← exp_add_int_mul_two_pi_i_1 _ (p ⬝ᵥ lift_fin_vector c.2)]
  congr 1
  rw [grid_point_eq_inv_smul, complex_integer_vector_smul]
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_add, smul_eq_mul,
    Int.cast_natCast, complex_of_integer_vector_dot_product]
  field_simp
  ring

private lemma derivative_of_quasiperiodic_translate {F : (Fin g → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (v μ : Fin g → ℂ) (κ : ℂ) (h : ∀ w, F (w + v) = exp (κ + μ ⬝ᵥ w) * F w) (w e : Fin g → ℂ) :
    fderiv ℂ F (w + v) e = exp (κ + μ ⬝ᵥ w) * (fderiv ℂ F w e + (μ ⬝ᵥ e) * F w) := by
  have h_loc_24996 : (fun x => F (x + v)) = fun x => exp (κ + μ ⬝ᵥ x) * F x := funext h
  have h1 := fderiv_comp_add_right (𝕜 := ℂ) (f := F) (x := w) v
  rw [h_loc_24996] at h1
  rw [← h1]
  set L : (Fin g → ℂ) →L[ℂ] ℂ := ∑ j, μ j • ContinuousLinearMap.proj j with h_loc_21268
  have hL : ∀ x, L x = μ ⬝ᵥ x := fun x => by
    simp [h_loc_21268, dotProduct]
  have coefficient_linear_map_3 : HasFDerivAt (fun x => κ + μ ⬝ᵥ x) L w := by
    have h_loc_9861 : (fun x => κ + μ ⬝ᵥ x) = fun x => κ + L x := funext fun x => by rw [hL]
    rw [h_loc_9861]
    exact (L.hasFDerivAt).const_add κ
  have hd := coefficient_linear_map_3.cexp.mul (hF w).hasFDerivAt
  rw [show (fun x => exp (κ + μ ⬝ᵥ x) * F x) = (fun x => exp (κ + μ ⬝ᵥ x)) * F from rfl, hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hL]
  ring

private lemma differentiable_theta_value_of_siegel {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (c : Der_100 g M) : Differentiable ℂ fun w => the_102 M τ w c :=
  differentiableOn_univ.mp (matrix_function_bound_holds g M τ hτ c).differentiableOn

private lemma differentiable_theta_coordinate {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (k : Fin g) (c : Der_100 g M) :
    Differentiable ℂ (theta_derivative_coordinate_1 M τ k c) := by
  have h := differentiableOn_univ.mp ((matrix_function_bound_holds g M τ hτ c).fderiv).differentiableOn
  exact h.clm_apply (differentiable_const _)

private lemma theta_auxiliary_integer_period {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (k : Fin g) (b c : Der_100 g M) (q : Fin g → ℤ) (w : Fin g → ℂ) :
    derivation_matrix_entry M τ k b c (w + complex_of_integer_vector ((M : ℤ) • q)) = derivation_matrix_entry M τ k b c w := by
  have shear_error_le_max : ∀ d : Der_100 g M,
      theta_derivative_coordinate_1 M τ k d (w + complex_of_integer_vector ((M : ℤ) • q)) = theta_derivative_coordinate_1 M τ k d w := by
    intro d
    unfold theta_derivative_coordinate_1
    rw [← fderiv_comp_add_right]
    simp only [theta_period_lattice]
  unfold derivation_matrix_entry
  rw [shear_error_le_max, shear_error_le_max, theta_period_lattice, theta_period_lattice]

private lemma theta_auxiliary_quasiperiod {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (k : Fin g) (b c : Der_100 g M) (p : Fin g → ℤ) (w : Fin g → ℂ) :
    derivation_matrix_entry M τ k b c (w + τ *ᵥ complex_of_integer_vector ((M : ℤ) • p)) =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (complex_of_integer_vector p ⬝ᵥ τ *ᵥ complex_of_integer_vector p)) +
        ((-(2 * Real.pi * I * M)) • complex_of_integer_vector p) ⬝ᵥ w) ^ 2 * derivation_matrix_entry M τ k b c w := by
  have shear_error_le_max : ∀ d : Der_100 g M, theta_derivative_coordinate_1 M τ k d (w + τ *ᵥ complex_of_integer_vector ((M : ℤ) • p)) =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (complex_of_integer_vector p ⬝ᵥ τ *ᵥ complex_of_integer_vector p)) +
        ((-(2 * Real.pi * I * M)) • complex_of_integer_vector p) ⬝ᵥ w) * (theta_derivative_coordinate_1 M τ k d w +
          (((-(2 * Real.pi * I * M)) • complex_of_integer_vector p) ⬝ᵥ Pi.single k 1) * the_102 M τ w d) :=
    fun d => derivative_of_quasiperiodic_translate (differentiable_theta_value_of_siegel hτ d) _ _ _
      (fun x => theta_lattice_shift_formula hτ.1 d p x) w _
  unfold derivation_matrix_entry
  rw [shear_error_le_max, shear_error_le_max, theta_lattice_shift_formula hτ.1, theta_lattice_shift_formula hτ.1]
  ring

private lemma theta_transformation_law_scaled_auxiliary {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (k : Fin g) (b c : Der_100 g M) :
    theta_transformation_law_2 (M ^ 2 + M ^ 2) τ fun z => derivation_matrix_entry M τ k b c ((M : ℂ) • z) := by
  have hW : Differentiable ℂ fun w => derivation_matrix_entry M τ k b c w := by
    simp only [derivation_matrix_entry]
    exact ((differentiable_theta_value_of_siegel hτ b).mul (differentiable_theta_coordinate hτ k c)).sub
      ((differentiable_theta_value_of_siegel hτ c).mul (differentiable_theta_coordinate hτ k b))
  have hs : Differentiable ℂ fun z : Fin g → ℂ => (M : ℂ) • z := by fun_prop
  refine ⟨hW.comp hs, fun m z => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [smul_add, show (M : ℂ) • complex_of_integer_vector m = complex_of_integer_vector ((M : ℤ) • m) by
      rw [complex_integer_vector_smul, Int.cast_natCast], theta_auxiliary_integer_period]
  · beta_reduce
    rw [smul_add, show (M : ℂ) • (τ *ᵥ complex_of_integer_vector m) = τ *ᵥ complex_of_integer_vector ((M : ℤ) • m) by
      rw [complex_integer_vector_smul, Int.cast_natCast, mulVec_smul], theta_auxiliary_quasiperiod hτ, sq,
      ← Complex.exp_add]
    congr 2
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    push_cast
    ring

private lemma exists_polynomial_theta_ratio_representation {M : ℕ} [NeZero M]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (b : Der_100 g M)
    {F : (Fin g → ℂ) → ℂ} (hF : F ∈ intermediate_field_span (M ^ 2) (M ^ 2) τ) :
    ∃ P : MvPolynomial (Der_100 g M) ℂ, ∀ z, the_102 M τ ((M : ℂ) • z) b ≠ 0 →
      F z = the_102 M τ ((M : ℂ) • z) b ^ 2 * eval (fun a =>
        the_102 M τ ((M : ℂ) • z) a / the_102 M τ ((M : ℂ) • z) b) P := by
  have coefficient_linear_map_3 : ∀ f ∈ Submodule.span ℂ
      (Set.range fun c : Der_100 g M => fun z => the_102 M τ ((M : ℂ) • z) c),
      ∃ P : MvPolynomial (Der_100 g M) ℂ, ∀ z, the_102 M τ ((M : ℂ) • z) b ≠ 0 →
        f z = the_102 M τ ((M : ℂ) • z) b * eval (fun a =>
          the_102 M τ ((M : ℂ) • z) a / the_102 M τ ((M : ℂ) • z) b) P := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨X a, fun z hz => by simp [mul_div_cancel₀ _ hz]⟩
    | zero => exact ⟨0, fun z _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx
      obtain ⟨Q, hQ⟩ := hy
      exact ⟨P + Q, fun z hz => by simp [hP z hz, hQ z hz, mul_add]⟩
    | smul s x _ hx =>
      obtain ⟨P, hP⟩ := hx
      exact ⟨C s * P, fun z hz => by simp [hP z hz]; ring⟩
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, h, hf, hh, rfl⟩ := hx
    obtain ⟨P, hP⟩ := coefficient_linear_map_3 f (theta_mem_span hτ hf)
    obtain ⟨Q, hQ⟩ := coefficient_linear_map_3 h (theta_mem_span hτ hh)
    exact ⟨P * Q, fun z hz => by simp [hP z hz, hQ z hz]; ring⟩
  | zero => exact ⟨0, fun z _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P + Q, fun z hz => by simp [hP z hz, hQ z hz, mul_add]⟩
  | smul s x _ hx =>
    obtain ⟨P, hP⟩ := hx
    exact ⟨C s * P, fun z hz => by simp [hP z hz]; ring⟩

private lemma derivative_quotient_apply {c d : (Fin g → ℂ) → ℂ} {w : Fin g → ℂ}
    (hc : DifferentiableAt ℂ c w) (hd : DifferentiableAt ℂ d w) (hw : d w ≠ 0) (e : Fin g → ℂ) :
    fderiv ℂ (fun x => c x / d x) w e =
      (d w * fderiv ℂ c w e - c w * fderiv ℂ d w e) / d w ^ 2 := by
  have hinv := (hasDerivAt_inv hw).comp_hasFDerivAt w hd.hasFDerivAt
  have key : HasFDerivAt (fun x => c x / d x)
      (c w • ((-(d w ^ 2)⁻¹) • fderiv ℂ d w) + (d w)⁻¹ • fderiv ℂ c w) w := by
    refine (hc.hasFDerivAt.mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp [div_eq_mul_inv]
  rw [key.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem theta_polynomial_relation : theta_ratio_derivative_polynomial := by
  intro g
  obtain ⟨N₀, hN₀⟩ := polynomial_family_bound_holds_2 g
  refine ⟨max N₀ 1, by omega, fun M hM hdvd τ hτ b c k => ?_⟩
  have : NeZero M := ⟨hM.ne'⟩
  have h_loc_10337 : (M : ℂ) ≠ 0 := NeZero.ne _
  have hle : N₀ ≤ M ^ 2 := by
    have h1 := Nat.le_of_dvd hM hdvd
    have h2 : M ≤ M ^ 2 := Nat.le_self_pow two_ne_zero M
    omega
  obtain ⟨P, hP⟩ := exists_polynomial_theta_ratio_representation hτ b
    (hN₀ (M ^ 2) (M ^ 2) hle hle τ hτ _ (theta_transformation_law_scaled_auxiliary hτ k b c))
  refine ⟨P, fun w hw => ?_⟩
  have hw' : (M : ℂ) • ((M : ℂ)⁻¹ • w) = w := by
    rw [smul_smul, mul_inv_cancel₀ h_loc_10337, one_smul]
  have h := hP ((M : ℂ)⁻¹ • w) (by rwa [hw'])
  simp only [hw'] at h
  rw [derivative_quotient_apply ((differentiable_theta_value_of_siegel hτ c) w)
    ((differentiable_theta_value_of_siegel hτ b) w) hw]
  have hW : the_102 M τ w b * fderiv ℂ (fun x => the_102 M τ x c) w (Pi.single k 1) -
      the_102 M τ w c * fderiv ℂ (fun x => the_102 M τ x b) w (Pi.single k 1) =
        derivation_matrix_entry M τ k b c w := rfl
  rw [hW, h]
  field_simp

end w_arith.AbelianHeights_1
