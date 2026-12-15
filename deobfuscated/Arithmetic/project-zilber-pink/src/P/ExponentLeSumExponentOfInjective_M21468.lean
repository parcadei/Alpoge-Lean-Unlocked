module
public import P.ThetaExponentialSummand_M65904

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.MatrixIndependence

open Matrix Complex

variable {g : ℕ}

def matrix_norm_constant (g : ℕ) : ℝ :=
  ∑' m : Fin g → ℤ, ∏ j, Real.exp (-|(m j : ℝ)|)

def unimodular_lift_bound_2 (g : ℕ) (c : ℝ) : ℕ :=
  ⌈(6 * g + 4) / c ^ 2 + (6 * matrix_norm_constant g + 1) / c ^ 4⌉₊ + 1

private lemma norm_theta_term_3 (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) (z : Fin g → ℂ) :
    ‖theta_exponential_summand τ u z‖ = Real.exp (-Real.pi * (u ⬝ᵥ τ.map Complex.im *ᵥ u) -
      2 * Real.pi * (u ⬝ᵥ fun j => (z j).im)) := by
  rw [theta_exponential_summand, Complex.norm_exp]
  congr 1
  simp [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, mul_re, mul_im]
  ring

private lemma symmetric_quadratic_add {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Yᵀ = Y) (u w : Fin g → ℝ) :
    (u + w) ⬝ᵥ Y *ᵥ (u + w) = u ⬝ᵥ Y *ᵥ u + 2 * (w ⬝ᵥ Y *ᵥ u) + w ⬝ᵥ Y *ᵥ w := by
  have h : u ⬝ᵥ Y *ᵥ w = w ⬝ᵥ Y *ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hY, dotProduct_comm]
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [h]
  ring

private lemma abs_int_cast_le_sq (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  nlinarith [sq_abs (m : ℝ)]

private lemma shifted_lattice_quadratic_lower_bound {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h_loc_10644 : period_matrix_bound_2 c τ) {M : ℝ} (hM : 0 < M) (hcM : 3 * g ≤ c ^ 2 * M ^ 2)
    (m : Fin g → ℤ) (ρ : Fin g → ℝ) (hρ : ∀ j, |ρ j| ≤ 3 / (2 * M)) :
    (c ^ 2 * M ^ 2 - 3 * g) * ∑ j, |(m j : ℝ)| ≤
      M ^ 2 * ((fun j => (m j : ℝ)) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (m j : ℝ)) +
        2 * M * ((fun j => (m j : ℝ)) ⬝ᵥ τ.map Complex.im *ᵥ ρ) := by
  set bifiltration_and_deriv_compatibility_of_over : Fin g → ℝ := fun j => (m j : ℝ) with h_loc_16964
  have h1 := h_loc_10644.2.2.1 bifiltration_and_deriv_compatibility_of_over
  have h_le_197 : ∀ i j, |(τ i j).im| ≤ (τ i i).im / c := fun i j => by
    rw [le_div_iff₀ hc, mul_comm]
    exact (h_loc_10644.2.1 i j).trans (min_le_left _ _)
  have height_bihomogeneous_le : ∀ i, |∑ j, (τ i j).im * ρ j| ≤ g * ((τ i i).im / c) * (3 / (2 * M)) := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |(τ i j).im * ρ j| ≤ ∑ _j : Fin g, (τ i i).im / c * (3 / (2 * M)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (h_le_197 i j) (hρ j) (abs_nonneg _)
            (div_nonneg ((hc.le.trans (h_loc_10644.1 i))) hc.le)
      _ = g * ((τ i i).im / c) * (3 / (2 * M)) := by simp [mul_assoc]
  have h2 : -(∑ i, |bifiltration_and_deriv_compatibility_of_over i| * (3 * g * (τ i i).im / c)) ≤ 2 * M * (bifiltration_and_deriv_compatibility_of_over ⬝ᵥ τ.map Complex.im *ᵥ ρ) := by
    have he : bifiltration_and_deriv_compatibility_of_over ⬝ᵥ τ.map Complex.im *ᵥ ρ = ∑ i, bifiltration_and_deriv_compatibility_of_over i * ∑ j, (τ i j).im * ρ j := by
      simp [dotProduct, mulVec]
    have hb : |bifiltration_and_deriv_compatibility_of_over ⬝ᵥ τ.map Complex.im *ᵥ ρ| ≤
        ∑ i, |bifiltration_and_deriv_compatibility_of_over i| * (g * ((τ i i).im / c) * (3 / (2 * M))) := by
      rw [he]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (height_bihomogeneous_le i) (abs_nonneg _)
    have hb2 : 2 * M * (∑ i, |bifiltration_and_deriv_compatibility_of_over i| * (g * ((τ i i).im / c) * (3 / (2 * M)))) =
        ∑ i, |bifiltration_and_deriv_compatibility_of_over i| * (3 * g * (τ i i).im / c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    have := neg_abs_le (bifiltration_and_deriv_compatibility_of_over ⬝ᵥ τ.map Complex.im *ᵥ ρ)
    nlinarith
  have h3 : ∀ i, (c ^ 2 * M ^ 2 - 3 * g) * |bifiltration_and_deriv_compatibility_of_over i| ≤
      M ^ 2 * (c * ((τ i i).im * bifiltration_and_deriv_compatibility_of_over i ^ 2)) - |bifiltration_and_deriv_compatibility_of_over i| * (3 * g * (τ i i).im / c) := by
    intro i
    have ha := abs_int_cast_le_sq (m i)
    have hy : c ≤ (τ i i).im := h_loc_10644.1 i
    have hy0 : 0 < (τ i i).im := hc.trans_le hy
    set a := |bifiltration_and_deriv_compatibility_of_over i|
    set y := (τ i i).im
    have hsq : bifiltration_and_deriv_compatibility_of_over i ^ 2 = a ^ 2 := (sq_abs _).symm
    rw [hsq]
    have ha0 : 0 ≤ a := abs_nonneg _
    have polynomial_differentiation : a ≤ a ^ 2 := by rw [← hsq]; exact ha
    have key : c * ((c ^ 2 * M ^ 2 - 3 * g) * a) ≤
        c * (M ^ 2 * (c * (y * a ^ 2)) - a * (3 * g * y / c)) := by
      have e : c * (M ^ 2 * (c * (y * a ^ 2)) - a * (3 * g * y / c)) =
          M ^ 2 * c ^ 2 * y * a ^ 2 - 3 * g * y * a := by
        field_simp
      rw [e]
      have t1 : M ^ 2 * c ^ 2 * y * a ≤ M ^ 2 * c ^ 2 * y * a ^ 2 :=
        mul_le_mul_of_nonneg_left polynomial_differentiation (by positivity)
      have t2 : c * ((c ^ 2 * M ^ 2 - 3 * g) * a) ≤ y * ((c ^ 2 * M ^ 2 - 3 * g) * a) :=
        mul_le_mul_of_nonneg_right hy (mul_nonneg (by linarith) ha0)
      nlinarith
    exact le_of_mul_le_mul_left key hc
  calc (c ^ 2 * M ^ 2 - 3 * g) * ∑ j, |(m j : ℝ)| = ∑ i, (c ^ 2 * M ^ 2 - 3 * g) * |bifiltration_and_deriv_compatibility_of_over i| := by
        rw [Finset.mul_sum]
    _ ≤ ∑ i, (M ^ 2 * (c * ((τ i i).im * bifiltration_and_deriv_compatibility_of_over i ^ 2)) - |bifiltration_and_deriv_compatibility_of_over i| * (3 * g * (τ i i).im / c)) :=
        Finset.sum_le_sum fun i _ => h3 i
    _ = M ^ 2 * (c * ∑ i, (τ i i).im * bifiltration_and_deriv_compatibility_of_over i ^ 2) - ∑ i, |bifiltration_and_deriv_compatibility_of_over i| * (3 * g * (τ i i).im / c) := by
        simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg M)]


private lemma summable_exp_neg_sum_abs : ∀ g : ℕ,
    Summable fun m : Fin g → ℤ => ∏ j, Real.exp (-|(m j : ℝ)|)
  | 0 => Summable.of_finite
  | g + 1 => by
    have hs : Summable fun n : ℤ => Real.exp (-|(n : ℝ)|) := by
      refine Summable.of_nat_of_neg ?_ ?_
      · simpa using Real.summable_exp_neg_nat
      · simpa using Real.summable_exp_neg_nat
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    refine (hs.mul_of_nonneg (summable_exp_neg_sum_abs g) (fun n => (Real.exp_pos _).le)
      fun n => Finset.prod_nonneg fun j _ => (Real.exp_pos _).le).congr fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

private lemma exponential_constant_nonneg (g : ℕ) : 0 ≤ matrix_norm_constant g :=
  tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le

private lemma modular_lift_bound_spec {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : unimodular_lift_bound_2 g c ≤ M) :
    1 ≤ (M : ℝ) ∧ 6 * g + 4 ≤ c ^ 2 * (M : ℝ) ^ 2 ∧
      6 * matrix_norm_constant g + 1 ≤ c ^ 4 * (M : ℝ) ^ 2 := by
  set X := (6 * (g : ℝ) + 4) / c ^ 2 + (6 * matrix_norm_constant g + 1) / c ^ 4
  have h1 : (0 : ℝ) ≤ (6 * g + 4) / c ^ 2 := by positivity
  have h2 : (0 : ℝ) ≤ (6 * matrix_norm_constant g + 1) / c ^ 4 :=
    div_nonneg (by linarith [exponential_constant_nonneg g]) (by positivity)
  have hX : X + 1 ≤ (M : ℝ) := by
    have := Nat.le_ceil X
    have hM' : ((⌈X⌉₊ + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
    push_cast at hM'
    linarith
  have hM1 : 1 ≤ (M : ℝ) := by linarith
  have h_loc_10984 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  refine ⟨hM1, ?_, ?_⟩
  · have : (6 * g + 4) / c ^ 2 ≤ (M : ℝ) ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  · have : (6 * matrix_norm_constant g + 1) / c ^ 4 ≤ (M : ℝ) ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith

private lemma exponential_tail_lt_one {c M C : ℝ} (hM : 1 ≤ M) (h1 : 6 * g + 4 ≤ c ^ 2 * M ^ 2)
    (h2 : 6 * C + 1 ≤ c ^ 4 * M ^ 2) :
    (1 + 2 * M ^ 2) * Real.exp (2 - Real.pi * (c ^ 2 * M ^ 2 - 3 * g)) * C < 1 := by
  set t := Real.pi * (c ^ 2 * M ^ 2 - 3 * g) - 2 with ht
  have hpi := Real.pi_gt_three
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hpos : 0 ≤ c ^ 2 * M ^ 2 - 3 * g := by linarith
  have hmul : 3 * (c ^ 2 * M ^ 2 - 3 * g) ≤ Real.pi * (c ^ 2 * M ^ 2 - 3 * g) :=
    mul_le_mul_of_nonneg_right hpi.le hpos
  have htc : c ^ 2 * M ^ 2 ≤ t := by linarith
  have exc_101 : 0 ≤ t := le_trans (by positivity) htc
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := Real.quadratic_le_exp_of_nonneg exc_101
  have hsq : (c ^ 2 * M ^ 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) htc 2
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hlo_102 : (1 + 2 * M ^ 2) * C < Real.exp t := by
    have e1 : (c ^ 2 * M ^ 2) ^ 2 = M ^ 2 * (c ^ 4 * M ^ 2) := by ring
    have e2 : M ^ 2 * (6 * C + 1) ≤ M ^ 2 * (c ^ 4 * M ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have he : Real.exp (2 - Real.pi * (c ^ 2 * M ^ 2 - 3 * g)) = (Real.exp t)⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    rw [ht]
    ring
  rw [he, mul_right_comm, ← div_eq_mul_inv, div_lt_one (Real.exp_pos t)]
  exact hlo_102


private lemma scaled_lattice_vector_add_sq_smul {M : ℕ} (hM : 0 < M) (r m : Fin g → ℤ) :
    scaled_lattice_vector M (r + ((M : ℤ) ^ 2) • m) = scaled_lattice_vector M r + fun j => (M : ℝ) * (m j : ℝ) := by
  funext j
  have : (M : ℝ) ≠ 0 := by positivity
  simp only [scaled_lattice_vector, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

private lemma linear_phase_add_integer (l : Option (Fin g) → ℂ) (u w : Fin g → ℝ) :
    affine_complex_value l (u + w) =
      affine_complex_value l u + 2 * Real.pi * I * ∑ j, l (some j) * (w j : ℂ) := by
  simp only [affine_complex_value, Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
  ring

private lemma norm_theta_summand_add {τ : Matrix (Fin g) (Fin g) ℂ}
    (hY : (τ.map Complex.im)ᵀ = τ.map Complex.im) (u w : Fin g → ℝ) (z : Fin g → ℂ) :
    ‖theta_exponential_summand τ (u + w) z‖ = ‖theta_exponential_summand τ u z‖ * Real.exp (-Real.pi *
      (w ⬝ᵥ τ.map Complex.im *ᵥ w + 2 * (w ⬝ᵥ (τ.map Complex.im *ᵥ u + fun j => (z j).im)))) := by
  rw [norm_theta_term_3, norm_theta_term_3, ← Real.exp_add, symmetric_quadratic_add hY]
  congr 1
  simp only [add_dotProduct, dotProduct_add]
  ring

private lemma exponent_le_sum_exponent_of_injective {B D t : ℝ} (hB : 0 ≤ B) (hD : 2 ≤ D) (ht : 0 ≤ t) :
    (1 + 2 * B * t) * Real.exp (-(D * t)) ≤ (1 + 2 * B) * Real.exp (-t) := by
  have h1 : 1 + 2 * B * t ≤ (1 + 2 * B) * Real.exp t := by
    have := Real.add_one_le_exp t
    nlinarith
  have h2 : Real.exp (-(D * t)) ≤ Real.exp (-(2 * t)) := Real.exp_le_exp.mpr (by nlinarith)
  calc (1 + 2 * B * t) * Real.exp (-(D * t)) ≤ ((1 + 2 * B) * Real.exp t) * Real.exp (-(2 * t)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = (1 + 2 * B) * Real.exp (-t) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

private lemma linear_mul_exp_decay_le {B D t : ℝ} (hB : 0 ≤ B) (hD : 2 ≤ D) (ht : 1 ≤ t) :
    (1 + 2 * B * t) * Real.exp (-(D * t)) ≤ (1 + 2 * B) * Real.exp (2 - D) * Real.exp (-t) := by
  have h1 : 1 + 2 * B * t ≤ (1 + 2 * B) * Real.exp (t - 1) := by
    have := Real.add_one_le_exp (t - 1)
    nlinarith
  have h2 : t - 1 + -(D * t) ≤ 2 - D + -t := by nlinarith
  calc (1 + 2 * B * t) * Real.exp (-(D * t)) ≤
        ((1 + 2 * B) * Real.exp (t - 1)) * Real.exp (-(D * t)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (1 + 2 * B) * Real.exp (t - 1 + -(D * t)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ (1 + 2 * B) * Real.exp (2 - D + -t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity)
    _ = (1 + 2 * B) * Real.exp (2 - D) * Real.exp (-t) := by rw [Real.exp_add, mul_assoc]

private lemma prod_exp_neg_abs (m : Fin g → ℤ) :
    ∏ j, Real.exp (-|(m j : ℝ)|) = Real.exp (-∑ j, |(m j : ℝ)|) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]

private lemma exists_class_representative_norm_le_1 {c : ℝ} (hc : 0 < c) {M : ℕ} (first_period_eq : 0 < M)
    (hcM : 6 * g + 4 ≤ c ^ 2 * (M : ℝ) ^ 2) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (h_loc_10644 : period_matrix_bound_2 c τ) (z : Fin g → ℂ) (l : Option (Fin g) → ℂ) {x : Fin g → ℝ}
    (hx : τ.map Complex.im *ᵥ x = fun j => (z j).im) (r : Fin g → ℤ)
    (hr : ∀ j, |scaled_lattice_vector M r j + x j| ≤ 3 / (2 * M)) {A : ℝ}
    (hA : ‖affine_complex_value l (scaled_lattice_vector M r)‖ ≤ A) (hl : ∀ j, ‖l (some j)‖ ≤ M * A / Real.pi)
    (h : ∑' m, theta_series_term_of_lattice_vector M τ z l (r + ((M : ℤ) ^ 2) • m) = 0) :
    ‖affine_complex_value l (scaled_lattice_vector M r)‖ ≤ (1 + 2 * (M : ℝ) ^ 2) *
      Real.exp (2 - Real.pi * (c ^ 2 * (M : ℝ) ^ 2 - 3 * g)) * matrix_norm_constant g * A := by
  have h_mem_1290 : (τ.map Complex.im)ᵀ = τ.map Complex.im := by
    rw [← Matrix.transpose_map, hτ.1.eq]
  set u := scaled_lattice_vector M r with hu
  set E := theta_exponential_summand τ u z with hE
  set D := Real.pi * (c ^ 2 * (M : ℝ) ^ 2 - 3 * g) with h_arg_1973
  have hMr : (0 : ℝ) < M := by exact_mod_cast first_period_eq
  have h_ne_zero_861 : 0 ≤ A := (norm_nonneg _).trans hA
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hD : 2 ≤ D := by
    have h4 : (4 : ℝ) ≤ c ^ 2 * (M : ℝ) ^ 2 - 3 * g := by linarith
    nlinarith [Real.pi_gt_three]
  have hbound : ∀ m : Fin g → ℤ, ‖theta_series_term_of_lattice_vector M τ z l (r + ((M : ℤ) ^ 2) • m)‖ ≤
      A * ‖E‖ * ((1 + 2 * (M : ℝ) ^ 2 * ∑ j, |(m j : ℝ)|) *
        Real.exp (-(D * ∑ j, |(m j : ℝ)|))) := by
    intro m
    set t := ∑ j, |(m j : ℝ)| with h_arg_10601
    rw [theta_series_term_of_lattice_vector, scaled_lattice_vector_add_sq_smul first_period_eq, norm_mul]
    have hc1 : ‖affine_complex_value l (u + fun j => (M : ℝ) * m j)‖ ≤ A * (1 + 2 * M ^ 2 * t) := by
      rw [linear_phase_add_integer]
      refine (norm_add_le _ _).trans ?_
      have h_loc_10413 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
        simp [abs_of_pos Real.pi_pos]
      have hs : ‖∑ j, l (some j) * (((M : ℝ) * m j : ℝ) : ℂ)‖ ≤
          ∑ j, (M * A / Real.pi * M) * |(m j : ℝ)| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hMr, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hl j) hMr.le)
          (abs_nonneg _)
      rw [← Finset.mul_sum] at hs
      rw [norm_mul, h_loc_10413]
      have e : 2 * Real.pi * (M * A / Real.pi * M * t) = A * (2 * M ^ 2 * t) := by
        field_simp
      nlinarith [Real.pi_pos]
    have hle_121 : ‖theta_exponential_summand τ (u + fun j => (M : ℝ) * m j) z‖ ≤ ‖E‖ * Real.exp (-(D * t)) := by
      rw [norm_theta_summand_add h_mem_1290]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hw : (fun j => (M : ℝ) * (m j : ℝ)) = (M : ℝ) • fun j => (m j : ℝ) := by
        funext j
        simp
      have hρ : τ.map Complex.im *ᵥ u + (fun j => (z j).im) = τ.map Complex.im *ᵥ (u + x) := by
        rw [mulVec_add, hx]
      rw [hρ, hw]
      have hq := shifted_lattice_quadratic_lower_bound hc h_loc_10644 hMr (by linarith) m (u + x) fun j => hr j
      have hq' := mul_le_mul_of_nonneg_left hq Real.pi_pos.le
      simp only [smul_dotProduct, dotProduct_smul, mulVec_smul, smul_eq_mul]
      rw [h_arg_1973]
      nlinarith
    calc ‖affine_complex_value l (u + fun j => (M : ℝ) * m j)‖ *
          ‖theta_exponential_summand τ (u + fun j => (M : ℝ) * m j) z‖ ≤
          (A * (1 + 2 * M ^ 2 * t)) * (‖E‖ * Real.exp (-(D * t))) :=
          mul_le_mul hc1 hle_121 (norm_nonneg _) (by positivity)
      _ = A * ‖E‖ * ((1 + 2 * (M : ℝ) ^ 2 * t) * Real.exp (-(D * t))) := by ring
  have hK : 0 ≤ A * ‖E‖ := mul_nonneg h_ne_zero_861 (norm_nonneg _)
  have hsum : Summable fun m : Fin g → ℤ => theta_series_term_of_lattice_vector M τ z l (r + ((M : ℤ) ^ 2) • m) := by
    refine Summable.of_norm_bounded ((summable_exp_neg_sum_abs g).mul_left (A * ‖E‖ * (1 + 2 * M ^ 2)))
      fun m => (hbound m).trans ?_
    rw [prod_exp_neg_abs, mul_assoc (A * ‖E‖)]
    exact mul_le_mul_of_nonneg_left
      (exponent_le_sum_exponent_of_injective (B := (M : ℝ) ^ 2) (by positivity) hD
        (Finset.sum_nonneg fun j _ => abs_nonneg _)) hK
  have hsplit := hsum.tsum_eq_add_tsum_ite 0
  rw [h] at hsplit
  have h0 : theta_series_term_of_lattice_vector M τ z l (r + ((M : ℤ) ^ 2) • 0) = affine_complex_value l u * E := by
    simp [theta_series_term_of_lattice_vector, hu, hE]
  rw [h0] at hsplit
  have hlead : ‖affine_complex_value l u * E‖ ≤
      A * ‖E‖ * ((1 + 2 * (M : ℝ) ^ 2) * Real.exp (2 - D)) * matrix_norm_constant g := by
    have heq : affine_complex_value l u * E = -∑' m, if m = 0 then 0 else
        theta_series_term_of_lattice_vector M τ z l (r + ((M : ℤ) ^ 2) • m) := by
      linear_combination -hsplit
    rw [heq, norm_neg]
    refine tsum_of_norm_bounded ((summable_exp_neg_sum_abs g).hasSum.mul_left
      (A * ‖E‖ * ((1 + 2 * (M : ℝ) ^ 2) * Real.exp (2 - D)))) fun m => ?_
    split_ifs with hm
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg hK (by positivity))
        (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le)
    · refine (hbound m).trans ?_
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hm
      have val_151 : (1 : ℝ) ≤ |(m k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hk
      have mem_base_of_mem_dvr_localizations : 1 ≤ ∑ j, |(m j : ℝ)| :=
        val_151.trans (Finset.single_le_sum (fun j _ => abs_nonneg ((m j : ℝ))) (Finset.mem_univ k))
      rw [prod_exp_neg_abs, mul_assoc (A * ‖E‖)]
      exact mul_le_mul_of_nonneg_left
        (linear_mul_exp_decay_le (B := (M : ℝ) ^ 2) (by positivity) hD mem_base_of_mem_dvr_localizations) hK
  have hEpos : 0 < ‖E‖ := by
    rw [hE, norm_theta_term_3]
    exact Real.exp_pos _
  rw [norm_mul] at hlead
  have hfin : ‖affine_complex_value l u‖ * ‖E‖ ≤
      ((1 + 2 * (M : ℝ) ^ 2) * Real.exp (2 - D) * matrix_norm_constant g * A) * ‖E‖ := by
    calc ‖affine_complex_value l u‖ * ‖E‖ ≤
        A * ‖E‖ * ((1 + 2 * (M : ℝ) ^ 2) * Real.exp (2 - D)) * matrix_norm_constant g := hlead
      _ = _ := by ring
  exact le_of_mul_le_mul_right hfin hEpos

theorem theta_residue_sum_vanishing {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : unimodular_lift_bound_2 g c ≤ M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (h_loc_10644 : period_matrix_bound_2 c τ) (z : Fin g → ℂ)
    (l : Option (Fin g) → ℂ)
    (h : ∀ r : Fin g → ℤ, ∑' m, theta_series_term_of_lattice_vector M τ z l (r + ((M : ℤ) ^ 2) • m) = 0) : l = 0 := by
  obtain ⟨hM1, hcM, hcM'⟩ := modular_lift_bound_spec hc hM
  have hMr : (0 : ℝ) < M := by linarith
  have first_period_eq : 0 < M := by exact_mod_cast hMr
  have dif_105 : IsUnit (τ.map Complex.im).det := (hτ.2.det_pos).ne'.isUnit
  set x : Fin g → ℝ := (τ.map Complex.im)⁻¹ *ᵥ fun j => (z j).im with h_arg_1444
  have hx : τ.map Complex.im *ᵥ x = fun j => (z j).im := by
    rw [h_arg_1444, mulVec_mulVec, mul_nonsing_inv _ dif_105, one_mulVec]
  set tendsto_inv_pow_at_top_zero : Fin g → ℤ := fun j => round (-((M : ℝ) * x j)) with hr0
  have h_le_270 : ∀ j, |scaled_lattice_vector M tendsto_inv_pow_at_top_zero j + x j| ≤ 1 / (2 * M) := by
    intro j
    have h_loc_19368 := abs_sub_round (-((M : ℝ) * x j))
    have e : scaled_lattice_vector M tendsto_inv_pow_at_top_zero j + x j =
        -((-((M : ℝ) * x j)) - round (-((M : ℝ) * x j))) / M := by
      simp only [scaled_lattice_vector, hr0]
      field_simp
      ring
    rw [e, abs_div, abs_neg, abs_of_pos hMr, div_le_div_iff₀ hMr (by positivity)]
    nlinarith
  have computability_principle_3 : ∀ o : Option (Fin g), ∀ j,
      |scaled_lattice_vector M (o.elim tendsto_inv_pow_at_top_zero fun k => tendsto_inv_pow_at_top_zero + Pi.single k 1) j + x j| ≤ 3 / (2 * M) := by
    intro o j
    have e2 : 3 / (2 * (M : ℝ)) = 1 / (2 * M) + 1 / M := by
      field_simp
      ring
    cases o with
    | none =>
      refine (h_le_270 j).trans ?_
      rw [e2]
      have : (0 : ℝ) ≤ 1 / M := by positivity
      linarith
    | some k =>
      change |scaled_lattice_vector M (tendsto_inv_pow_at_top_zero + Pi.single k 1) j + x j| ≤ _
      have e : scaled_lattice_vector M (tendsto_inv_pow_at_top_zero + Pi.single k 1) j + x j =
          (scaled_lattice_vector M tendsto_inv_pow_at_top_zero j + x j) + ((Pi.single k (1 : ℤ) : Fin g → ℤ) j : ℝ) / M := by
        simp only [scaled_lattice_vector, Pi.add_apply, Int.cast_add]
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have h1 : |((Pi.single k (1 : ℤ) : Fin g → ℤ) j : ℝ) / M| ≤ 1 / M := by
        rw [abs_div, abs_of_pos hMr]
        gcongr
        by_cases hj : j = k
        · subst hj
          simp
        · simp [hj]
      have := h_le_270 j
      rw [e2]
      linarith
  set α : Option (Fin g) → ℂ :=
    fun o => affine_complex_value l (scaled_lattice_vector M (o.elim tendsto_inv_pow_at_top_zero fun k => tendsto_inv_pow_at_top_zero + Pi.single k 1)) with h_loc_7181
  have h_loc_10337 : (M : ℂ) ≠ 0 := by exact_mod_cast first_period_eq.ne'
  have hI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have h_loc_19048 : ∀ k, α (some k) = α none + 2 * Real.pi * I * l (some k) / M := by
    intro k
    have e : scaled_lattice_vector M (tendsto_inv_pow_at_top_zero + Pi.single k 1) =
        scaled_lattice_vector M tendsto_inv_pow_at_top_zero + fun j => ((Pi.single k (1 : ℤ) : Fin g → ℤ) j : ℝ) / M := by
      funext j
      simp only [scaled_lattice_vector, Pi.add_apply, Int.cast_add]
      ring
    change affine_complex_value l (scaled_lattice_vector M (tendsto_inv_pow_at_top_zero + Pi.single k 1)) =
      affine_complex_value l (scaled_lattice_vector M tendsto_inv_pow_at_top_zero) + _
    rw [e, linear_phase_add_integer, Finset.sum_eq_single k]
    · simp
      ring
    · intro j _ hj
      simp [hj]
    · simp
  set A := Finset.univ.sup' Finset.univ_nonempty fun o => ‖α o‖ with h_arg_14139
  have h_le_835 : ∀ o, ‖α o‖ ≤ A := fun o => Finset.le_sup' (fun o => ‖α o‖) (Finset.mem_univ o)
  have h_ne_zero_861 : 0 ≤ A := (norm_nonneg _).trans (h_le_835 none)
  have h_loc_10252 : ∀ k, ‖l (some k)‖ ≤ M * A / Real.pi := by
    intro k
    have e : l (some k) = (α (some k) - α none) * M / (2 * Real.pi * I) := by
      rw [h_loc_19048 k]
      field_simp
      ring
    have h_loc_10413 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    rw [e, norm_div, norm_mul, Complex.norm_natCast, h_loc_10413]
    have hs : ‖α (some k) - α none‖ ≤ A + A :=
      (norm_sub_le _ _).trans (add_le_add (h_le_835 _) (h_le_835 _))
    calc ‖α (some k) - α none‖ * M / (2 * Real.pi) ≤ (A + A) * M / (2 * Real.pi) := by
          gcongr
      _ = M * A / Real.pi := by
          field_simp
          ring
  have hε := exponential_tail_lt_one hM1 hcM hcM'
  have h_le_2252 : ∀ o, ‖α o‖ ≤ (1 + 2 * (M : ℝ) ^ 2) *
      Real.exp (2 - Real.pi * (c ^ 2 * (M : ℝ) ^ 2 - 3 * g)) * matrix_norm_constant g * A :=
    fun o => exists_class_representative_norm_le_1 hc first_period_eq hcM hτ h_loc_10644 z l hx _ (computability_principle_3 o) (h_le_835 o) h_loc_10252 (h _)
  have h_loc_7099 : A = 0 := by
    obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun o => ‖α o‖
    have h1 := h_le_2252 o
    rw [← ho] at h1
    nlinarith
  have hα0 : ∀ o, α o = 0 := fun o => norm_le_zero_iff.mp (h_loc_7099 ▸ h_le_835 o)
  have hlo_200 : ∀ k, l (some k) = 0 := by
    intro k
    have := h_loc_19048 k
    rw [hα0, hα0, zero_add, eq_comm] at this
    simpa [Real.pi_ne_zero, I_ne_zero, first_period_eq.ne'] using this
  funext o
  cases o with
  | none =>
    have := hα0 none
    simpa [h_loc_7181, affine_complex_value, hlo_200] using this
  | some k => simpa using hlo_200 k

end w_arith.AbelianHeights_1.MatrixIndependence
