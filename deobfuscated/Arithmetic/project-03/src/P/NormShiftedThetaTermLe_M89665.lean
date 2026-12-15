module
public import P.PolynomialRelationCondition_M49949

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.MatrixSummability

open Matrix Complex

def integer_vector_weight_3 {g : ℕ} (n : Fin g → ℤ) : ℝ := ∑ i, ((n i : ℝ)) ^ 2

theorem integer_vector_weight_nonneg_1 {g : ℕ} (n : Fin g → ℤ) : 0 ≤ integer_vector_weight_3 n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem summable_integer_gaussian {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-(a * (n : ℝ) ^ 2)) := by
  have hg : Summable fun n : ℕ => Real.exp (-(a * (n : ℝ))) := by
    have := Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos ha)
    simpa [mul_comm, neg_mul, mul_neg] using this
  have hb : ∀ n : ℕ, Real.exp (-(a * ((n : ℤ) : ℝ) ^ 2)) ≤ Real.exp (-(a * (n : ℝ))) := by
    intro n
    apply Real.exp_le_exp.2
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    push_cast
    nlinarith
  apply Summable.of_nat_of_neg
  · exact hg.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hb
  · refine hg.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
    simpa using hb n

theorem summable_lattice_prod (φ : ℤ → ℝ) (h0 : ∀ n, 0 ≤ φ n) (hφ : Summable φ) :
    ∀ g : ℕ, Summable fun n : Fin g → ℤ => ∏ i, φ (n i)
  | 0 => Summable.of_finite
  | g + 1 => by
    have ih := summable_lattice_prod φ h0 hφ g
    rw [← (Fin.consEquiv (fun _ : Fin (g + 1) => ℤ)).summable_iff]
    have := hφ.mul_of_nonneg ih h0 (fun n => Finset.prod_nonneg fun i _ => h0 _)
    refine this.congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem summable_integer_vector_weight {g : ℕ} (p : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable fun n : Fin g → ℤ => integer_vector_weight_3 n ^ p * Real.exp (-(a * integer_vector_weight_3 n)) := by
  have hs := (summable_lattice_prod _ (fun _ => (Real.exp_pos _).le)
    (summable_integer_gaussian (half_pos ha)) g).mul_left ((p.factorial : ℝ) / (a / 2) ^ p)
  refine hs.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg (integer_vector_weight_nonneg_1 n) _)
    (Real.exp_pos _).le) fun n => ?_
  have hS := integer_vector_weight_nonneg_1 n
  have height_bound_prod : ∏ i, Real.exp (-(a / 2 * ((n i : ℤ) : ℝ) ^ 2)) = Real.exp (-(a / 2 * integer_vector_weight_3 n)) := by
    rw [← Real.exp_sum, integer_vector_weight_3, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [height_bound_prod]
  have hf := Real.pow_div_factorial_le_exp (a / 2 * integer_vector_weight_3 n) (by positivity) p
  have hfp : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  rw [div_le_iff₀ hfp, mul_pow] at hf
  have polynomial_differentiation : 0 < (a / 2) ^ p := by positivity
  have e1 : Real.exp (-(a * integer_vector_weight_3 n)) * Real.exp (a / 2 * integer_vector_weight_3 n) =
      Real.exp (-(a / 2 * integer_vector_weight_3 n)) := by rw [← Real.exp_add]; ring_nf
  rw [div_mul_eq_mul_div, le_div_iff₀ polynomial_differentiation]
  calc integer_vector_weight_3 n ^ p * Real.exp (-(a * integer_vector_weight_3 n)) * (a / 2) ^ p
      = ((a / 2) ^ p * integer_vector_weight_3 n ^ p) * Real.exp (-(a * integer_vector_weight_3 n)) := by ring
    _ ≤ (Real.exp (a / 2 * integer_vector_weight_3 n) * p.factorial) * Real.exp (-(a * integer_vector_weight_3 n)) :=
        mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
    _ = p.factorial * Real.exp (-(a / 2 * integer_vector_weight_3 n)) := by rw [← e1]; ring

variable {g : ℕ}

def complex_lattice_vector_1 (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

def lattice_vector_to_real (n : Fin g → ℤ) : Fin g → ℝ := fun j => (n j : ℝ)

def quadratic_phase (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) : ℂ :=
  cexp (Real.pi * I * (complex_lattice_vector_1 n ⬝ᵥ τ *ᵥ complex_lattice_vector_1 n))

def lattice_phase (M : ℕ) (b : Fin g → Fin M) (n : Fin g → ℤ) : ℂ :=
  cexp (2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M))

def residue_vector_3 {M : ℕ} (hM : 0 < M) : Fin g → Fin M := fun _ => ⟨0, hM⟩

theorem sq_coord_le_weight (n : Fin g → ℤ) (i : Fin g) : ((n i : ℝ)) ^ 2 ≤ integer_vector_weight_3 n :=
  Finset.single_le_sum (f := fun i => ((n i : ℝ)) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem abs_coordinate_mul_le_weight (n : Fin g → ℤ) (i j : Fin g) :
    |(n i : ℝ) * n j| ≤ integer_vector_weight_3 n := by
  have h1 := sq_coord_le_weight n i
  have h2 := sq_coord_le_weight n j
  rw [abs_mul]
  nlinarith [sq_nonneg (|(n i : ℝ)| - |(n j : ℝ)|), sq_abs (n i : ℝ), sq_abs (n j : ℝ)]

theorem im_lattice_quadratic_form (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    (complex_lattice_vector_1 n ⬝ᵥ τ *ᵥ complex_lattice_vector_1 n).im = lattice_vector_to_real n ⬝ᵥ τ.map Complex.im *ᵥ lattice_vector_to_real n := by
  simp [complex_lattice_vector_1, lattice_vector_to_real, dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

theorem quadratic_phase_norm_formula (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    ‖quadratic_phase τ n‖ = Real.exp (-(Real.pi * (lattice_vector_to_real n ⬝ᵥ τ.map Complex.im *ᵥ lattice_vector_to_real n))) := by
  rw [quadratic_phase, Complex.norm_exp, ← im_lattice_quadratic_form]
  congr 1
  simp [Complex.mul_re]

theorem norm_lattice_phase (M : ℕ) (b : Fin g → Fin M) (n : Fin g → ℤ) :
    ‖lattice_phase M b n‖ = 1 := by
  have : 2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M) =
      ((2 * Real.pi * ∑ j, (n j : ℝ) * ((b j : ℕ) / M) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [lattice_phase, this, Complex.norm_exp_ofReal_mul_I]

theorem weight_le_imaginary_quadratic_form {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : period_matrix_bound_2 c τ) (n : Fin g → ℤ) :
    c ^ 2 * integer_vector_weight_3 n ≤ lattice_vector_to_real n ⬝ᵥ τ.map Complex.im *ᵥ lattice_vector_to_real n := by
  have h3 := h.2.2.1 (lattice_vector_to_real n)
  refine le_trans ?_ h3
  rw [integer_vector_weight_3, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := h.1 i
  simp only [lattice_vector_to_real]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (sq_nonneg (n i : ℝ))) hc.le
  linarith [show c ^ 2 * (n i : ℝ) ^ 2 = c * (c * (n i : ℝ) ^ 2) by ring]

theorem theta_zero_characteristic_series {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → Fin M) :
    theta_value_at_level M τ (residue_vector_3 hM, b) = ∑' n, quadratic_phase τ n * lattice_phase M b n := by
  unfold theta_value_at_level the_102
  congr 1
  funext n
  rw [quadratic_phase, lattice_phase, ← Complex.exp_add]
  simp [residue_vector_3, complex_lattice_vector_1, dotProduct]
  rfl

theorem dot_single_mul_vec (v w : Fin g → ℂ) (i j : Fin g) :
    v ⬝ᵥ Matrix.single i j 1 *ᵥ w = v i * w j := by
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and]

theorem quadratic_form_off_diagonal_deformation (τ : Matrix (Fin g) (Fin g) ℂ) (p : upper_triangular_indices g) (t : ℂ)
    (n : Fin g → ℤ) :
    complex_lattice_vector_1 n ⬝ᵥ (τ + t • upper_triangular_basis_matrix p) *ᵥ complex_lattice_vector_1 n =
      complex_lattice_vector_1 n ⬝ᵥ τ *ᵥ complex_lattice_vector_1 n + t * (2 * (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ)) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    upper_triangular_basis_matrix, Matrix.add_mulVec, dotProduct_add, dot_single_mul_vec, dot_single_mul_vec]
  simp only [complex_lattice_vector_1]
  push_cast
  ring

theorem norm_shifted_theta_term_le {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : period_matrix_bound_2 c τ) {M : ℕ} (b : Fin g → Fin M) (n : Fin g → ℤ) :
    ‖quadratic_phase τ n * lattice_phase M b n‖ ≤ Real.exp (-(Real.pi * c ^ 2 * integer_vector_weight_3 n)) := by
  rw [norm_mul, norm_lattice_phase, mul_one, quadratic_phase_norm_formula, Real.exp_le_exp]
  have := weight_le_imaginary_quadratic_form hc h n
  nlinarith [Real.pi_pos]

theorem theta_moment_series {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : period_matrix_bound_2 c τ) {M : ℕ} (hM : 0 < M) (b : Fin g → Fin M) (p : upper_triangular_indices g) :
    period_upper_entry M τ (residue_vector_3 hM, b) p =
      ∑' n, (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ) * (quadratic_phase τ n * lattice_phase M b n) := by
  set N : (Fin g → ℤ) → ℝ := fun n => (n p.1.1 : ℝ) * n p.1.2 with hN
  set A : (Fin g → ℤ) → ℂ := fun n => Real.pi * I * (complex_lattice_vector_1 n ⬝ᵥ τ *ᵥ complex_lattice_vector_1 n) with hA
  set B : (Fin g → ℤ) → ℂ := fun n => Real.pi * I * (2 * (N n : ℂ)) with hB
  set F : (Fin g → ℤ) → ℂ → ℂ := fun n t => cexp (A n + B n * t) * lattice_phase M b n with hF
  set F' : (Fin g → ℤ) → ℂ → ℂ := fun n t => cexp (A n + B n * t) * B n * lattice_phase M b n
    with hF'
  have h_loc_24996 : (fun t : ℂ => theta_value_at_level M (τ + t • upper_triangular_basis_matrix p) (residue_vector_3 hM, b)) =
      fun t => ∑' n, F n t := by
    funext t
    rw [theta_zero_characteristic_series]
    congr 1
    funext n
    simp only [hF, hA, hB, hN, quadratic_phase, quadratic_form_off_diagonal_deformation]
    congr 2
    ring
  set r : ℝ := c ^ 2 / 4 with hr
  have hr0 : 0 < r := by positivity
  have hderiv : ∀ n, ∀ y ∈ Metric.ball (0 : ℂ) r, HasDerivAt (F n) (F' n y) y := by
    intro n y _
    have := (((hasDerivAt_id y).const_mul (B n)).const_add (A n)).cexp.mul_const (lattice_phase M b n)
    simpa [hF, hF'] using this
  have hbound : ∀ n, ∀ y ∈ Metric.ball (0 : ℂ) r, ‖F' n y‖ ≤
      2 * Real.pi * (integer_vector_weight_3 n ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * integer_vector_weight_3 n))) := by
    intro n y hy
    rw [mem_ball_zero_iff] at hy
    have h_le_6503 : |N n| ≤ integer_vector_weight_3 n := abs_coordinate_mul_le_weight n _ _
    have hei_109 := weight_le_imaginary_quadratic_form hc h n
    have h_le_5306 : |y.im| ≤ r := (Complex.abs_im_le_norm y).trans hy.le
    have hnB : ‖B n‖ = 2 * Real.pi * |N n| := by
      simp [hB, Complex.norm_real, abs_of_pos Real.pi_pos]
      ring
    have twisted_real_part_cosine_bound : (A n + B n * y).re = -(Real.pi * (lattice_vector_to_real n ⬝ᵥ τ.map Complex.im *ᵥ lattice_vector_to_real n)) -
        2 * Real.pi * N n * y.im := by
      rw [← im_lattice_quadratic_form]
      simp [hA, hB, Complex.mul_re, Complex.mul_im]
      ring
    rw [hF', norm_mul, norm_mul, norm_lattice_phase, mul_one, Complex.norm_exp, twisted_real_part_cosine_bound, hnB]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-(Real.pi * (lattice_vector_to_real n ⬝ᵥ τ.map Complex.im *ᵥ lattice_vector_to_real n)) -
        2 * Real.pi * N n * y.im) ≤ Real.exp (-(Real.pi * c ^ 2 / 2 * integer_vector_weight_3 n)) := by
      rw [Real.exp_le_exp]
      have h1 : -(N n * y.im) ≤ |N n| * r := by
        have := abs_mul (N n) y.im
        have := neg_abs_le (N n * y.im)
        nlinarith [abs_nonneg (N n), abs_nonneg y.im]
      have h2 : |N n| * r ≤ integer_vector_weight_3 n * r := mul_le_mul_of_nonneg_right h_le_6503 hr0.le
      rw [hr] at h2
      have h3 := mul_le_mul_of_nonneg_left hei_109 Real.pi_pos.le
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) Real.pi_pos.le
      nlinarith [Real.pi_pos]
    rw [pow_one]
    calc Real.exp (-(Real.pi * (lattice_vector_to_real n ⬝ᵥ τ.map Complex.im *ᵥ lattice_vector_to_real n)) - 2 * Real.pi * N n * y.im)
          * (2 * Real.pi * |N n|)
        ≤ Real.exp (-(Real.pi * c ^ 2 / 2 * integer_vector_weight_3 n)) * (2 * Real.pi * integer_vector_weight_3 n) :=
          mul_le_mul parabolic_lie_automorphism_exp_of_nilpotent_ad (by nlinarith [Real.pi_pos]) (by positivity) (Real.exp_pos _).le
      _ = _ := by ring
  have hsum : Summable fun n : Fin g → ℤ => 2 * Real.pi *
      (integer_vector_weight_3 n ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * integer_vector_weight_3 n))) :=
    (summable_integer_vector_weight 1 (by positivity)).mul_left _
  have house_zero_2 : ∀ n, F n 0 = quadratic_phase τ n * lattice_phase M b n := by
    intro n; simp [hF, hA, quadratic_phase]
  have hs0 : Summable fun n => F n 0 := by
    refine Summable.of_norm_bounded (summable_integer_vector_weight 0 (a := Real.pi * c ^ 2) (by positivity))
      fun n => ?_
    rw [house_zero_2, pow_zero, one_mul]
    exact norm_shifted_theta_term_le hc h b n
  have hd := hasDerivAt_tsum_of_isPreconnected hsum Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hderiv hbound (Metric.mem_ball_self hr0) hs0
    (Metric.mem_ball_self hr0)
  rw [period_upper_entry, h_loc_24996, hd.deriv, ← tsum_div_const]
  congr 1
  funext n
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  rw [div_eq_iff hpi]
  simp only [hF', hB, hA, quadratic_phase, mul_zero, add_zero]
  ring

theorem finite_character_sum_eq_ite {M : ℕ} (hM : 0 < M) (d : ℤ) :
    ∑ β : Fin M, cexp (2 * Real.pi * I * (d * ((β : ℕ) : ℂ) / M)) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set ζ : ℂ := cexp (2 * Real.pi * I * (d / M)) with hζ
  have ten_101 : ∀ β : ℕ, cexp (2 * Real.pi * I * (d * (β : ℂ) / M)) = ζ ^ β := by
    intro β
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [ten_101]
  rw [Fin.sum_univ_eq_sum_range (fun β => ζ ^ β)]
  split_ifs with hd
  · obtain ⟨e, he⟩ := hd
    have : ζ = 1 := by
      rw [hζ, he]
      push_cast
      rw [show 2 * (Real.pi : ℂ) * I * (M * e / M) = e * (2 * Real.pi * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I e
    simp [this]
  · have h1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨e, he⟩ := h1
      apply hd
      refine ⟨e, ?_⟩
      have h2 : (d : ℂ) = M * e := by
        have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
          exact_mod_cast Real.pi_ne_zero
        field_simp at he
        linear_combination he
      exact_mod_cast h2
    have h3 : ζ ^ M = 1 := by
      rw [hζ, ← Complex.exp_nat_mul,
        show (M : ℂ) * (2 * Real.pi * I * (d / M)) = d * (2 * Real.pi * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [geom_sum_eq h1, h3, sub_self, zero_div]

theorem sum_lattice_phase {M : ℕ} (hM : 0 < M) (k n : Fin g → ℤ) :
    ∑ b : Fin g → Fin M, cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) *
        lattice_phase M b n = if ∀ j, (M : ℤ) ∣ n j - k j then (M : ℂ) ^ g else 0 := by
  have h1 : ∀ b : Fin g → Fin M,
      cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) * lattice_phase M b n =
        ∏ j, cexp (2 * Real.pi * I * (((n j - k j : ℤ) : ℂ) * ((b j : ℕ) : ℂ) / M)) := by
    intro b
    rw [lattice_phase, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [h1]
  rw [← Fintype.prod_sum (fun j (β : Fin M) =>
    cexp (2 * Real.pi * I * (((n j - k j : ℤ) : ℂ) * ((β : ℕ) : ℂ) / M)))]
  simp only [finite_character_sum_eq_ite hM]
  rw [Finset.prod_ite_zero]
  simp

def quadratic_coordinate_factor (t : Option (upper_triangular_indices g)) (n : Fin g → ℤ) : ℂ :=
  t.elim 1 fun p => (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ)

def theta_period_coordinate {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → Fin M)
    (t : Option (upper_triangular_indices g)) : ℂ :=
  t.elim (theta_value_at_level M τ (residue_vector_3 hM, b)) fun p => period_upper_entry M τ (residue_vector_3 hM, b) p

def theta_summand_of_integer_and_residue_vectors (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g → ℤ)
    (b : Fin g → Fin M) : ℂ :=
  cexp (-(Real.pi * I * (complex_lattice_vector_1 k ⬝ᵥ τ *ᵥ complex_lattice_vector_1 k))) / (M : ℂ) ^ g *
    cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M)))

def theta_derivative_factor (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g → ℤ)
    (t : Option (upper_triangular_indices g)) : ℂ :=
  ∑' m : Fin g → ℤ, quadratic_coordinate_factor t (k + (M : ℤ) • m) *
    (quadratic_phase τ (k + (M : ℤ) • m) * cexp (-(Real.pi * I * (complex_lattice_vector_1 k ⬝ᵥ τ *ᵥ complex_lattice_vector_1 k))))

theorem norm_quadratic_factor_le (t : Option (upper_triangular_indices g)) (n : Fin g → ℤ) :
    ‖quadratic_coordinate_factor t n‖ ≤ 1 + integer_vector_weight_3 n := by
  cases t with
  | none => simp [quadratic_coordinate_factor, integer_vector_weight_nonneg_1]
  | some p =>
    simp only [quadratic_coordinate_factor, Option.elim, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_coordinate_mul_le_weight n p.1.1 p.1.2]

theorem summable_quadratic_phase_mul {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : period_matrix_bound_2 c τ) {M : ℕ} (b : Fin g → Fin M) (t : Option (upper_triangular_indices g)) :
    Summable fun n => quadratic_coordinate_factor t n * (quadratic_phase τ n * lattice_phase M b n) := by
  have ha : 0 < Real.pi * c ^ 2 := by positivity
  refine Summable.of_norm_bounded ((summable_integer_vector_weight 0 ha).add (summable_integer_vector_weight 1 ha))
    fun n => ?_
  rw [norm_mul]
  calc ‖quadratic_coordinate_factor t n‖ * ‖quadratic_phase τ n * lattice_phase M b n‖
      ≤ (1 + integer_vector_weight_3 n) * Real.exp (-(Real.pi * c ^ 2 * integer_vector_weight_3 n)) :=
        mul_le_mul (norm_quadratic_factor_le t n) (norm_shifted_theta_term_le hc h b n) (norm_nonneg _)
          (by linarith [integer_vector_weight_nonneg_1 n])
    _ = _ := by ring

theorem deformed_theta_series {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : period_matrix_bound_2 c τ) {M : ℕ} (hM : 0 < M) (b : Fin g → Fin M)
    (t : Option (upper_triangular_indices g)) :
    theta_period_coordinate hM τ b t = ∑' n, quadratic_coordinate_factor t n * (quadratic_phase τ n * lattice_phase M b n) := by
  cases t with
  | none => simp [theta_period_coordinate, quadratic_coordinate_factor, theta_zero_characteristic_series]
  | some p => exact theta_moment_series hc h hM b p

theorem period_matrix_product_entry {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : period_matrix_bound_2 c τ) {M : ℕ} (hM : 0 < M) (k : Fin g → ℤ) (t : Option (upper_triangular_indices g)) :
    ∑ b, theta_summand_of_integer_and_residue_vectors M τ k b * theta_period_coordinate hM τ b t = theta_derivative_factor M τ k t := by
  have hM' : (M : ℂ) ^ g ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
  set C : ℂ := cexp (-(Real.pi * I * (complex_lattice_vector_1 k ⬝ᵥ τ *ᵥ complex_lattice_vector_1 k))) with hC
  simp only [deformed_theta_series hc h hM]
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun b _ => (summable_quadratic_phase_mul hc h b t).mul_left _]
  have h1 : ∀ n, ∑ b, theta_summand_of_integer_and_residue_vectors M τ k b * (quadratic_coordinate_factor t n * (quadratic_phase τ n * lattice_phase M b n))
      = if ∀ j, (M : ℤ) ∣ n j - k j then quadratic_coordinate_factor t n * (quadratic_phase τ n * C) else 0 := by
    intro n
    have h2 : ∑ b, theta_summand_of_integer_and_residue_vectors M τ k b * (quadratic_coordinate_factor t n * (quadratic_phase τ n * lattice_phase M b n)) =
        quadratic_coordinate_factor t n * quadratic_phase τ n * (C / (M : ℂ) ^ g) *
          ∑ b : Fin g → Fin M, cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) *
            lattice_phase M b n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [theta_summand_of_integer_and_residue_vectors, hC]
      ring
    rw [h2, sum_lattice_phase hM]
    split_ifs
    · field_simp
    · simp
  simp only [h1]
  have hinj : Function.Injective fun m : Fin g → ℤ => k + (M : ℤ) • m := by
    intro m m' hm
    funext j
    have := congrFun hm j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at this
    exact mul_left_cancel₀ (by exact_mod_cast hM.ne') this
  rw [theta_derivative_factor, ← hinj.tsum_eq]
  · refine tsum_congr fun m => ?_
    have hd : ∀ j, (M : ℤ) ∣ (k + (M : ℤ) • m) j - k j := fun j => ⟨m j, by simp⟩
    simp only [hd, implies_true, ite_true, hC]
  · intro n hn
    rw [Function.mem_support] at hn
    by_cases hd : ∀ j, (M : ℤ) ∣ n j - k j
    · refine ⟨fun j => (n j - k j) / M, ?_⟩
      funext j
      simp [Int.mul_ediv_cancel' (hd j)]
    · simp only [hd, ite_false, ne_eq, not_true_eq_false] at hn

end w_arith.AbelianHeights_1.MatrixSummability
