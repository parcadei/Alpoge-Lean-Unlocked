import Mathlib
import P.PrimeQuotientSubstitutionRelations_M23739

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2

open Complex Set Filter Topology Metric

noncomputable def complex_prime_term (p n : ℕ) (u : ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, Complex.exp (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u)

noncomputable def iterated_function_value (φ : ℂ → ℂ) (p n : ℕ) (t : ℂ) : ℂ :=
  (1 / (n : ℂ)) * ∑ j ∈ Finset.range n, φ ((j : ℂ) / (n : ℂ)) * complex_prime_term p n (t - (j : ℂ) / (n : ℂ))

noncomputable def complex_power_sum (n : ℕ) (t : ℂ) : ℂ := Complex.sin ((Real.pi : ℂ) * (n : ℂ) * t)

theorem complex_sum_add_one (p n : ℕ) (u : ℂ) : complex_prime_term p n (u + 1) = complex_prime_term p n u := by
  unfold complex_prime_term
  refine Finset.sum_congr rfl fun i _ => ?_
  have : 2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * (u + 1) =
      2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u +
        (((i : ℤ) - p : ℤ) : ℂ) * (2 * Real.pi * I) := by ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem weighted_sum_add_one (φ : ℂ → ℂ) (p n : ℕ) (t : ℂ) : iterated_function_value φ p n (t + 1) = iterated_function_value φ p n t := by
  unfold iterated_function_value
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_sub_right_comm, complex_sum_add_one]

theorem character_sum_eq_ite_dvd {p n : ℕ} (hn : 0 < n) (e : ℤ) :
    complex_prime_term p n ((e : ℂ) / (n : ℂ)) = if (n : ℤ) ∣ e then (n : ℂ) else 0 := by
  have hω := is_primitive_root_substitution hn
  have h_loc_968 : prime_quotient_substitution_relations n ≠ 0 := hω.ne_zero hn.ne'
  have h_loc_5629 : ∀ i : ℕ, Complex.exp (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) *
      ((e : ℂ) / (n : ℂ))) = prime_quotient_substitution_relations n ^ (-(p : ℤ) * e) * (prime_quotient_substitution_relations n ^ e) ^ i := by
    intro i
    have h1 : 2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * ((e : ℂ) / (n : ℂ)) =
        ((((i : ℤ) - p) * e : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I / (n : ℂ)) := by push_cast; ring
    rw [h1, Complex.exp_int_mul]
    change prime_quotient_substitution_relations n ^ (((i : ℤ) - p) * e) = _
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ h_loc_968]
    congr 1; ring
  unfold complex_prime_term
  rw [Finset.sum_congr rfl (fun i _ => h_loc_5629 i), ← Finset.mul_sum]
  split_ifs with hdvd
  · have h1 : prime_quotient_substitution_relations n ^ e = 1 := (hω.zpow_eq_one_iff_dvd e).2 hdvd
    have h2 : prime_quotient_substitution_relations n ^ (-(p : ℤ) * e) = 1 := by rw [mul_comm, zpow_mul, h1, one_zpow]
    rw [h2, h1]; simp
  · have h1 : prime_quotient_substitution_relations n ^ e ≠ 1 := fun h => hdvd ((hω.zpow_eq_one_iff_dvd e).1 h)
    rw [geom_sum_eq h1]
    have h2 : (prime_quotient_substitution_relations n ^ e) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
    rw [h2]; simp

theorem periodic_eval_mod_div (φ : ℂ → ℂ) {p n : ℕ} (hn : 0 < n) (l : ℤ) :
    iterated_function_value φ p n ((l : ℂ) / (n : ℂ)) = φ ((((l % n).toNat : ℕ) : ℂ) / (n : ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  have h_loc_21538 : (((l % n).toNat : ℕ) : ℤ) = l % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hnz.ne')
  have h_lt_173 : (l % n).toNat < n := by have := Int.emod_lt_of_pos l hnz; omega
  unfold iterated_function_value
  rw [Finset.sum_eq_single (l % n).toNat]
  · have : (l : ℂ) / n - (((l % n).toNat : ℕ) : ℂ) / n = (((l - (((l % n).toNat : ℕ) : ℤ) : ℤ)) : ℂ) / n := by
      push_cast; ring
    rw [this, character_sum_eq_ite_dvd hn, if_pos]
    · field_simp
    · rw [h_loc_21538]; exact Int.modEq_iff_dvd.1 (Int.mod_modEq l n)
  · intro j hj h_loc_19520
    have : (l : ℂ) / n - (j : ℂ) / n = (((l - j : ℤ)) : ℂ) / n := by push_cast; ring
    rw [this, character_sum_eq_ite_dvd hn, if_neg, mul_zero]
    intro hd
    apply h_loc_19520
    have hjn : j < n := Finset.mem_range.1 hj
    have hm : (j : ℤ) % n = l % n := Int.modEq_iff_dvd.2 hd
    have h1 : (j : ℤ) % n = j := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hjn)
    omega
  · intro h; exact absurd (Finset.mem_range.2 h_lt_173) h

theorem periodic_on_strip_int_shift {φ : ℂ → ℂ} {Y : ℝ} (hper : ∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) (q : ℤ) :
    ∀ t : ℂ, |t.im| ≤ Y → φ (t + q) = φ t := by
  induction q using Int.induction_on with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht
    have h1 := hper (t + ((k : ℤ) : ℂ)) (by simpa using ht)
    have : t + (((k : ℤ) + 1 : ℤ) : ℂ) = t + ((k : ℤ) : ℂ) + 1 := by push_cast; ring
    rw [this, h1, ih t ht]
  | pred k ih =>
    intro t ht
    have h1 := hper (t + ((-(k : ℤ) - 1 : ℤ) : ℂ)) (by simpa using ht)
    have : t + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = t + ((-(k : ℤ) : ℤ) : ℂ) := by push_cast; ring
    rw [← h1, this, ih t ht]

end residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2

open Complex Set Filter Topology Metric

theorem norm_complex_sin_sq (z : ℂ) : ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have h1 : Complex.sin z = ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
      ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.sin_add_mul_I]; push_cast; ring
  rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I]
  linear_combination (Real.sin z.re) ^ 2 * Real.cosh_sq z.im +
    (Real.sinh z.im) ^ 2 * Real.sin_sq_add_cos_sq z.re

theorem re_pi_mul_nat_cast_mul (n : ℕ) (z : ℂ) : ((Real.pi : ℂ) * (n : ℂ) * z).re = Real.pi * n * z.re := by
  simp [Complex.mul_re]

theorem im_pi_mul_nat_cast_mul (n : ℕ) (z : ℂ) : ((Real.pi : ℂ) * (n : ℂ) * z).im = Real.pi * n * z.im := by
  simp [Complex.mul_im]

theorem abs_sinh_le_norm_complex_power_sum (n : ℕ) (z : ℂ) : |Real.sinh (Real.pi * n * z.im)| ≤ ‖complex_power_sum n z‖ := by
  have h := norm_complex_sin_sq ((Real.pi : ℂ) * (n : ℂ) * z)
  rw [re_pi_mul_nat_cast_mul, im_pi_mul_nat_cast_mul] at h
  have h2 : |Real.sinh (Real.pi * n * z.im)| ^ 2 ≤ ‖complex_power_sum n z‖ ^ 2 := by
    rw [sq_abs, complex_power_sum, h]; nlinarith [sq_nonneg (Real.sin (Real.pi * n * z.re))]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 h2

theorem norm_complex_power_sum_le_cosh (n : ℕ) (z : ℂ) : ‖complex_power_sum n z‖ ≤ Real.cosh (Real.pi * n * z.im) := by
  have h := norm_complex_sin_sq ((Real.pi : ℂ) * (n : ℂ) * z)
  rw [re_pi_mul_nat_cast_mul, im_pi_mul_nat_cast_mul] at h
  have h2 : ‖complex_power_sum n z‖ ^ 2 ≤ Real.cosh (Real.pi * n * z.im) ^ 2 := by
    rw [complex_power_sum, h, Real.cosh_sq]
    nlinarith [Real.sin_sq_le_one (Real.pi * n * z.re)]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).1 h2

theorem has_deriv_at_complex_sine (n : ℕ) (t : ℂ) :
    HasDerivAt (complex_power_sum n) (Complex.cos ((Real.pi : ℂ) * n * t) * ((Real.pi : ℂ) * n)) t := by
  have h : HasDerivAt (fun x : ℂ => (Real.pi : ℂ) * n * x) ((Real.pi : ℂ) * n) t := by
    simpa using (hasDerivAt_id' t).const_mul ((Real.pi : ℂ) * (n : ℂ))
  exact h.csin

theorem pi_mul_odd_mul_add_one {p n : ℕ} (hn : n = 2 * p + 1) (t : ℂ) :
    (Real.pi : ℂ) * (n : ℂ) * (t + 1) = ((Real.pi : ℂ) * n * t + Real.pi) + (p : ℂ) * (2 * Real.pi) := by
  rw [hn]; push_cast; ring

theorem complex_component_sum {p n : ℕ} (hn : n = 2 * p + 1) (t : ℂ) : complex_power_sum n (t + 1) = - complex_power_sum n t := by
  unfold complex_power_sum
  rw [pi_mul_odd_mul_add_one hn, Complex.sin_add_nat_mul_two_pi, Complex.sin_add_pi]

theorem deriv_complex_power_sum_add_one {p n : ℕ} (hn : n = 2 * p + 1) (t : ℂ) :
    deriv (complex_power_sum n) (t + 1) = - deriv (complex_power_sum n) t := by
  rw [(has_deriv_at_complex_sine n (t + 1)).deriv, (has_deriv_at_complex_sine n t).deriv, pi_mul_odd_mul_add_one hn,
    Complex.cos_add_nat_mul_two_pi, Complex.cos_add_pi]
  ring

theorem deriv_ne_zero_of_complex_power_sum_eq_zero {n : ℕ} (hn : 0 < n) {z : ℂ} (h : complex_power_sum n z = 0) : deriv (complex_power_sum n) z ≠ 0 := by
  rw [(has_deriv_at_complex_sine n z).deriv]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine mul_ne_zero ?_ (mul_ne_zero hπ hn')
  intro hc
  have := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * n * z)
  unfold complex_power_sum at h
  rw [h, hc] at this; norm_num at this

theorem complex_component_eq_zero_of_im_bound {n : ℕ} (hn : 0 < n) {z : ℂ} (h : complex_power_sum n z = 0) :
    ∃ k : ℤ, z = (k : ℂ) / (n : ℂ) := by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  refine ⟨k, ?_⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eq_div_iff hn']
  apply mul_left_cancel₀ hπ
  linear_combination hk

theorem exp_pi_lt_twenty_three_and_half : Real.exp Real.pi < 23.5 := by
  have h1 : Real.exp Real.pi < Real.exp 3.1416 := Real.exp_lt_exp.2 Real.pi_lt_d4
  have h2 : Real.exp 3.1416 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.1416 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  have h3 : Real.exp 0.1416 < 1 / (1 - 0.1416) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  have h4 := Real.exp_one_lt_d9
  have h5 : 0 < Real.exp 1 := Real.exp_pos 1
  have abv_100 : 0 < Real.exp 0.1416 := Real.exp_pos _
  have h7 : Real.exp 1 * Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 * 2.7182818286 := by
    have := mul_lt_mul'' h4 h4 h5.le h5.le
    exact mul_lt_mul'' this h4 (by positivity) h5.le
  have h_loc_9582 : Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.1416 <
      2.7182818286 * 2.7182818286 * 2.7182818286 * (1 / (1 - 0.1416)) :=
    mul_lt_mul'' h7 h3 (by positivity) abv_100.le
  rw [h2] at h1
  have : (2.7182818286 : ℝ) * 2.7182818286 * 2.7182818286 * (1 / (1 - 0.1416)) < 23.5 := by norm_num
  linarith

theorem cosh_pi_le_twelve : Real.cosh Real.pi ≤ 12 := by
  rw [Real.cosh_eq]
  have h1 := exp_pi_lt_twenty_three_and_half
  have h2 : Real.pi + 1 ≤ Real.exp Real.pi := Real.add_one_le_exp _
  have h3 : Real.exp (-Real.pi) * Real.exp Real.pi = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (-Real.pi) := Real.exp_pos _
  have h5 : Real.exp (-Real.pi) ≤ 1 / 4 := by nlinarith [Real.pi_gt_three]
  linarith

end residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2

open Complex Set Filter Topology Metric

theorem norm_complex_sum_le_exp {p n : ℕ} (hn : n = 2 * p + 1) (u : ℂ) :
    ‖complex_prime_term p n u‖ ≤ n * Real.exp (2 * Real.pi * p * |u.im|) := by
  unfold complex_prime_term
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ Finset.range n, ‖Complex.exp (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u)‖
      ≤ Real.exp (2 * Real.pi * p * |u.im|) := by
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have twisted_real_part_cosine_bound : (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u).re =
        -(2 * Real.pi * ((i : ℝ) - p) * u.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [twisted_real_part_cosine_bound]
    have hm : |(i : ℝ) - p| ≤ p := by
      rw [abs_le]
      have : (i : ℝ) ≤ 2 * p := by
        have : i ≤ 2 * p := by omega
        exact_mod_cast this
      constructor <;> linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have h1 : -(((i : ℝ) - p) * u.im) ≤ |((i : ℝ) - p) * u.im| := neg_le_abs _
    have h2 : |((i : ℝ) - p) * u.im| ≤ p * |u.im| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    nlinarith [Real.pi_pos]
  refine (Finset.sum_le_sum this).trans ?_
  simp

theorem norm_trigonometric_interpolant_le (φ : ℂ → ℂ) {p n : ℕ} (hn : n = 2 * p + 1) {ε : ℝ}
    (ind_103 : ∀ j : ℕ, j < n → ‖φ ((j : ℂ) / (n : ℂ))‖ ≤ ε) (t : ℂ) :
    ‖iterated_function_value φ p n t‖ ≤ n * ε * Real.exp (2 * Real.pi * p * |t.im|) := by
  have form_nonneg_of_mem : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast form_nonneg_of_mem
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) (ind_103 0 form_nonneg_of_mem)
  unfold iterated_function_value
  rw [norm_mul]
  have hE := Real.exp_pos (2 * Real.pi * p * |t.im|)
  have h1 : ‖∑ j ∈ Finset.range n, φ ((j : ℂ) / (n : ℂ)) * complex_prime_term p n (t - (j : ℂ) / (n : ℂ))‖ ≤
      n * (ε * (n * Real.exp (2 * Real.pi * p * |t.im|))) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ Finset.range n, ‖φ ((j : ℂ) / (n : ℂ)) * complex_prime_term p n (t - (j : ℂ) / (n : ℂ))‖ ≤
        ε * (n * Real.exp (2 * Real.pi * p * |t.im|)) := by
      intro j hj
      rw [norm_mul]
      have hk := norm_complex_sum_le_exp hn (t - (j : ℂ) / (n : ℂ))
      have has_fderiv_at_im_of_has_deriv_at : (t - (j : ℂ) / (n : ℂ)).im = t.im := by
        have : (j : ℂ) / (n : ℂ) = (((j : ℝ) / n : ℝ) : ℂ) := by push_cast; try rfl
        rw [this, Complex.sub_im, Complex.ofReal_im, sub_zero]
      rw [has_fderiv_at_im_of_has_deriv_at] at hk
      exact mul_le_mul (ind_103 j (Finset.mem_range.1 hj)) hk (norm_nonneg _) hε
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h2 : ‖(1 : ℂ) / (n : ℂ)‖ = 1 / (n : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h2]
  calc 1 / (n : ℝ) * ‖∑ j ∈ Finset.range n, φ ((j : ℂ) / (n : ℂ)) * complex_prime_term p n (t - (j : ℂ) / (n : ℂ))‖
      ≤ 1 / (n : ℝ) * (n * (ε * (n * Real.exp (2 * Real.pi * p * |t.im|)))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = n * ε * Real.exp (2 * Real.pi * p * |t.im|) := by field_simp

theorem interpolation_error_zero_and_real (φ : ℂ → ℂ) {p n : ℕ} (hn : n = 2 * p + 1) {Y : ℝ} (hY : 0 ≤ Y)
    (hper : ∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) {z : ℂ} (hz : complex_power_sum n z = 0) :
    φ z - iterated_function_value φ p n z = 0 ∧ z.im = 0 := by
  have form_nonneg_of_mem : 0 < n := by omega
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast form_nonneg_of_mem.ne'
  obtain ⟨k, rfl⟩ := complex_component_eq_zero_of_im_bound form_nonneg_of_mem hz
  have hnz : (0 : ℤ) < n := by exact_mod_cast form_nonneg_of_mem
  have h_loc_21538 : (((k % n).toNat : ℕ) : ℤ) = k % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hnz.ne')
  have h_le_515 : (k : ℂ) / n = (((k % n).toNat : ℕ) : ℂ) / n + ((k / n : ℤ) : ℂ) := by
    have h1 : ((k % n : ℤ) : ℂ) + (n : ℂ) * ((k / n : ℤ) : ℂ) = (k : ℂ) := by
      exact_mod_cast Int.emod_add_mul_ediv k n
    have h2 : ((((k % n).toNat : ℕ) : ℤ) : ℂ) = ((k % n : ℤ) : ℂ) := by rw [h_loc_21538]
    push_cast at h2
    rw [← h1, ← h2]; field_simp
  have has_fderiv_at_im_of_has_deriv_at : ((((k % n).toNat : ℕ) : ℂ) / n).im = 0 := by
    have : (((k % n).toNat : ℕ) : ℂ) / (n : ℂ) = (((((k % n).toNat : ℕ) : ℝ) / n : ℝ) : ℂ) := by
      push_cast; try rfl
    rw [this, Complex.ofReal_im]
  refine ⟨?_, ?_⟩
  · rw [periodic_eval_mod_div φ form_nonneg_of_mem k, h_le_515, periodic_on_strip_int_shift hper _ _ (by rw [has_fderiv_at_im_of_has_deriv_at, abs_zero]; exact hY), sub_self]
  · have : (k : ℂ) / (n : ℂ) = (((k : ℝ) / n : ℝ) : ℂ) := by push_cast; try rfl
    rw [this, Complex.ofReal_im]

end residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2
