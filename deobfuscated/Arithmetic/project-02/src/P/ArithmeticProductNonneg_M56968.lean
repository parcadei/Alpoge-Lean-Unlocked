module
public import P.ModelLiftingPrinciples_M00923
public import P.Jump_M35996

public section
noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1.ArithmeticPolynomials_6
open w_arith.V.EffectiveForm_1

theorem arithmetic_product_nonneg (m : ℤ) : 0 ≤ derivation_finset_prod m :=
  Real.log_nonneg (le_max_left _ _)

theorem int_log_eq_log_abs {m : ℤ} (hm : m ≠ 0) : derivation_finset_prod m = Real.log |(m : ℝ)| := by
  rw [derivation_finset_prod, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

theorem derivation_prod_pow_mul_pow {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (a e : ℕ) :
    derivation_finset_prod (m ^ a * n ^ e) = a * derivation_finset_prod m + e * derivation_finset_prod n := by
  have hm' : |(m : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hm)
  have hn' : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hn)
  rw [int_log_eq_log_abs (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hn)), int_log_eq_log_abs hm,
    int_log_eq_log_abs hn]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, Real.log_mul (pow_ne_zero _ hm') (pow_ne_zero _ hn'),
    Real.log_pow, Real.log_pow]

theorem arithmetic_derivation_pow {m : ℤ} (hm : m ≠ 0) (n : ℕ) : derivation_finset_prod (m ^ n) = n * derivation_finset_prod m := by
  simpa using derivation_prod_pow_mul_pow hm one_ne_zero n 0

theorem log_coeff_le_mul_log {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 b P) (m : σ →₀ ℕ) :
    derivation_finset_prod (P.coeff m) ≤ b := by
  have habs : (P.coeff m).natAbs ≤ 2 ^ b := by
    by_cases hm : m ∈ P.support
    · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
        hm).trans hP.2
    · rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
      positivity
  have hle : max 1 |((P.coeff m : ℤ) : ℝ)| ≤ 2 ^ b := by
    refine max_le (one_le_pow₀ one_le_two) ?_
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast habs
  calc derivation_finset_prod (P.coeff m) ≤ Real.log (2 ^ b) := Real.log_le_log (by positivity) hle
    _ = b * Real.log 2 := Real.log_pow _ _
    _ ≤ b * 1 := by
      gcongr
      linarith [Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))]
    _ = b := mul_one _

theorem prime_power_window_parameter_bound {G : ℕ → ℕ} (hG : Num_100 G) {g d t a e k integral_and_residue_independent bs B exists_parity_witness N : ℕ} (hg : 1 ≤ g)
    (hd : d ≤ g) (ht : t ≤ G g) (ha : a = g * (d * t * g + 1)) (h_le_7055 : e + k ≤ G (g + a))
    (hgs : integral_and_residue_independent = d + a + e + k + g) (hbs : bs = G g + g + a + e + 2) (hB : B = d * (G g * g))
    (h_loc_1877 : exists_parity_witness = G integral_and_residue_independent + g + 2 + bs + 2 * B + a * g + e * B)
    (hN : N ≤ d + (g + 3) + (g + 2) + 2 + 1 + exists_parity_witness) : G N * bs ≤ G^[99] g := by
  obtain ⟨-, -, -, hmono, exists_square_parameter_configuration, -⟩ := polynomial_presentation_property G hG
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g :=
    fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have add : ∀ {x y i : ℕ}, x ≤ G^[i] g → y ≤ G^[i] g → x + y ≤ G^[i + 1] g :=
    fun hx hy => (exists_square_parameter_configuration _ _ _ _ hx hy).1
  have mul : ∀ {x y i : ℕ}, x ≤ G^[i] g → y ≤ G^[i] g → x * y ≤ G^[i + 1] g :=
    fun hx hy => (exists_square_parameter_configuration _ _ _ _ hx hy).2.1
  have app : ∀ {x i : ℕ}, x ≤ G^[i] g → G x ≤ G^[i + 1] g :=
    fun hx => (exists_square_parameter_configuration _ _ _ _ hx hx).2.2.2.2.2
  have h0 : g ≤ G^[0] g := le_rfl
  have has_matrix_derivative_at_ratio : d ≤ G^[0] g := hd
  have one : 1 ≤ G^[0] g := hg
  have two : 2 ≤ G^[1] g := add one one
  have h_le_422 : G g ≤ G^[1] g := app h0
  have hdt : d * t ≤ G^[2] g := mul (up has_matrix_derivative_at_ratio zero_le_one) (ht.trans h_le_422)
  have h_le_5858 : d * t * g + 1 ≤ G^[4] g :=
    add (mul hdt (up h0 (by norm_num))) (up one (by norm_num))
  have h_le_7462 : a ≤ G^[5] g := ha ▸ mul (up h0 (by norm_num)) h_le_5858
  have h7 : G (g + a) ≤ G^[7] g := app (add (up h0 (by norm_num)) h_le_7462)
  have he : e ≤ G^[7] g := ((Nat.le_add_right e k).trans h_le_7055).trans h7
  have hk : k ≤ G^[7] g := ((Nat.le_add_left k e).trans h_le_7055).trans h7
  have hda : d + a ≤ G^[8] g := add (up has_matrix_derivative_at_ratio (by norm_num)) (up h_le_7462 (by norm_num))
  have h_le_564 : d + a + e ≤ G^[9] g := add hda (up he (by norm_num))
  have h_le_8834 : d + a + e + k ≤ G^[10] g := add h_le_564 (up hk (by norm_num))
  have hgs' : G integral_and_residue_independent ≤ G^[12] g := hgs ▸ app (add h_le_8834 (up h0 (by norm_num)))
  have h_le_1932 : G g + g + a ≤ G^[6] g :=
    add (up (add h_le_422 (up h0 (by norm_num))) (by norm_num)) (up h_le_7462 (by norm_num))
  have h_loc_12078 : bs ≤ G^[9] g :=
    hbs ▸ add (add (up h_le_1932 (by norm_num)) (up he (by norm_num))) (up two (by norm_num))
  have hB' : B ≤ G^[3] g := hB ▸ mul (up has_matrix_derivative_at_ratio (by norm_num)) (mul h_le_422 (up h0 (by norm_num)))
  have h_le_6086 : G integral_and_residue_independent + g ≤ G^[13] g := add hgs' (up h0 (by norm_num))
  have h_le_3504 : G integral_and_residue_independent + g + 2 ≤ G^[14] g := add (up h_le_6086 le_rfl) (up two (by norm_num))
  have h_loc_14485 : G integral_and_residue_independent + g + 2 + bs ≤ G^[15] g := add h_le_3504 (up h_loc_12078 (by norm_num))
  have h_loc_13554 : G integral_and_residue_independent + g + 2 + bs + 2 * B ≤ G^[16] g :=
    add h_loc_14485 (up (mul (up two (by norm_num)) hB') (by norm_num))
  have h_le_5721 : G integral_and_residue_independent + g + 2 + bs + 2 * B + a * g ≤ G^[17] g :=
    add h_loc_13554 (up (mul h_le_7462 (up h0 (by norm_num))) (by norm_num))
  have h_le_3509 : exists_parity_witness ≤ G^[18] g := h_loc_1877 ▸ add h_le_5721 (up (mul he (up hB' (by norm_num))) (by norm_num))
  have three : 3 ≤ G^[2] g := add two (up one (by norm_num))
  have polynomial_bound_by_sixth_power : g + 3 ≤ G^[3] g := add (up h0 (by norm_num)) three
  have power_growth_estimate_of_le_pow : g + 2 ≤ G^[2] g := add (up h0 (by norm_num)) two
  have eight_mul_sq_le_add_three_cube : d + (g + 3) ≤ G^[4] g := add (up has_matrix_derivative_at_ratio (by norm_num)) polynomial_bound_by_sixth_power
  have mixed_sum_le_cube : d + (g + 3) + (g + 2) ≤ G^[5] g := add eight_mul_sq_le_add_three_cube (up power_growth_estimate_of_le_pow (by norm_num))
  have triple_mul_le_cube : d + (g + 3) + (g + 2) + 2 ≤ G^[6] g := add mixed_sum_le_cube (up two (by norm_num))
  have continuity_condition_9 : d + (g + 3) + (g + 2) + 2 + 1 ≤ G^[7] g := add triple_mul_le_cube (up one (by norm_num))
  have hN' : N ≤ G^[19] g := hN.trans (add (up continuity_condition_9 (by norm_num)) h_le_3509)
  exact (mul (app hN') (up h_loc_12078 (by norm_num))).trans (hmono _ _ _ _ (by norm_num) le_rfl)

theorem arithmetic_matrix_estimate {a d t g e exists_parity_witness : ℕ} {J γ matrix_height_and_paired_bounds theta_matrix_compatibility : ℝ} (ha : a = g * (d * t * g + 1))
    (hg : 0 < g) (h_loc_1877 : 1 ≤ exists_parity_witness) (blo_104 : 0 < J) (hx : (d * γ + 1 / g) * J ≤ matrix_height_and_paired_bounds) :
    (d * (a * γ + t * g + e * (theta_matrix_compatibility / J)) + 1 / exists_parity_witness) * J ≤ a * matrix_height_and_paired_bounds + e * (d * theta_matrix_compatibility) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have h_le_3509 : (1 : ℝ) ≤ exists_parity_witness := by exact_mod_cast h_loc_1877
  have h_le_4758 : (a : ℝ) * (1 / g) = d * t * g + 1 := by
    rw [ha]
    push_cast
    field_simp
  have h_loc_23854 : (d : ℝ) * (e * (theta_matrix_compatibility / J)) * J = e * (d * theta_matrix_compatibility) := by
    field_simp
  have hW : 1 / (exists_parity_witness : ℝ) * J ≤ J := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have hax := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) a)
  nlinarith

theorem positive_and_scaled_bounds {uniform_transform_bound_3 bs G' ρ J number_field_log_bound : ℝ} (hρ : 1 ≤ uniform_transform_bound_3 * ρ) (h_le_4422 : 1 ≤ uniform_transform_bound_3) (hbs : 1 ≤ bs)
    (h : uniform_transform_bound_3 * bs ≤ G') (h_le_8600 : 1 ≤ number_field_log_bound) (blo_104 : G' * number_field_log_bound ≤ J) :
    0 < ρ ∧ 1 ≤ J ∧ number_field_log_bound ≤ ρ * J ∧ bs ≤ ρ * J := by
  have h_lt_505 : 0 < ρ := by
    by_contra hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans h_le_4422) (not_lt.mp hn)]
  have h_loc_5763 : uniform_transform_bound_3 ≤ G' := (le_mul_of_one_le_right (zero_le_one.trans h_le_4422) hbs).trans h
  have hG' : 1 ≤ G' := h_le_4422.trans h_loc_5763
  refine ⟨h_lt_505, (one_le_mul_of_one_le_of_one_le hG' h_le_8600).trans blo_104, ?_, ?_⟩
  · calc number_field_log_bound ≤ number_field_log_bound * (uniform_transform_bound_3 * ρ) := le_mul_of_one_le_right (zero_le_one.trans h_le_8600) hρ
      _ = uniform_transform_bound_3 * number_field_log_bound * ρ := by ring
      _ ≤ G' * number_field_log_bound * ρ := by gcongr
      _ ≤ J * ρ := by gcongr
      _ = ρ * J := mul_comm _ _
  · calc bs ≤ bs * (uniform_transform_bound_3 * ρ) := le_mul_of_one_le_right (zero_le_one.trans hbs) hρ
      _ = uniform_transform_bound_3 * bs * ρ := by ring
      _ ≤ G' * ρ := by gcongr
      _ ≤ G' * number_field_log_bound * ρ := by gcongr; exact le_mul_of_one_le_right (zero_le_one.trans hG') h_le_8600
      _ ≤ J * ρ := by gcongr
      _ = ρ * J := mul_comm _ _

end w_arith.scalar_extension_condition_1.EffectiveForm_1.ArithmeticPolynomials_6
