import P.ExistsLinearMapBasisRepr_M10169

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module w_arith.AllDegreesForm_1.IntegralDegreeBounds

private theorem fac_101 (F : Type) [Field F] [NumberField F] :
    (2 : ℝ) ≤ inp_100 F ∧ 1 ≤ matrix_height_constant F ∧ (finrank ℚ F : ℝ) ≤ Real.exp (matrix_height_constant F) ∧
      degree_exponential_bound F ≤ Real.exp (matrix_height_constant F) ∧ (1 : ℝ) ≤
          ⌈8 * inp_100 F * finrank ℚ F * degree_exponential_bound F⌉₊ ∧
      2 * (⌈8 * inp_100 F * finrank ℚ F * degree_exponential_bound F⌉₊ : ℝ) ≤ Real.exp (3 * matrix_height_constant F) := by
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_loc_10909 : (inp_100 F : ℝ) = Nat.clog 2 (finrank ℚ F) + 2 := by simp [inp_100]
  have h_loc_332 : (Nat.clog 2 (finrank ℚ F) : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have exc_100 : (2 : ℝ) ≤ inp_100 F := by rw [h_loc_10909]; linarith
                                             [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F))]
  have h_loc_12444 : (inp_100 F : ℝ) ≤ 3 * finrank ℚ F := by rw [h_loc_10909]; linarith
  have hdisc : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h
  have h_le_6087 : 0 ≤ log_discriminant F := by
    unfold log_discriminant
    exact div_nonneg (Real.log_nonneg hdisc) (Nat.cast_nonneg _)
  have hμ : degree_exponential_bound F = 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F) := rfl
  have h_le_2620 : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp h_le_6087
  have h_loc_13164 : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ degree_exponential_bound F := by
    rw [hμ]; nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have h_le_8774 : 2 ≤ degree_exponential_bound F := by nlinarith
  have h_loc_12948 : Real.exp (matrix_height_constant F) = 3 * degree_exponential_bound F * Real.exp (log_discriminant F) := by
    unfold matrix_height_constant
    rw [Real.exp_add, Real.exp_log (by linarith)]
  have h3μ : 3 * degree_exponential_bound F ≤ Real.exp (matrix_height_constant F) := by
    rw [h_loc_12948]; nlinarith
  have hX1 : 1 ≤ matrix_height_constant F := by
    unfold matrix_height_constant
    have abv_100 : 1 ≤ Real.log (3 * degree_exponential_bound F) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    linarith
  have h_mem_828 : (finrank ℚ F : ℝ) ≤ Real.exp (matrix_height_constant F) := by nlinarith
  set x : ℝ := 8 * inp_100 F * finrank ℚ F * degree_exponential_bound F with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hg1 : (1 : ℝ) ≤ ⌈x⌉₊ := by
    have : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
    exact_mod_cast this
  have hgx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  refine ⟨exc_100, hX1, h_mem_828, by linarith, hg1, ?_⟩
  have h_loc_14487 : (3 * degree_exponential_bound F) ^ 3 ≤ Real.exp (3 * matrix_height_constant F) := by
    rw [show 3 * matrix_height_constant F = (3 : ℕ) * matrix_height_constant F by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) h3μ 3
  have hxb : x ≤ 24 * (finrank ℚ F : ℝ) ^ 2 * degree_exponential_bound F := by
    rw [hx]
    have hμ0 : 0 ≤ degree_exponential_bound F := by linarith
    have h1 : (inp_100 F : ℝ) * finrank ℚ F ≤ 3 * (finrank ℚ F : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h_le_2674 : x ≤ 12 * degree_exponential_bound F ^ 2 := by nlinarith
  nlinarith

private theorem auxiliary_log_bounds (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (exists_normalized_moment_derivative : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 * Real.log (2 * d * ((2 * g) ^ l * g)) + 2 * X + 5 ≤ 16 * l * X ∧
      X + Real.log (2 * ((2 * g) ^ l * g)) ≤ 4 * (16 * l * X) := by
  have hg0 : 0 < g := by linarith
  have has_matrix_derivative_at_ratio : 0 < d := by linarith
  have h2g : Real.log (2 * g) ≤ 3 * X := (Real.log_le_iff_le_exp (by linarith)).2 hg
  have hlg : Real.log g ≤ 3 * X := (Real.log_le_iff_le_exp hg0).2 (by linarith)
  have h_diff_61 : Real.log d ≤ X := (Real.log_le_iff_le_exp has_matrix_derivative_at_ratio).2 hd
  have exc_100 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have ten_101 : Real.log ((2 * g) ^ l) ≤ l * (3 * X) := by
    rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left h2g (Nat.cast_nonneg _)
  have hG : Real.log ((2 * g) ^ l * g) ≤ l * (3 * X) + 3 * X := by
    rw [Real.log_mul (by positivity) hg0.ne']; linarith
  have h1 : Real.log (2 * d * ((2 * g) ^ l * g)) ≤ 1 + X + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) has_matrix_derivative_at_ratio.ne']
    linarith
  have h2 : Real.log (2 * ((2 * g) ^ l * g)) ≤ 1 + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have h_diff_62 : 2 * X ≤ l * X := mul_le_mul_of_nonneg_right hlr (by linarith)
  constructor <;> nlinarith

private theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

private theorem exponential_decay_bounds (l : ℕ) (X d : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (exists_normalized_moment_derivative : 1 ≤ d)
    (hd : d ≤ Real.exp X) :
    Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) ≤ Real.exp (-9 * (16 * l * X)) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) < 1 ∧
      ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2 / Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) ≤
        Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      8 * d ^ 2 ≤ Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (7 * (16 * l * X)))) ≤
        Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) / (5 * d * (16 * l * X) + 1) := by
  have hL : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h_loc_24386 : 0 < X := by linarith
  have h_lt_43 : (4 : ℝ) ≤ l ^ 2 := by nlinarith
  have h_le_7995 : (l : ℝ) * X ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by positivity : (0 : ℝ) ≤ l * X)]
  have h_le_503 : X ≤ l ^ 2 * X / 4 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) h_loc_24386.le]
  have h_loc_21774 : (l : ℝ) ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (sq_nonneg (l : ℝ)) (by linarith : (0 : ℝ) ≤ X - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by linarith : (0 : ℝ) ≤ l)]
  have h_le_8379 : (4 : ℝ) ≤ l ^ 2 * X := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) (by linarith : (0 : ℝ) ≤ X - 1)]
  have has_matrix_derivative_at_ratio : 0 ≤ d := by linarith
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * l + 3 := by push_cast; ring
  have has_deriv_at_linear_mul_difference : d ^ 2 ≤ Real.exp (2 * X) := by
    calc d ^ 2 ≤ Real.exp X ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio hd 2
      _ = Real.exp (2 * X) := by rw [← Real.exp_nat_mul]; norm_num
  have h_loc_3173 : (2 : ℝ) ^ (l + 1) ≤ Real.exp (l + 1) := by exact_mod_cast two_pow_le_exp (l + 1)
  have h_loc_9582 : (8 : ℝ) ≤ Real.exp 3 := by
    have := two_pow_le_exp 3
    norm_num at this ⊢; exact this
  have hC : d ^ 2 * 2 ^ (l + 1) * 8 ≤ Real.exp (2 * X + (l + 1) + 3) := by
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul has_deriv_at_linear_mul_difference h_loc_3173 (by positivity) (Real.exp_pos _).le) h_loc_9582 (by norm_num)
      (by positivity)
  have h_loc_13571 : Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp ((5 * l + 3) * (200 * l * X)) := by
    rw [← Real.exp_nat_mul, hr]
  have h_loc_1028 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))
      ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) := by
    rw [h_loc_13571]
    have h1 : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp ((5 * l + 3) * (200 * l * X)) ≤
        Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) := by
      rw [Real.exp_add (2 * X + (l + 1) + 3)]
      exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    have h2 : (1 : ℝ) ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) :=
      Real.one_le_exp (by positivity)
    rw [Real.exp_add _ 1]
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans h2)
    linarith
  refine ⟨Real.exp_le_exp.2 (by nlinarith), ?_, ?_, ?_, ?_⟩
  · calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) :=
          mul_le_mul_of_nonneg_left h_loc_1028 (Real.exp_pos _).le
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) + (2 * X + (l + 1) + 3 +
          (5 * l + 3) * (200 * l * X) + 1)) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
      _ = 1 := Real.exp_zero
  · rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have h := two_pow_le_exp (l + 1 + 1 + 3 * l + (l + 1))
    calc ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2
        ≤ Real.exp ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h 2
      _ = Real.exp (2 * (5 * l + 3)) := by rw [← Real.exp_nat_mul, hr]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · calc 8 * d ^ 2 ≤ Real.exp 3 * Real.exp (2 * X) :=
          mul_le_mul h_loc_9582 has_deriv_at_linear_mul_difference (by positivity) (by positivity)
      _ = Real.exp (3 + 2 * X) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · have hD : 5 * d * (16 * l * X) + 1 ≤ Real.exp (6 + X + l * X) := by
      have h1 : (l : ℝ) * X + 1 ≤ Real.exp (l * X) := Real.add_one_le_exp _
      have h5 : (80 : ℝ) ≤ Real.exp 5 := by
        have he := Real.exp_one_gt_d9
        have h_loc_19639 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h_loc_19639]
        calc (80 : ℝ) ≤ 2.7 ^ 5 := by norm_num
          _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have hE : Real.exp (6 + X + l * X) =
          Real.exp 1 * (Real.exp 5 * Real.exp X * Real.exp (l * X)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have height_bound_prod : 80 * d * (l * X) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        have h_le_2154 : (l : ℝ) * X ≤ Real.exp (l * X) := by linarith
        exact mul_le_mul (mul_le_mul h5 hd (by positivity) (by positivity)) h_le_2154 (by positivity)
          (by positivity)
      have bounded_field_representation_one : (1 : ℝ) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.one_le_exp (by positivity)
      rw [hE]
      nlinarith
    have hnum : 8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X))) ≤
        Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) := by
      have h1 : 2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
          Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1) := by
        have ha : (2 : ℝ) ^ (l + 1) ≤ Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) :=
          h_loc_3173.trans (Real.exp_le_exp.2 (by nlinarith))
        have hb : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
            Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) := by
          rw [Real.exp_add (2 * X + (l + 1) + 3)]
          exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
        rw [Real.exp_add _ 1]
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 := mul_le_mul_of_nonneg_left h3
            (Real.exp_pos (2 * X + (l + 1) + 3 + 7 * (16 * l * X))).le
        linarith
      rw [Real.exp_add (3 + X), Real.exp_add 3 X]
      exact mul_le_mul (mul_le_mul h_loc_9582 hd has_matrix_derivative_at_ratio (by positivity)) h1 (by positivity) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (7 * (16 * l * X)))) * (5 * d * (16 * l * X) + 1)
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) * Real.exp
              (6 + X + l * X) := by
          gcongr
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) +
          (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) +
          (6 + X + l * X)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

private theorem one_add_le_exp_succ {y E : ℝ} (hy : y ≤ Real.exp E) (hE : 0 ≤ E) :
    1 + y ≤ Real.exp (1 + E) := by
  have h1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith

private theorem weighted_exponential_error_bound (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (exists_normalized_moment_derivative : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
        (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * 2 ^ (l + 1) * (Real.exp (10 * l * (4 * (16 * l * X))) *
          (1 + (d * (2 * ((2 * g) ^ l * g)) +
        2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
        (2 * ((2 * g) ^ l * g)) * (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
            (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) * Real.exp (10 * l * (4 * (16 * l * X))) ≤
          1 / 4 := by
  set L : ℝ := (l : ℝ) with h_loc_21268
  have hL : (2 : ℝ) ≤ L := by rw [h_loc_21268]; exact_mod_cast hl
  set Q : ℝ := L ^ 2 * X with hQ
  have h_lt_325 : (0 : ℝ) ≤ L := by linarith
  have h_loc_24386 : (0 : ℝ) ≤ X := by linarith
  have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have h_le_7995 : L * X ≤ Q / 2 := by
    have := mul_nonneg (mul_nonneg h_lt_325 h_loc_24386) (by linarith : (0 : ℝ) ≤ L - 2)
    rw [hQ]; nlinarith
  have h_le_503 : X ≤ Q / 4 := by
    have := mul_nonneg h_loc_24386 (by linarith : (0 : ℝ) ≤ L ^ 2 - 4)
    rw [hQ]; nlinarith
  have h_loc_21774 : L ≤ L * X := by nlinarith
  have h_le_8379 : 4 ≤ Q := by rw [hQ]; nlinarith
  have intertwine_transformed_operator : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * L + 3 := by push_cast; ring
  have h_loc_13571 : Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp (1000 * Q + 600 * (L * X)) := by
    rw [← Real.exp_nat_mul, hr]; congr 1; ring
  have h2p : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Real.exp n := two_pow_le_exp
  have has_deriv_at_linear_mul_difference : d ^ 2 ≤ Real.exp (2 * X) := by
    rw [show 2 * X = X + X by ring, Real.exp_add, sq]
    exact mul_le_mul hd hd (by linarith) (Real.exp_pos _).le
  have h_loc_9582 : (8 : ℝ) ≤ Real.exp 3 := by
    have := h2p 3; norm_num at this; exact this
  have hB1 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤
      Real.exp (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))) := by
    refine one_add_le_exp_succ ?_ (by positivity)
    rw [h_loc_13571]
    have h3 := h2p (l + 1)
    push_cast at h3
    calc d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (1000 * Q + 600 * (L * X))
        ≤ Real.exp (2 * X) * Real.exp (L + 1) * Real.exp 3 * Real.exp
            (1000 * Q + 600 * (L * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]
  have hA2 : Real.exp (4 * (16 * L * X)) + 2 ≤ Real.exp (2 + 64 * (L * X)) := by
    have h1 : 1 ≤ Real.exp (64 * (L * X)) := Real.one_le_exp (by positivity)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (64 * (L * X))).le
    rw [Real.exp_add, show 4 * (16 * L * X) = 64 * (L * X) by ring]
    linarith
  have hg' : g ≤ Real.exp (3 * X) := by linarith
  have hG : 2 * ((2 * g) ^ l * g) ≤ Real.exp (1 + 3 * X * (L + 1)) := by
    have h1 : (2 * g) ^ l ≤ Real.exp (3 * X) ^ l := by gcongr
    rw [← Real.exp_nat_mul] at h1
    calc 2 * ((2 * g) ^ l * g) ≤ Real.exp 1 * (Real.exp (L * (3 * X)) * Real.exp (3 * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have h_loc_3647 : (2 : ℝ) ^ (3 * l) ≤ Real.exp (3 * L) := by
    have := h2p (3 * l); push_cast at this; exact this
  have hll : (2 : ℝ) ^ l ≤ Real.exp L := h2p l
  have level_ne_one : (2 : ℝ) ^ (l + 1) ≤ Real.exp (L + 1) := by
    have := h2p (l + 1); push_cast at this; exact this
  have h_loc_712 : Real.exp (10 * L * (4 * (16 * L * X))) = Real.exp (640 * Q) := by congr 1; ring
  have combine_arithmetic_bounds : 1 + (d * (2 * ((2 * g) ^ l * g)) + 2 ^ (3 * l) *
      (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) ≤ Real.exp (2 + 2000 * Q) := by
    have hE : Real.exp (1335 * Q + 2) ≤ Real.exp (2000 * Q) := Real.exp_le_exp.2 (by linarith)
    have hu : d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp (2000 * Q) := by
      calc d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp X * Real.exp (1 + 3 * X * (L + 1)) := by gcongr
        _ = Real.exp (X + (1 + 3 * X * (L + 1))) := by simp only [Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have wed_100 : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤ Real.exp (2000 * Q) := by
      rw [h_loc_13571]
      calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
            Real.exp (1000 * Q + 600 * (L * X)) := by gcongr
        _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) + (1000 * Q + 600 * (L * X))) := by
            simp only [← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h1 : 1 ≤ Real.exp (2000 * Q) := Real.one_le_exp (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2000 * Q)).le
    rw [Real.exp_add]
    linarith
  have h_loc_2432 : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, show (1 : ℝ) / 16 = (16)⁻¹ by norm_num]
    gcongr
    have := h2p 4; norm_num at this; linarith
  have h_le_3344 : Real.exp (-(10 ^ 5 * L ^ 2 * X / 2)) = Real.exp (-(50000 * Q)) := by congr 1; ring
  have h_loc_1596 : Real.exp (-(10 ^ 5 * L ^ 2 * X / 4)) = Real.exp (-(25000 * Q)) := by congr 1; ring
  rw [h_le_3344, h_loc_1596, h_loc_712]
  have pol_110 : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := h_loc_2432
  have polynomial_relation_iff : d * 2 ^ (l + 1) * (Real.exp (640 * Q) * (1 + (d * (2 * ((2 * g) ^ l * g)) +
      2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
      (2 * ((2 * g) ^ l * g)) * (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (L + 1) * (Real.exp (640 * Q) * Real.exp (2 + 2000 * Q)) *
          Real.exp (L + 1) * Real.exp (1 + 3 * X * (L + 1)) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (X + (L + 1) + (640 * Q + (2 + 2000 * Q)) + (L + 1) + (1 + 3 * X * (L + 1)) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := h_loc_2432
  have combined_bound_eq : d * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) := by gcongr
      _ = Real.exp (X + -(25000 * Q) + 640 * Q) := by simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := h_loc_2432
  linarith

theorem number_field_matrix_condition_of_polynomial_data : arithmetic_polynomial_condition_80 := by
  intro h_arg_6046 h_loc_6413 hCD filtered_interpolant finite_point_modification hKC F _ _
  classical
  obtain ⟨exc_100, hX1, h_mem_828, h_ne_zero_1117, hg1, hg3⟩ := fac_101 F
  set l := inp_100 F with hl
  set X := matrix_height_constant F with hX
  set d := finrank ℚ F with hd
  set g : ℕ := ⌈8 * inp_100 F * finrank ℚ F * degree_exponential_bound F⌉₊ with hg
  obtain ⟨sc, c, aev_102, hfr, hwt⟩ := h_arg_6046 F g (Nat.le_ceil _)
  set G : ℝ := (2 * (g : ℝ)) ^ l * g with hG
  have continuous_matrix_eq : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hg1
  have hne_106 : 0 < G := by linarith
  obtain ⟨h_loc_13085, b', hb, hb'⟩ := hfr
  have hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G := by
    intro i J
    have h1 := hwt i J
    have h2 : 1 ≤ Real.exp (Real.log (2 * g) * J.card) :=
      Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _))
    nlinarith [abs_nonneg (c i J : ℝ)]
  set D : ℝ := 16 * l * X with hD
  set A : ℝ := 4 * D with hA
  set Λ : ℝ := 10 ^ 5 * l ^ 2 * X with hΛ
  set h_loc_4196 : ℝ := Real.exp (-(Λ / 2)) with h_loc_477
  set h_loc_23727 : ℝ := Real.exp (-(Λ / 4)) with h_le_8309
  set h_loc_8015 : ℝ := h_loc_23727 / (5 * d * D + 1) with h_arg_13893
  have hD0 : 0 < D := by positivity
  have h_le_3386 : 2 ≤ l := by exact_mod_cast exc_100
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  obtain ⟨h_arg_5316, h_loc_16997⟩ := auxiliary_log_bounds l X d g h_le_3386 hX1 exists_normalized_moment_derivative h_mem_828 hg1 hg3
  obtain ⟨h_arg_9407, h_loc_18716, h_le_4055, h_le_861, h_arg_4577⟩ := exponential_decay_bounds l X d h_le_3386 hX1 exists_normalized_moment_derivative h_mem_828
  have prime_measure_bound_7 := weighted_exponential_error_bound l X d g h_le_3386 hX1 exists_normalized_moment_derivative h_mem_828 hg1 hg3
  obtain ⟨s', h_le_8395, hs'⟩ := h_loc_6413 F (fun i => value_1 sc (c i)) G D h_loc_23727 continuous_matrix_eq ⟨h_loc_13085, b', hb, hb'⟩ h_arg_5316
    (Real.exp_pos _) h_arg_9407
  let S : Set F := {h | integral_family_condition (fun i => value_1 sc (c i)) h ∧
    integral_approximation_condition (fun i => value_1 sc (c i)) ((s' : F) * h) h_loc_8015}
  have h_lt_838 : 0 < h_loc_8015 := by positivity
  obtain ⟨a, ha0, h_loc_16679, haS⟩ := hCD F S D h_loc_23727
      (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * d * G by
      nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)])])
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ Λ from by positivity])) (by
    intro t ht hcard
    obtain ⟨h1, h2⟩ := integral_approximation_finset_sum (s' : F) h_loc_8015 t fun x hx => ht hx
    refine hs' _ h1 (integral_approximation_mono h2 ?_)
    rw [h_arg_13893, mul_div_assoc']
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le)
  have h_loc_7511 : house ((a : 𝓞 F) : F) ≤ Real.exp A := h_loc_16679.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨aeval_mem_span_of_quotient_span, htf, h_arg_4994⟩ := filtered_interpolant F a A ha0 h_loc_7511
  have h_le_5470 : matrix_height_constant F + Real.log (2 * G) ≤ A := h_loc_16997
  obtain ⟨inu_100, hti, h_arg_1214⟩ := finite_point_modification F (fun i => value_1 sc (c i)) G a A continuous_matrix_eq
      ⟨h_loc_13085, b', hb, hb'⟩ ha0 h_loc_7511 h_le_5470
  let s : Fin (l + 1 + 1 + 3 * l + (l + 1)) → 𝓞 F :=
    Fin.append (Fin.append (Fin.append sc (fun _ : Fin 1 => s')) aeval_mem_span_of_quotient_span) inu_100
  let e₁ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    ((Fin.castAddEmb 1).trans (Fin.castAddEmb (3 * l))).trans (Fin.castAddEmb (l + 1))
  let k₂ : Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    Fin.castAdd (l + 1) (Fin.castAdd (3 * l) (Fin.natAdd (l + 1) (0 : Fin 1)))
  let e₃ : Fin (3 * l) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    (Fin.natAddEmb (l + 1 + 1) (m := 3 * l)).trans (Fin.castAddEmb (l + 1))
  let e₄ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) := Fin.natAddEmb (l + 1 + 1 + 3 * l)
  have h_loc_12827 : ∀ j, s (e₁ j) = sc j := fun j => by simp [s, e₁]
  have hsk : s k₂ = s' := by simp [s, k₂]
  have h_loc_13062 : ∀ j, s (e₃ j) = aeval_mem_span_of_quotient_span j := fun j => by simp [s, e₃]
  have h_loc_3152 : ∀ j, s (e₄ j) = inu_100 j := fun j => by simp [s, e₄]
  have hk₂ : ∀ j, e₁ j ≠ k₂ := fun j h => by
    have := congrArg Fin.val h; simp [e₁, k₂] at this; omega
  have hdisj : ∀ i j, e₁ i ≠ e₄ j := fun i j h => by
    have := congrArg Fin.val h; simp [e₁, e₄] at this; omega
  set has_bounded_valuation_representation : ℝ := Real.exp (200 * l * X) with h_le_2196
  have h_le_8686 : 1 ≤ has_bounded_valuation_representation := Real.one_le_exp (by positivity)
  have h_loc_20222 : ∀ i, house ((s i : 𝓞 F) : F) ≤ has_bounded_valuation_representation := by
    have h_diff_62 : 0 ≤ (l : ℝ) * X := by positivity
    have h_le_770 : 2 * X ≤ (l : ℝ) * X := mul_le_mul_of_nonneg_right exc_100 (by linarith only [hX1])
    have complex_linear_part_basis : 3 * X ≤ 200 * (l : ℝ) * X :=
      mul_le_mul_of_nonneg_right (by linarith only [exc_100]) (by linarith only [hX1])
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp only [s, Fin.append_left]
          exact (aev_102 i).1.trans (hg3.trans (Real.exp_le_exp.2 complex_linear_part_basis))
        · simp only [s, Fin.append_left, Fin.append_right]
          exact h_le_8395.trans (Real.exp_le_exp.2 (by simp only [hD]; linarith only [h_diff_62]))
      · simp only [s, Fin.append_left, Fin.append_right]
        refine (htf j).trans ?_
        calc degree_exponential_bound F * Real.exp A ≤ Real.exp X * Real.exp A :=
              mul_le_mul_of_nonneg_right h_ne_zero_1117 (Real.exp_pos _).le
          _ = Real.exp (X + A) := by rw [Real.exp_add]
          _ ≤ has_bounded_valuation_representation := Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [h_le_770, hX1])
    · simp only [s, Fin.append_right]
      exact (hti j).trans (Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [h_diff_62]))
  set C : ℝ := (d : ℝ) ^ 2 * 2 ^ (l + 1) * 8 with hC
  set rational_matrix_bound : ℝ := has_bounded_valuation_representation ^ (l + 1 + 1 + 3 * l + (l + 1)) with h_loc_13571
  refine ⟨l + 1 + 1 + 3 * l + (l + 1), s, by omega, h_loc_20222, ?_⟩
  have analytic_geometry : 0 ≤ C := by positivity
  refine integral_coefficient_estimate_1 s sc e₁ h_loc_12827 c G hne_106 hc b' hb hb' h_loc_4196 C rational_matrix_bound Λ (Real.exp_pos _) analytic_geometry
    (house_period_coordinate_le_pow s has_bounded_valuation_representation h_le_8686 h_loc_20222) ?_ h_loc_18716 hKC h_le_4055 h_le_861
  intro Y ξ η hlt_103 h_le_6294 hξ
  obtain ⟨h, h_loc_13043, h_le_5879⟩ := integral_basis_coefficient_bound s sc e₁ h_loc_12827 c G hne_106 hc b' hb hb' Y ξ η hlt_103 hξ
  have hnd := integral_subset_sum_bound s sc e₁ h_loc_12827 k₂ hk₂ c G hne_106 hc b' hb hb' h_loc_13085 Y ξ η C hlt_103 analytic_geometry hξ h h_le_5879
  rw [hsk] at hnd
  have hS : h ∈ S := ⟨h_loc_13043, integral_approximation_mono hnd (by
    refine le_trans ?_ h_arg_4577
    have hs0 := house_nonneg ((s' : 𝓞 F) : F)
    exact mul_le_mul h_le_6294 (by gcongr)
      (mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg analytic_geometry hs0)))
      (Real.exp_pos _).le)⟩
  have hδ := haS h hS
  have h_loc_11991 : ∀ J, |((Algebra.trace ℚ F (h * (phased_period_coordinate s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤
      η * (1 + C * rational_matrix_bound) := by
    intro J
    have h1 := h_le_5879 ((phased_period_coordinate s ∅ J : 𝓞 F) : F)
    have h2 := hξ J
    have h3 := house_period_coordinate_le_pow s has_bounded_valuation_representation h_le_8686 h_loc_20222 J
    calc _ ≤ |((Algebra.trace ℚ F (h * (phased_period_coordinate s ∅ J : 𝓞 F)) : ℚ) : ℝ) - Y
          ((phased_period_coordinate s ∅ J : 𝓞 F) : F)| +
          |Y ((phased_period_coordinate s ∅ J : 𝓞 F) : F) - ξ J| := abs_sub_le _ _ _
      _ ≤ η * C * rational_matrix_bound + η := by
          exact add_le_add ((abs_sub_comm _ _).le.trans
            (h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hlt_103 analytic_geometry))))
                ((abs_sub_comm _ _).le.trans h2)
      _ = η * (1 + C * rational_matrix_bound) := by ring
  refine ⟨h, integral_family_of_trace_bound h fun x => ?_, h_le_5879⟩
  obtain ⟨m, hm⟩ := integral_tuple_extension s sc e₁ h_loc_12827 aeval_mem_span_of_quotient_span e₃ h_loc_13062 inu_100 e₄ h_loc_3152 hdisj c G hne_106 hc b'
    hb h_loc_13085 h h_loc_13043 ξ (η * (1 + C * rational_matrix_bound)) h_loc_11991 a h_loc_23727 hδ (2 ^ l * (Real.exp A + 2)) rational_matrix_bound
    (Real.exp (10 * l * A)) h_arg_4994 (fun J =>
        (house_period_coordinate_le_pow aeval_mem_span_of_quotient_span has_bounded_valuation_representation h_le_8686 (fun j => h_loc_13062 j ▸ h_loc_20222 (e₃ j)) J).trans
      (pow_le_pow_right₀ h_le_8686 (by omega)))
    h_arg_1214 x
  refine ⟨m, hm.trans (le_trans ?_ prime_measure_bound_7)⟩
  have h_le_7235 : η * (1 + C * rational_matrix_bound) ≤ h_loc_4196 * (1 + C * rational_matrix_bound) :=
    mul_le_mul_of_nonneg_right h_le_6294 (by positivity)
  have h_ne_zero_861 : 0 ≤ Real.exp A := (Real.exp_pos _).le
  gcongr

end w_arith.AllDegreesForm_1
