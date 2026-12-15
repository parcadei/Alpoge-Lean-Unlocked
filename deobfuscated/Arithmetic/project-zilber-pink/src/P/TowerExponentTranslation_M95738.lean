module
public import P.PolynomialCutoff_M19553
public import P.NormShiftedThetaTermLe_M89665

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex w_arith.AbelianHeights_1.MatrixSummability

variable {g : ℕ}

private theorem abs_lattice_pairing_le {c : ℝ} (hc : 0 < c) (Z : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ)
    (int_109 : ∀ i l, c * |Z i l| ≤ d i) (m k : Fin g → ℤ) (hk : ∀ l, |(k l : ℝ)| ≤ 1) :
    c * |lattice_vector_to_real m ⬝ᵥ Z *ᵥ lattice_vector_to_real k| ≤ g * ∑ i, |(m i : ℝ)| * d i := by
  have inner : ∀ i, c * |∑ l, Z i l * (k l : ℝ)| ≤ g * d i := by
    intro i
    calc c * |∑ l, Z i l * (k l : ℝ)| ≤ c * ∑ l, |Z i l * (k l : ℝ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc.le
      _ = ∑ l, c * |Z i l| * |(k l : ℝ)| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [abs_mul]; ring
      _ ≤ ∑ _l : Fin g, d i := Finset.sum_le_sum fun l _ =>
          (mul_le_of_le_one_right (by positivity) (hk l)).trans (int_109 i l)
      _ = g * d i := by simp
  simp only [dotProduct, mulVec, lattice_vector_to_real]
  calc c * |∑ i, (m i : ℝ) * ∑ l, Z i l * (k l : ℝ)|
      ≤ c * ∑ i, |(m i : ℝ) * ∑ l, Z i l * (k l : ℝ)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc.le
    _ = ∑ i, |(m i : ℝ)| * (c * |∑ l, Z i l * (k l : ℝ)|) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [abs_mul]; ring
    _ ≤ ∑ i, |(m i : ℝ)| * (g * d i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (inner i) (abs_nonneg _)
    _ = g * ∑ i, |(m i : ℝ)| * d i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

private theorem shifted_quadratic_form_lower_bound {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : period_matrix_bound_2 c τ) {M : ℕ} (h_loc_10337 : 4 * g ≤ M * c ^ 2) (m k : Fin g → ℤ)
    (hk : ∀ l, |(k l : ℝ)| ≤ 1) :
    M ^ 2 * c ^ 2 * integer_vector_weight_3 m / 2 ≤ lattice_vector_to_real (k + (M : ℤ) • m) ⬝ᵥ τ.map Complex.im *ᵥ
      lattice_vector_to_real (k + (M : ℤ) • m) - lattice_vector_to_real k ⬝ᵥ τ.map Complex.im *ᵥ lattice_vector_to_real k := by
  set Y := τ.map Complex.im with hY
  have wed_100 : lattice_vector_to_real (k + (M : ℤ) • m) = lattice_vector_to_real k + (M : ℝ) • lattice_vector_to_real m := by
    funext j; simp [lattice_vector_to_real]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : lattice_vector_to_real (k + (M : ℤ) • m) ⬝ᵥ Y *ᵥ lattice_vector_to_real (k + (M : ℤ) • m) - lattice_vector_to_real k ⬝ᵥ Y *ᵥ lattice_vector_to_real k =
      M * (lattice_vector_to_real m ⬝ᵥ Yᵀ *ᵥ lattice_vector_to_real k) + M * (lattice_vector_to_real m ⬝ᵥ Y *ᵥ lattice_vector_to_real k) +
        M ^ 2 * (lattice_vector_to_real m ⬝ᵥ Y *ᵥ lattice_vector_to_real m) := by
    have hX1 : lattice_vector_to_real k ⬝ᵥ Y *ᵥ lattice_vector_to_real m = lattice_vector_to_real m ⬝ᵥ Yᵀ *ᵥ lattice_vector_to_real k := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
    rw [wed_100]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hX1]
    ring
  have has_matrix_derivative_at_ratio : ∀ i, 0 ≤ (τ i i).im := fun i => hc.le.trans (h.1 i)
  have hb1 := abs_lattice_pairing_le hc Yᵀ (fun i => (τ i i).im)
    (fun i l => by simpa [hY, abs_sub_comm] using (h.2.1 l i).trans (min_le_right _ _)) m k hk
  have hb2 := abs_lattice_pairing_le hc Y (fun i => (τ i i).im)
    (fun i l => by simpa [hY] using (h.2.1 i l).trans (min_le_left _ _)) m k hk
  set T := ∑ i, (τ i i).im * lattice_vector_to_real m i ^ 2 with hT
  have hT' : ∑ i, |(m i : ℝ)| * (τ i i).im ≤ T := by
    refine Finset.sum_le_sum fun i _ => ?_
    have : |(m i : ℝ)| ≤ lattice_vector_to_real m i ^ 2 := by
      simp only [lattice_vector_to_real]
      rcases eq_or_ne (m i) 0 with h0 | h0
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ |(m i : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
        rw [← sq_abs]; nlinarith
    nlinarith [has_matrix_derivative_at_ratio i]
  have hQ : c * T ≤ lattice_vector_to_real m ⬝ᵥ Y *ᵥ lattice_vector_to_real m := h.2.2.1 (lattice_vector_to_real m)
  have hTS : c * integer_vector_weight_3 m ≤ T := by
    rw [hT, integer_vector_weight_3, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [lattice_vector_to_real]
    nlinarith [h.1 i, sq_nonneg (m i : ℝ)]
  have adj_101 : 0 ≤ T := le_trans (mul_nonneg hc.le (integer_vector_weight_nonneg_1 m)) hTS
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  have first_period_eq : (0 : ℝ) ≤ M := M.cast_nonneg
  have e1 := abs_le.1 (show |lattice_vector_to_real m ⬝ᵥ Yᵀ *ᵥ lattice_vector_to_real k| ≤ g * T / c by
    rw [le_div_iff₀ hc, mul_comm]; exact hb1.trans (mul_le_mul_of_nonneg_left hT' g.cast_nonneg))
  have e2 := abs_le.1 (show |lattice_vector_to_real m ⬝ᵥ Y *ᵥ lattice_vector_to_real k| ≤ g * T / c by
    rw [le_div_iff₀ hc, mul_comm]; exact hb2.trans (mul_le_mul_of_nonneg_left hT' g.cast_nonneg))
  have key : M ^ 2 * c ^ 3 * integer_vector_weight_3 m / 2 ≤ c * (M * (lattice_vector_to_real m ⬝ᵥ Yᵀ *ᵥ lattice_vector_to_real k) +
      M * (lattice_vector_to_real m ⬝ᵥ Y *ᵥ lattice_vector_to_real k) + M ^ 2 * (lattice_vector_to_real m ⬝ᵥ Y *ᵥ lattice_vector_to_real m)) := by
    have f1 : c * (M * (lattice_vector_to_real m ⬝ᵥ Yᵀ *ᵥ lattice_vector_to_real k)) ≥ -(M * g * T) := by
      have := mul_le_mul_of_nonneg_left e1.1 (mul_nonneg hc.le first_period_eq)
      rw [show c * M * (-(g * T / c)) = -(M * g * T) by field_simp] at this
      linarith
    have f2 : c * (M * (lattice_vector_to_real m ⬝ᵥ Y *ᵥ lattice_vector_to_real k)) ≥ -(M * g * T) := by
      have := mul_le_mul_of_nonneg_left e2.1 (mul_nonneg hc.le first_period_eq)
      rw [show c * M * (-(g * T / c)) = -(M * g * T) by field_simp] at this
      linarith
    have map_ring_bifiltration_exp_mul_exp : c * (M ^ 2 * (lattice_vector_to_real m ⬝ᵥ Y *ᵥ lattice_vector_to_real m)) ≥ M ^ 2 * c * (c * T) := by
      have := mul_le_mul_of_nonneg_left hQ (mul_nonneg hc.le (sq_nonneg (M : ℝ)))
      linarith
    have lie_bracket_matrix_intertwine : 2 * (M * g * T) ≤ M ^ 2 * c ^ 2 * T / 2 := by
      have := mul_le_mul_of_nonneg_right h_loc_10337 (mul_nonneg first_period_eq adj_101)
      nlinarith
    have bracket_eq_zero_of_fixed : M ^ 2 * c ^ 3 * integer_vector_weight_3 m ≤ M ^ 2 * c ^ 2 * T := by
      have := mul_le_mul_of_nonneg_left hTS (mul_nonneg (sq_nonneg (M : ℝ)) (sq_nonneg c))
      nlinarith
    nlinarith
  rw [show M ^ 2 * c ^ 3 * integer_vector_weight_3 m / 2 = c * (M ^ 2 * c ^ 2 * integer_vector_weight_3 m / 2) by ring] at key
  exact le_of_mul_le_mul_left key hc

private theorem exponential_tail_bound {a : ℝ} (ha : 0 < a) {M S : ℝ} (hM : 1 ≤ M) (hS : 1 ≤ S) :
    M ^ 2 * S * Real.exp (-(a * (M ^ 2 * S))) ≤
      2 * Real.exp a / (a ^ 2 * M ^ 2) * (S * Real.exp (-(a * S))) := by
  have h1 : Real.exp (-(a * (M ^ 2 * S))) ≤
      Real.exp a * Real.exp (-(a * M ^ 2)) * Real.exp (-(a * S)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have : 0 ≤ (M ^ 2 - 1) * (S - 1) := mul_nonneg (by nlinarith) (by linarith)
    nlinarith
  have h2 : M ^ 2 * Real.exp (-(a * M ^ 2)) ≤ 2 / (a ^ 2 * M ^ 2) := by
    have hf := Real.pow_div_factorial_le_exp (a * M ^ 2) (by positivity) 2
    norm_num at hf
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith
  have hS0 : 0 ≤ S * Real.exp (-(a * S)) := by positivity
  calc M ^ 2 * S * Real.exp (-(a * (M ^ 2 * S)))
      ≤ M ^ 2 * S * (Real.exp a * Real.exp (-(a * M ^ 2)) * Real.exp (-(a * S))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.exp a * (M ^ 2 * Real.exp (-(a * M ^ 2))) * (S * Real.exp (-(a * S))) := by ring
    _ ≤ Real.exp a * (2 / (a ^ 2 * M ^ 2)) * (S * Real.exp (-(a * S))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hS0
    _ = _ := by ring

private theorem tower_exponent_translation {M : ℕ} (hM : 0 < M) (k : Fin g → ℤ) :
    Function.Injective fun m : Fin g → ℤ => k + (M : ℤ) • m := by
  intro m m' hm
  funext j
  have := congrFun hm j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at this
  exact mul_left_cancel₀ (by exact_mod_cast hM.ne') this

private theorem nonzero_integer_vector_weight_ge_one {m : Fin g → ℤ} (hm : m ≠ 0) : 1 ≤ integer_vector_weight_3 m := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(m j : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
  have := sq_coord_le_weight m j
  rw [← sq_abs] at this
  nlinarith

private theorem shifted_vector_weight_upper_bound {M : ℕ} (k m : Fin g → ℤ) (hk : ∀ l, |(k l : ℝ)| ≤ 1) :
    integer_vector_weight_3 (k + (M : ℤ) • m) ≤ 2 * g + 2 * M ^ 2 * integer_vector_weight_3 m := by
  have h : ∀ j, (((k + (M : ℤ) • m) j : ℤ) : ℝ) ^ 2 ≤ 2 + 2 * M ^ 2 * ((m j : ℝ)) ^ 2 := by
    intro j
    have valuation_condition_of_analytic_hypotheses : ((k j : ℝ)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hk j, abs_nonneg (k j : ℝ)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast]
    nlinarith [sq_nonneg ((k j : ℝ) - M * m j)]
  calc integer_vector_weight_3 (k + (M : ℤ) • m) ≤ ∑ j : Fin g, (2 + 2 * M ^ 2 * ((m j : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun j _ => h j
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, integer_vector_weight_3]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem quadratic_phase_series_summable {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : period_matrix_bound_2 c τ) (C : ℂ) (t : Option (upper_triangular_indices g)) :
    Summable fun n => quadratic_coordinate_factor t n * (quadratic_phase τ n * C) := by
  have ha : 0 < Real.pi * c ^ 2 := by positivity
  refine Summable.of_norm_bounded
    (((summable_integer_vector_weight 0 ha).add (summable_integer_vector_weight 1 ha)).mul_right ‖C‖) fun n => ?_
  have hg : ‖quadratic_phase τ n‖ ≤ Real.exp (-(Real.pi * c ^ 2 * integer_vector_weight_3 n)) := by
    simpa [norm_lattice_phase] using norm_shifted_theta_term_le hc h (M := 1) 0 n
  rw [norm_mul, norm_mul]
  calc ‖quadratic_coordinate_factor t n‖ * (‖quadratic_phase τ n‖ * ‖C‖)
      ≤ (1 + integer_vector_weight_3 n) * (Real.exp (-(Real.pi * c ^ 2 * integer_vector_weight_3 n)) * ‖C‖) :=
        mul_le_mul (norm_quadratic_factor_le t n) (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
          (by positivity) (by linarith [integer_vector_weight_nonneg_1 n])
    _ = _ := by ring

private theorem theta_moment_error_bound {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : period_matrix_bound_2 c τ) {M : ℕ} (hM1 : 1 ≤ M) (h_loc_10337 : 4 * g ≤ M * c ^ 2) (k : Fin g → ℤ)
    (hk : ∀ l, |(k l : ℝ)| ≤ 1) (t : Option (upper_triangular_indices g)) :
    ‖theta_derivative_factor M τ k t - quadratic_coordinate_factor t k‖ ≤ (2 * g + 3) * (2 * Real.exp (Real.pi * c ^ 2 / 2) /
      ((Real.pi * c ^ 2 / 2) ^ 2 * M ^ 2)) *
        ∑' m : Fin g → ℤ, integer_vector_weight_3 m ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * integer_vector_weight_3 m)) := by
  set a := Real.pi * c ^ 2 / 2 with h_arg_1638
  have ha : 0 < a := by positivity
  set C : ℂ := cexp (-(Real.pi * I * (complex_lattice_vector_1 k ⬝ᵥ τ *ᵥ complex_lattice_vector_1 k))) with hC
  have hsum : Summable fun m : Fin g → ℤ =>
      quadratic_coordinate_factor t (k + (M : ℤ) • m) * (quadratic_phase τ (k + (M : ℤ) • m) * C) :=
    (quadratic_phase_series_summable hc h C t).comp_injective (tower_exponent_translation (M := M) (by omega) k)
  have h_loc_21332 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  rw [theta_derivative_factor, ← hC, hsum.tsum_eq_add_tsum_ite 0]
  have h0 : quadratic_phase τ k * C = 1 := by
    rw [quadratic_phase, hC, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [smul_zero, add_zero, h0, mul_one, add_sub_cancel_left]
  refine tsum_of_norm_bounded ((summable_integer_vector_weight 1 ha).hasSum.mul_left _) fun m => ?_
  split_ifs with hm
  · rw [norm_zero]
    have : 0 ≤ integer_vector_weight_3 m ^ 1 * Real.exp (-(a * integer_vector_weight_3 m)) := by
      have := integer_vector_weight_nonneg_1 m; positivity
    positivity
  · have hS := nonzero_integer_vector_weight_ge_one hm
    have hnorm : ‖quadratic_phase τ (k + (M : ℤ) • m) * C‖ ≤ Real.exp (-(a * (M ^ 2 * integer_vector_weight_3 m))) := by
      rw [norm_mul, quadratic_phase_norm_formula, hC, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
      have twisted_real_part_cosine_bound : (-(Real.pi * I * (complex_lattice_vector_1 k ⬝ᵥ τ *ᵥ complex_lattice_vector_1 k))).re =
          Real.pi * (lattice_vector_to_real k ⬝ᵥ τ.map Complex.im *ᵥ lattice_vector_to_real k) := by
        rw [← im_lattice_quadratic_form]; simp [Complex.mul_re]
      rw [twisted_real_part_cosine_bound]
      have := shifted_quadratic_form_lower_bound hc h h_loc_10337 m k hk
      rw [h_arg_1638]
      nlinarith [Real.pi_pos]
    have exists_mvpolynomial_of_bivariate : ‖quadratic_coordinate_factor t (k + (M : ℤ) • m)‖ ≤ (2 * g + 3) * (M ^ 2 * integer_vector_weight_3 m) := by
      have h1 := norm_quadratic_factor_le t (k + (M : ℤ) • m)
      have h2 := shifted_vector_weight_upper_bound (M := M) k m hk
      have h3 : 1 ≤ (M : ℝ) ^ 2 * integer_vector_weight_3 m := by nlinarith
      have h4 : (0 : ℝ) ≤ g := g.cast_nonneg
      nlinarith
    rw [norm_mul]
    calc ‖quadratic_coordinate_factor t (k + (M : ℤ) • m)‖ * ‖quadratic_phase τ (k + (M : ℤ) • m) * C‖
        ≤ (2 * g + 3) * (M ^ 2 * integer_vector_weight_3 m) * Real.exp (-(a * (M ^ 2 * integer_vector_weight_3 m))) :=
          mul_le_mul exists_mvpolynomial_of_bivariate hnorm (norm_nonneg _) (by positivity)
      _ = (2 * g + 3) * ((M : ℝ) ^ 2 * integer_vector_weight_3 m * Real.exp (-(a * (M ^ 2 * integer_vector_weight_3 m)))) := by ring
      _ ≤ (2 * g + 3) *
            (2 * Real.exp a / (a ^ 2 * M ^ 2) * (integer_vector_weight_3 m * Real.exp (-(a * integer_vector_weight_3 m)))) :=
          mul_le_mul_of_nonneg_left (exponential_tail_bound ha h_loc_21332 hS) (by positivity)
      _ = _ := by ring

private def quadratic_differences (F : (Fin g → ℤ) → ℂ) : Option (upper_triangular_indices g) → ℂ
  | none => F 0
  | some p => if p.1.1 = p.1.2 then F (Pi.single p.1.1 1) - F 0 else
      F (Pi.single p.1.1 1 + Pi.single p.1.2 1) - F (Pi.single p.1.1 1) - F (Pi.single p.1.2 1) +
        F 0

private theorem quadratic_differences_commute_with_sum {β : Type} [Fintype β] (w : (Fin g → ℤ) → β → ℂ) (R : β → ℂ)
    (s : Option (upper_triangular_indices g)) :
    ∑ b, quadratic_differences (fun k => w k b) s * R b = quadratic_differences (fun k => ∑ b, w k b * R b) s := by
  cases s with
  | none => rfl
  | some p =>
    simp only [quadratic_differences]
    split_ifs
    · simp [sub_mul, Finset.sum_sub_distrib]
    · simp [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem abs_single_one_le_one (i l : Fin g) : |((Pi.single i 1 : Fin g → ℤ) l : ℝ)| ≤ 1 := by
  by_cases h : l = i
  · subst h; simp
  · simp [h]

private theorem quadratic_difference_error_bound (F G : (Fin g → ℤ) → ℂ) {ε : ℝ}
    (hFG : ∀ k : Fin g → ℤ, (∀ l, |(k l : ℝ)| ≤ 1) → ‖F k - G k‖ ≤ ε)
    (s : Option (upper_triangular_indices g)) : ‖quadratic_differences F s - quadratic_differences G s‖ ≤ 4 * ε := by
  have h0 := hFG 0 (fun l => by simp)
  have hε : 0 ≤ ε := (norm_nonneg _).trans h0
  cases s with
  | none => simp only [quadratic_differences]; linarith
  | some p =>
    have h1 := hFG _ (abs_single_one_le_one p.1.1)
    simp only [quadratic_differences]
    split_ifs with hp
    · calc ‖F (Pi.single p.1.1 1) - F 0 - (G (Pi.single p.1.1 1) - G 0)‖
          = ‖(F (Pi.single p.1.1 1) - G (Pi.single p.1.1 1)) - (F 0 - G 0)‖ := by ring_nf
        _ ≤ ε + ε := (norm_sub_le _ _).trans (add_le_add h1 h0)
        _ ≤ 4 * ε := by linarith
    · have h2 := hFG _ (abs_single_one_le_one p.1.2)
      have h3 := hFG (Pi.single p.1.1 1 + Pi.single p.1.2 1) fun l => by
        by_cases hl : l = p.1.1
        · subst hl; simp [hp]
        · by_cases hl' : l = p.1.2
          · subst hl'; simp [hl]
          · simp [hl, hl']
      set x : Fin g → ℤ := Pi.single p.1.1 1 + Pi.single p.1.2 1
      calc ‖F x - F (Pi.single p.1.1 1) - F (Pi.single p.1.2 1) + F 0 -
            (G x - G (Pi.single p.1.1 1) - G (Pi.single p.1.2 1) + G 0)‖
          = ‖(F x - G x) - (F (Pi.single p.1.1 1) - G (Pi.single p.1.1 1)) -
              (F (Pi.single p.1.2 1) - G (Pi.single p.1.2 1)) + (F 0 - G 0)‖ := by ring_nf
        _ ≤ ε + ε + ε + ε := by
            refine (norm_add_le _ _).trans (add_le_add ?_ h0)
            refine (norm_sub_le _ _).trans (add_le_add ?_ h2)
            exact (norm_sub_le _ _).trans (add_le_add h3 h1)
        _ = 4 * ε := by ring

private theorem quadratic_differences_dual_basis (s t : Option (upper_triangular_indices g)) :
    quadratic_differences (fun k => quadratic_coordinate_factor t k) s = if s = t then 1 else 0 := by
  cases s with
  | none =>
    cases t with
    | none => simp [quadratic_differences, quadratic_coordinate_factor]
    | some q => simp [quadratic_differences, quadratic_coordinate_factor]
  | some p =>
    obtain ⟨⟨i, j⟩, hij⟩ := p
    cases t with
    | none =>
      simp only [quadratic_differences, quadratic_coordinate_factor, Option.elim]
      split_ifs <;> simp_all
    | some q =>
      obtain ⟨⟨i', j'⟩, hij'⟩ := q
      simp only [quadratic_differences, quadratic_coordinate_factor, Option.elim, Option.some.injEq, Subtype.mk.injEq,
        Prod.mk.injEq]
      by_cases h : i = j
      · subst h
        by_cases h1 : i' = i <;> by_cases h2 : j' = i <;>
          simp [h1, h2] <;> order
      · simp only [h, ite_false]
        have hlt : i < j := lt_of_le_of_ne hij h
        by_cases h1 : i' = i <;> by_cases h2 : j' = j <;> by_cases h3 : i' = j <;>
          by_cases h4 : j' = i <;> simp [h1, h2, h3, h4, h, Ne.symm h] <;>
          order

private theorem exists_minor_ne_zero_of_det_mul {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    (R : β → ι → ℂ) (A : ι → β → ℂ)
    (h : (Matrix.of fun s t => ∑ b, A s b * R b t).det ≠ 0) :
    ∃ f : ι → β, (Matrix.of fun s t => R (f s) t).det ≠ 0 := by
  by_contra! hcon
  apply h
  have hrows : (Matrix.of fun s t => ∑ b, A s b * R b t) = fun s => ∑ b, A s b • R b := by
    funext s t
    simp [Finset.sum_apply]
  rw [hrows]
  change Matrix.detRowAlternating (fun s => ∑ b, A s b • R b) = 0
  have h1 := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap.map_sum
    (fun s b => A s b • R b)
  simp only [AlternatingMap.coe_multilinearMap] at h1
  rw [h1]
  refine Finset.sum_eq_zero fun r _ => ?_
  have h2 := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap.map_smul_univ
    (fun s => A s (r s)) (fun s => R (r s))
  simp only [AlternatingMap.coe_multilinearMap] at h2
  have h3 : Matrix.detRowAlternating (fun s => R (r s)) = 0 := hcon r
  rw [h2, h3, smul_zero]

theorem real_polynomial_coordinates :
    RealPolynomialCoordinates.polynomial_uniformity := by
  intro g c hc M hM τ _ h_loc_10644
  classical
  set a := Real.pi * c ^ 2 / 2 with h_arg_1638
  have ha : 0 < a := by positivity
  set K := ∑' m : Fin g → ℤ, integer_vector_weight_3 m ^ 1 * Real.exp (-(a * integer_vector_weight_3 m)) with hK
  have hK0 : 0 ≤ K := tsum_nonneg fun m => by have := integer_vector_weight_nonneg_1 m; positivity
  have h_loc_5 : K = RealPolynomialCoordinates.polynomial_growth_constant g c := by
    simp only [hK, RealPolynomialCoordinates.polynomial_growth_constant, pow_one, integer_vector_weight_3, h_arg_1638]
  set D := (2 * g + 3) * (2 * Real.exp a / a ^ 2) * K with hD
  have hD0 : 0 ≤ D := by positivity
  set N := Fintype.card (Option (upper_triangular_indices g)) with hN
  set M₁ := RealPolynomialCoordinates.polynomial_degree_threshold g c with h_arg_339
  have h_loc_9611 : M₁ = ⌊4 * g / c ^ 2 + 4 * (N + 1) * D + 1⌋₊ + 1 := by
    rw [h_arg_339, RealPolynomialCoordinates.polynomial_degree_threshold, hD, h_loc_5, h_arg_1638, hN]
  have hM₁ : 4 * g / c ^ 2 + 4 * (N + 1) * D + 1 < (M₁ : ℝ) := by
    rw [h_loc_9611]
    exact_mod_cast Nat.lt_floor_add_one _
  have hMr : (M₁ : ℝ) ≤ M := by exact_mod_cast hM
  have mem_bot_of_is_algebraic : 0 ≤ 4 * (g : ℝ) / c ^ 2 := by positivity
  have h_loc_9999 : 0 ≤ 4 * ((N : ℝ) + 1) * D := by positivity
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have first_period_eq : 0 < M := by exact_mod_cast (show (0 : ℝ) < M by linarith)
  have h_loc_10337 : 4 * (g : ℝ) ≤ M * c ^ 2 := by
    have : 4 * (g : ℝ) / c ^ 2 ≤ M := by linarith
    rwa [div_le_iff₀ (by positivity)] at this
  set ε := D / M with hε
  have hε0 : 0 ≤ ε := by positivity
  have h_lt_168 : 4 * ε * (N + 1) < 1 := by
    rw [hε, show 4 * (D / M) * (N + 1) = 4 * (N + 1) * D / M by ring, div_lt_one (by linarith)]
    linarith
  set A : Matrix (Option (upper_triangular_indices g)) (Option (upper_triangular_indices g)) ℂ :=
    Matrix.of fun s t => ∑ b, quadratic_differences (fun k => theta_summand_of_integer_and_residue_vectors M τ k b) s * theta_period_coordinate first_period_eq τ b t
    with hA
  have hentry : ∀ s t, ‖A s t - (if s = t then 1 else 0)‖ ≤ 4 * ε := by
    intro s t
    rw [hA, Matrix.of_apply, quadratic_differences_commute_with_sum, ← quadratic_differences_dual_basis]
    refine quadratic_difference_error_bound _ _ (fun k hk => ?_) s
    rw [period_matrix_product_entry hc h_loc_10644 first_period_eq]
    refine (theta_moment_error_bound hc h_loc_10644 (by exact_mod_cast first_period_eq) h_loc_10337 k hk t).trans ?_
    have h_loc_10984 : (M : ℝ) ≤ M ^ 2 := by nlinarith
    calc _ = D / (M : ℝ) ^ 2 := by
          simp only [hD, hK, h_arg_1638]
          field_simp
      _ ≤ ε := div_le_div_of_nonneg_left hD0 (by positivity) h_loc_10984
  have dif_105 : A.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun s => ?_
    have hoff : ∀ t ∈ Finset.univ.erase s, ‖A s t‖ ≤ 4 * ε := by
      intro t ht
      have := hentry s t
      have eva_108 : s ≠ t := (Finset.ne_of_mem_erase ht).symm
      simpa only [eva_108, ite_false, sub_zero] using this
    have hdiag : 1 - 4 * ε ≤ ‖A s s‖ := by
      have := hentry s s
      simp only [ite_true] at this
      have h2 := norm_sub_norm_le (1 : ℂ) (A s s)
      rw [norm_sub_rev] at this
      simp only [norm_one] at h2
      linarith
    calc ∑ t ∈ Finset.univ.erase s, ‖A s t‖ ≤ ∑ _t ∈ Finset.univ.erase s, 4 * ε :=
          Finset.sum_le_sum hoff
      _ = (N - 1 : ℝ) * (4 * ε) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), nsmul_eq_mul,
            Finset.card_univ, ← hN]
          have : 1 ≤ N := Fintype.card_pos
          push_cast [this]
          ring
      _ < 1 - 4 * ε := by nlinarith
      _ ≤ ‖A s s‖ := hdiag
  obtain ⟨f, hf⟩ := exists_minor_ne_zero_of_det_mul (fun b t => theta_period_coordinate first_period_eq τ b t)
    (fun s b => quadratic_differences (fun k => theta_summand_of_integer_and_residue_vectors M τ k b) s) dif_105
  exact ⟨fun s => (residue_vector_3 first_period_eq, f s), hf⟩

end w_arith.AbelianHeights_1
