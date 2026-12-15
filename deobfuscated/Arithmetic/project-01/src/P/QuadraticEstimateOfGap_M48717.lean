import P.IntegerLogSizeInfinitePlaceLaws_M20832

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 inv_forty_mul_sixth_power exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)

private theorem number_field_error_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ exists_nonneg_error_bound F := by
  unfold exists_nonneg_error_bound; positivity

private theorem house_between_powers (hH : integer_log_size_infinite_place_laws) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ exists_polynomial_gl_curve_of_nilpotent q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (exists_polynomial_gl_curve_of_nilpotent q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have hfl : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
  constructor
  · have h2 := Nat.pow_log_le_self q (Nat.one_le_iff_ne_zero.mp hfl)
    have h3 : ((q ^ exists_polynomial_gl_curve_of_nilpotent q x : ℕ) : ℝ) ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3.trans (Nat.floor_le (by linarith))
  · have h2 := Nat.lt_pow_succ_log_self hq.one_lt ⌊house (x : F)⌋₊
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (exists_polynomial_gl_curve_of_nilpotent q x + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem log_height_sub_mul_log_le {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ} (hq : 1 ≤ q)
    (hB : 1 ≤ B) (h : house (y : F) ≤ B * (q : ℝ) ^ m) : lie_hom_of_commutator y - m * Real.log q ≤ Real.log B := by
  have hqm : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hq)
  have hmax : max 1 (house (y : F)) ≤ B * (q : ℝ) ^ m := max_le (by nlinarith) h
  have h2 := Real.log_le_log (lt_max_of_lt_left one_pos) hmax
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h2
  simp only [w_arith.translated_modular_norm.lie_hom_of_commutator]
  linarith

private theorem quadratic_estimate_of_gap {Q' : ℕ} {x L J : ℝ} (hx : x ≤ L) (hL : Q' * L ≤ J) : Q' * x ≤ J :=
  (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hL

theorem gap_number_field_polynomial_condition : last_pair_augmented_coordinate_bounds := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c blo_104 hq h_arg_1432 _ h_loc_16921 hz h_loc_19390 h_loc_874 j a ha
  set x := z (u j)
  set i := exists_polynomial_gl_curve_of_nilpotent q x
  have hx : x ≠ 0 := (h_loc_19390 j).1
  have hk : (0 : ℝ) < diagonal_homeomorph k := by
    have : 0 < k := lt_of_lt_of_le hn hnk
    unfold diagonal_homeomorph; push_cast; positivity
  have h_loc_3603 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hr0 := number_field_error_nonneg F
  have hB : (1 : ℝ) ≤ 3 + exists_nonneg_error_bound F := by linarith
  obtain ⟨h_mem_1918, h_loc_19931⟩ := house_between_powers hH hq hx
  rcases ha with rfl | rfl
  ·
    have hden : (augmented_exponents (s := s) n k q J τ z u (augmented_variable j () 2) : ℝ) = i + 1 := by
      show ((exists_polynomial_gl_curve_of_nilpotent q (z (u j)) + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have h_loc_6126 : augmented_variable_weight_1 (s := s) n k τ u (augmented_variable j () 2) * (diagonal_homeomorph k * J) = (1 / 4 + inv_forty_mul_sixth_power k) * J := by
      show (1 / 4 + inv_forty_mul_sixth_power k) / (diagonal_homeomorph k : ℝ) * (diagonal_homeomorph k * J) = _
      field_simp
    rw [hden, h_loc_6126]
    constructor
    · have h1 : (i : ℝ) * Real.log q ≤ lie_hom_of_commutator x := by
        rw [← Real.log_pow]
        simp only [w_arith.translated_modular_norm.lie_hom_of_commutator]
        exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) (h_mem_1918.trans (le_max_right _ _))
      obtain ⟨hl, -, hτ⟩ := hz (u j)
      have : τ (u j) * J ≤ 1 / 4 * J := mul_le_mul_of_nonneg_right hτ blo_104.le
      nlinarith
    · refine quadratic_estimate_of_gap ?_ h_loc_16921
      have hnum : augmented_coordinates (s := s) n k q J z u c (augmented_variable j () 2) =
          (q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + i + 1) - c j * x := rfl
      rw [hnum]
      have hcast : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine log_height_sub_mul_log_le hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + i + 1) - c j * x) 1).2.2.1
      rw [hw]
      calc w (((q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ exists_nonneg_error_bound F * w (x : F) := h_loc_874 j w
        _ ≤ exists_nonneg_error_bound F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ exists_nonneg_error_bound F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left h_loc_19931.le hr0
        _ ≤ (3 + exists_nonneg_error_bound F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (augmented_exponents (s := s) n k q J τ z u (augmented_variable j () 3) : ℝ) = polynomial_size_bound_of_real_parameter n k q J + 1 := by
      show ((polynomial_size_bound_of_real_parameter n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have h_loc_6126 : augmented_variable_weight_1 (s := s) n k τ u (augmented_variable j () 3) * (diagonal_homeomorph k * J) = (1 / (packing_parameter_bound_1 n k : ℝ) + 2 * inv_forty_mul_sixth_power k) * J := by
      show (1 / (packing_parameter_bound_1 n k : ℝ) + 2 * inv_forty_mul_sixth_power k) / (diagonal_homeomorph k : ℝ) * (diagonal_homeomorph k * J) = _
      field_simp
    rw [hden, h_loc_6126]
    constructor
    · have hr : (0 : ℝ) < packing_parameter_bound_1 n k := by
        have : 0 < k := lt_of_lt_of_le hn hnk
        unfold packing_parameter_bound_1; push_cast; positivity
      have hc := Nat.ceil_lt_add_one (div_nonneg blo_104.le (mul_pos hr h_loc_3603).le)
      have h1 : (polynomial_size_bound_of_real_parameter n k q J : ℝ) * Real.log q < J / packing_parameter_bound_1 n k + Real.log q := by
        have h2 := mul_lt_mul_of_pos_right hc h_loc_3603
        have h3 : J / ((packing_parameter_bound_1 n k : ℝ) * Real.log q) * Real.log q = J / packing_parameter_bound_1 n k := by
          field_simp
        unfold polynomial_size_bound_of_real_parameter; nlinarith
      have h4 : J / (packing_parameter_bound_1 n k : ℝ) = 1 / packing_parameter_bound_1 n k * J := by ring
      nlinarith
    · refine quadratic_estimate_of_gap ?_ h_loc_16921
      have hnum : augmented_coordinates (s := s) n k q J z u c (augmented_variable j () 3) = c j := rfl
      rw [hnum]
      have hcast : ((polynomial_size_bound_of_real_parameter n k q J : ℝ) + 1) = ((polynomial_size_bound_of_real_parameter n k q J + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine log_height_sub_mul_log_le hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F (c j) 1).2.2.1
      rw [hw, ← w.norm_embedding_eq]
      set e := w.embedding
      have hU : 0 < ‖e (x : F)‖ := by
        rw [norm_pos_iff, map_ne_zero]
        exact_mod_cast hx
      have hbx : house (x : F) ≤ 3 * ‖e (x : F)‖ := (h_loc_19390 j).2 e
      have hsx : ‖e ((((q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤ exists_nonneg_error_bound F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact h_loc_874 j w
      have local_valuation_transfer_of_variable_family : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (polynomial_size_bound_of_real_parameter n k q J + i + 1) - e ((((q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have height_bound_prod : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (polynomial_size_bound_of_real_parameter n k q J + 1) * (3 * ‖e (x : F)‖) + exists_nonneg_error_bound F * ‖e (x : F)‖ := by
        rw [← norm_mul, local_valuation_transfer_of_variable_family]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (polynomial_size_bound_of_real_parameter n k q J + i + 1) = (q : ℝ) ^ (polynomial_size_bound_of_real_parameter n k q J + 1) * (q : ℝ) ^ i := by ring
        have tan_101 : (0 : ℝ) ≤ (q : ℝ) ^ (polynomial_size_bound_of_real_parameter n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (h_mem_1918.trans hbx) tan_101
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (polynomial_size_bound_of_real_parameter n k q J + 1) * 3 + exists_nonneg_error_bound F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤ ((q : ℝ) ^ (polynomial_size_bound_of_real_parameter n k q J + 1) * 3 + exists_nonneg_error_bound F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ (q : ℝ) ^ (polynomial_size_bound_of_real_parameter n k q J + 1) := one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
