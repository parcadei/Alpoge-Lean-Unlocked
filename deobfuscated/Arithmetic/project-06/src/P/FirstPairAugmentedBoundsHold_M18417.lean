import P.IntegerLogSizeInfinitePlaceLaws_M20832

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable inv_forty_mul_sixth_power exists_integral_lift_of_integer diagonal_homeomorph level_operator_weight augmented_variable_weight polynomial_size_bound_of_real_parameter packing_parameter_bound_1 weighted_degree)

private lemma house_lt_next_power (hH : integer_log_size_infinite_place_laws) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ exists_polynomial_gl_curve_of_nilpotent q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (exists_polynomial_gl_curve_of_nilpotent q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold exists_polynomial_gl_curve_of_nilpotent
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma log_height_nat_power (hH : integer_log_size_infinite_place_laws) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    lie_hom_of_commutator ((q : 𝓞 F) ^ i) = i * Real.log q := by
  obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ i) 0).2.2.1
  have hc : (((q : 𝓞 F) ^ i : 𝓞 F) : F) = ((q ^ i : ℕ) : F) := by push_cast; rfl
  have hh : house (((q : 𝓞 F) ^ i : 𝓞 F) : F) = (q : ℝ) ^ i := by
    rw [hw, hc, InfinitePlace.map_natCast]; push_cast; rfl
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  rw [lie_hom_of_commutator, hh, max_eq_right h1, Real.log_pow]

private lemma weighted_degree_variable_1 {ι : Type} (w : ι → ℕ) (l : ι) : weighted_degree w (X l : MvPolynomial ι ℤ) = w l := by
  simp [weighted_degree, MvPolynomial.support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem first_pair_augmented_bounds_hold : first_pair_augmented_coordinate_bounds := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c blo_104 hq hη hQ hz hu j a ha
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : (0 : ℝ) < diagonal_homeomorph k := by simp only [diagonal_homeomorph]; push_cast; linarith
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨hlo, hhi⟩ := house_lt_next_power hH hq (hu j)
  have h1 : 1 ≤ house (z (u j) : F) := (hH F (z (u j)) (z (u j))).1 (hu j)
  have h_loc_23710 : lie_hom_of_commutator (z (u j)) = Real.log (house (z (u j) : F)) := by rw [lie_hom_of_commutator, max_eq_right h1]
  have h_loc_6323 : (exists_polynomial_gl_curve_of_nilpotent q (z (u j)) : ℝ) * Real.log q ≤ lie_hom_of_commutator (z (u j)) := by
    rw [h_loc_23710, ← Real.log_pow]; exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) hlo
  have hlt : lie_hom_of_commutator (z (u j)) - exists_polynomial_gl_curve_of_nilpotent q (z (u j)) * Real.log q < Real.log q := by
    rw [h_loc_23710]
    have h2 := Real.log_lt_log (by linarith) hhi
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  obtain ⟨h_le_1280, h_le_4907, h_loc_17262⟩ := hz (u j)
  rcases ha with rfl | rfl
  · simp only [augmented_exponents, augmented_variable_weight_1, augmented_variable_weight, augmented_coordinates, augmented_variable, indexed_variable_family, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have he : 1 / (4 * (diagonal_homeomorph k : ℝ)) * (diagonal_homeomorph k * J) = J / 4 := by field_simp
      rw [he]; nlinarith
    · calc (Q' : ℝ) * (lie_hom_of_commutator (z (u j)) - exists_polynomial_gl_curve_of_nilpotent q (z (u j)) * Real.log q) ≤ Q' * Real.log q :=
            mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
        _ ≤ diagonal_homeomorph k * J := hQ
  · simp only [augmented_exponents, augmented_variable_weight_1, augmented_variable_weight, augmented_coordinates, augmented_variable, indexed_variable_family, Matrix.cons_val_one, Matrix.cons_val_zero, weighted_degree_variable_1]
    have hR : (0 : ℝ) < packing_parameter_bound_1 n k := by simp only [packing_parameter_bound_1]; push_cast; positivity
    have h_loc_1540 : J / (packing_parameter_bound_1 n k * Real.log q) ≤ polynomial_size_bound_of_real_parameter n k q J := Nat.le_ceil _
    have h_loc_15946 : (polynomial_size_bound_of_real_parameter n k q J : ℝ) < J / (packing_parameter_bound_1 n k * Real.log q) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h_le_4696 : (packing_parameter_bound_1 n k : ℝ) * τ (u j) ≤ exists_integral_lift_of_integer n k τ (u j) := Nat.le_ceil _
    have height_ratio_le : J / (packing_parameter_bound_1 n k * Real.log q) * Real.log q = J / packing_parameter_bound_1 n k := by field_simp
    refine ⟨?_, ?_⟩
    · have key : (exists_integral_lift_of_integer n k τ (u j) : ℝ) * level_operator_weight n k * (diagonal_homeomorph k * J) =
          exists_integral_lift_of_integer n k τ (u j) * (J / packing_parameter_bound_1 n k + inv_forty_mul_sixth_power k * J) := by
        unfold level_operator_weight; field_simp
      have hb : (polynomial_size_bound_of_real_parameter n k q J : ℝ) * Real.log q ≤ J / packing_parameter_bound_1 n k + inv_forty_mul_sixth_power k * J := by
        have := mul_lt_mul_of_pos_right h_loc_15946 hlq
        rw [add_mul, height_ratio_le, one_mul] at this; linarith
      rw [key]; push_cast
      rw [mul_comm (polynomial_size_bound_of_real_parameter n k q J : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    · rw [log_height_nat_power hH hq.one_lt.le]
      have h_le_7537 : τ (u j) * J ≤ exists_integral_lift_of_integer n k τ (u j) * (polynomial_size_bound_of_real_parameter n k q J * Real.log q) := by
        have h3 : J / packing_parameter_bound_1 n k ≤ polynomial_size_bound_of_real_parameter n k q J * Real.log q := by
          rw [← height_ratio_le]; exact mul_le_mul_of_nonneg_right h_loc_1540 hlq.le
        have h4 : τ (u j) * J = (packing_parameter_bound_1 n k * τ (u j)) * (J / packing_parameter_bound_1 n k) := by field_simp
        rw [h4]
        exact mul_le_mul h_le_4696 h3 (by positivity) (Nat.cast_nonneg _)
      have hneg : (exists_polynomial_gl_curve_of_nilpotent q (z (u j)) : ℝ) * Real.log q - ((polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ (u j) : ℕ) : ℝ) * Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((exists_polynomial_gl_curve_of_nilpotent q (z (u j)) : ℝ) * Real.log q - ((polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ diagonal_homeomorph k * J := by positivity

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
