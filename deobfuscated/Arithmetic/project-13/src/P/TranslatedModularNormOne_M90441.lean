import P.NumberFieldPolynomialBoundHolds_M85750

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open NumberField Module
open w_arith.E.finsupp_integer_weight_compatibility (trace_projected_ad_mul_ad diagonal_homeomorph inv_forty_mul_sixth_power)

namespace PrimeSpecialization

theorem log_le_tangent (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

theorem log_product_le_threshold (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have h_loc_24386 : 0 < X := by nlinarith
  have h1 := log_le_tangent X (2 * a) h_loc_24386 (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith

theorem mul_log_prime_le (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have h_loc_24386 : 0 < X := by nlinarith
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log tan_101 hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := log_product_le_threshold a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith

theorem log_bound_le_degree_discriminant (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ log_discriminant F) :
    Real.log (3 + exists_nonneg_error_bound F) ≤ 4 * (1 + Real.log (finrank ℚ F) + log_discriminant F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + exists_nonneg_error_bound F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F) := by
    unfold exists_nonneg_error_bound
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have exh_100 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + exists_nonneg_error_bound F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)) :=
        Real.log_le_log (by unfold exists_nonneg_error_bound; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + log_discriminant F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + log_discriminant F) := by linarith

end PrimeSpecialization

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (packing_parameter_bound_1 inv_forty_mul_sixth_power diagonal_homeomorph exists_integral_lift_of_integer level_operator_weight polynomial_size_bound_of_real_parameter)

private theorem packing_parameter_pos {n k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < packing_parameter_bound_1 n k := by
  unfold packing_parameter_bound_1
  have : 0 < 4 * (n + 1) * k ^ 2 := by positivity
  exact_mod_cast this

private theorem level_weight_mul_scale {n k : ℕ} (hk : 1 ≤ k) (J : ℝ) :
    level_operator_weight n k * (diagonal_homeomorph k * J) = (1 / (packing_parameter_bound_1 n k : ℝ) + inv_forty_mul_sixth_power k) * J := by
  have hs : (diagonal_homeomorph k : ℝ) ≠ 0 := by
    unfold diagonal_homeomorph
    have : 0 < 4 * k := by omega
    exact_mod_cast this.ne'
  unfold level_operator_weight
  field_simp

private theorem div_packing_le_size_mul_log {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (J : ℝ) :
    J / (packing_parameter_bound_1 n k : ℝ) ≤ polynomial_size_bound_of_real_parameter n k q J * Real.log q := by
  have hr := packing_parameter_pos (n := n) hk
  have h := Nat.le_ceil (J / ((packing_parameter_bound_1 n k : ℝ) * Real.log q))
  unfold polynomial_size_bound_of_real_parameter
  rw [div_le_iff₀ hr]
  rw [div_le_iff₀ (mul_pos hr hL)] at h
  nlinarith

private theorem polynomial_size_log_bound {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) {J : ℝ} (blo_104 : 0 < J)
    (hq : Real.log q ≤ inv_forty_mul_sixth_power k * J) : polynomial_size_bound_of_real_parameter n k q J * Real.log q ≤ (1 / (packing_parameter_bound_1 n k : ℝ) + inv_forty_mul_sixth_power k) * J := by
  have hr := packing_parameter_pos (n := n) hk
  have h := Nat.ceil_lt_add_one (div_nonneg blo_104.le (mul_pos hr hL).le)
  unfold polynomial_size_bound_of_real_parameter
  have e : J / ((packing_parameter_bound_1 n k : ℝ) * Real.log q) * Real.log q = 1 / (packing_parameter_bound_1 n k : ℝ) * J := by
    field_simp
  nlinarith

private theorem translated_modular_norm_one {F : Type} [Field F] [NumberField F] : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  simp [lie_hom_of_commutator, h]

theorem augmented_coordinate_log_bounds : augmented_coordinate_log_bound := by
  intro F _ _ ι n s k hn hnk Q' J z u τ q c blo_104 hqp hq hz
  have hk : 1 ≤ k := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
  have hr := packing_parameter_pos (n := n) hk
  have height_linear_forms_le := polynomial_size_log_bound (n := n) hk hL blo_104 hq
  have hei_109 := div_packing_le_size_mul_log (n := n) hk hL J
  have aev_102 : (0 : ℝ) ≤ diagonal_homeomorph k * J := by positivity
  have hT := level_weight_mul_scale (n := n) hk J
  refine ⟨fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · show (polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ l : ℕ) * Real.log q ≤ (exists_integral_lift_of_integer n k τ l * level_operator_weight n k) * (diagonal_homeomorph k * J)
    push_cast
    rw [mul_assoc (exists_integral_lift_of_integer n k τ l : ℝ) (level_operator_weight n k), hT]
    have : (0 : ℝ) ≤ exists_integral_lift_of_integer n k τ l := Nat.cast_nonneg _
    nlinarith
  · show (Q' : ℝ) * (lie_hom_of_commutator (z l) - ((polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ l : ℕ) : ℝ) * Real.log q) ≤ diagonal_homeomorph k * J
    have h_le_4696 : (packing_parameter_bound_1 n k : ℝ) * τ l ≤ exists_integral_lift_of_integer n k τ l := Nat.le_ceil _
    have h1 : τ l * J ≤ exists_integral_lift_of_integer n k τ l * (J / (packing_parameter_bound_1 n k : ℝ)) := by
      rw [mul_div_assoc']
      rw [le_div_iff₀ hr]
      nlinarith
    have h2 : (exists_integral_lift_of_integer n k τ l : ℝ) * (J / (packing_parameter_bound_1 n k : ℝ)) ≤ exists_integral_lift_of_integer n k τ l * (polynomial_size_bound_of_real_parameter n k q J * Real.log q) :=
      mul_le_mul_of_nonneg_left hei_109 (Nat.cast_nonneg _)
    have hneg : lie_hom_of_commutator (z l) - ((polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ l : ℕ) : ℝ) * Real.log q ≤ 0 := by
      push_cast
      nlinarith [(hz l).1]
    have : (Q' : ℝ) * (lie_hom_of_commutator (z l) - ((polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ l : ℕ) : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
    linarith
  · show (polynomial_size_bound_of_real_parameter n k q J : ℝ) * Real.log q ≤ level_operator_weight n k * (diagonal_homeomorph k * J)
    rw [hT]
    exact height_linear_forms_le
  · show (Q' : ℝ) * (lie_hom_of_commutator (1 : 𝓞 F) - (polynomial_size_bound_of_real_parameter n k q J : ℝ) * Real.log q) ≤ diagonal_homeomorph k * J
    rw [translated_modular_norm_one]
    have : 0 ≤ (polynomial_size_bound_of_real_parameter n k q J : ℝ) * Real.log q := by positivity
    have : (Q' : ℝ) * (0 - (polynomial_size_bound_of_real_parameter n k q J : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable inv_forty_mul_sixth_power exists_integral_lift_of_integer diagonal_homeomorph level_operator_weight augmented_variable_weight polynomial_size_bound_of_real_parameter packing_parameter_bound_1 weighted_degree)

private lemma house_lt_next_power (hH : integer_log_size_infinite_place_laws) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ exists_polynomial_gl_curve_of_nilpotent q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (exists_polynomial_gl_curve_of_nilpotent q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold exists_polynomial_gl_curve_of_nilpotent
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma log_height_nat_power (hH : integer_log_size_infinite_place_laws) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : 1 ≤ q) (i : ℕ) :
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
  · simp only [augmented_exponents, augmented_variable_weight_1, augmented_variable_weight, augmented_coordinates, augmented_variable, indexed_variable_family, Matrix.cons_val_one,
        Matrix.cons_val_zero, weighted_degree_variable_1]
    have hR : (0 : ℝ) < packing_parameter_bound_1 n k := by simp only [packing_parameter_bound_1]; push_cast; positivity
    have h_loc_1540 : J / (packing_parameter_bound_1 n k * Real.log q) ≤ polynomial_size_bound_of_real_parameter n k q J := Nat.le_ceil _
    have h_loc_15946 : (polynomial_size_bound_of_real_parameter n k q J : ℝ) < J / (packing_parameter_bound_1 n k * Real.log q) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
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
      have hneg : (exists_polynomial_gl_curve_of_nilpotent q (z (u j)) : ℝ) * Real.log q - ((polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ (u j) : ℕ) : ℝ) *
          Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((exists_polynomial_gl_curve_of_nilpotent q (z (u j)) : ℝ) * Real.log
            q - ((polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ diagonal_homeomorph k * J := by positivity

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 inv_forty_mul_sixth_power exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)

private theorem number_field_error_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ exists_nonneg_error_bound F := by
  unfold exists_nonneg_error_bound; positivity

private theorem house_between_powers (hH : integer_log_size_infinite_place_laws) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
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
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (exists_polynomial_gl_curve_of_nilpotent q x + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem log_height_sub_mul_log_le {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ}
    (hq : 1 ≤ q)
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
      calc w (((q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ exists_nonneg_error_bound F * w (x : F) :=
            h_loc_874 j w
        _ ≤ exists_nonneg_error_bound F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ exists_nonneg_error_bound F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left h_loc_19931.le hr0
        _ ≤ (3 + exists_nonneg_error_bound F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (augmented_exponents (s := s) n k q J τ z u (augmented_variable j () 3) : ℝ) = polynomial_size_bound_of_real_parameter n k q J + 1 := by
      show ((polynomial_size_bound_of_real_parameter n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have h_loc_6126 : augmented_variable_weight_1 (s := s) n k τ u (augmented_variable j () 3) * (diagonal_homeomorph k * J) =
        (1 / (packing_parameter_bound_1 n k : ℝ) + 2 * inv_forty_mul_sixth_power k) * J := by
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
      have hsx : ‖e ((((q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤
          exists_nonneg_error_bound F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact h_loc_874 j w
      have local_valuation_transfer_of_variable_family : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (polynomial_size_bound_of_real_parameter n k q J + i + 1) - e
              ((((q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have height_bound_prod : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (polynomial_size_bound_of_real_parameter n k q J + 1) * (3 * ‖e (x : F)‖) + exists_nonneg_error_bound F * ‖e (x : F)‖ := by
        rw [← norm_mul, local_valuation_transfer_of_variable_family]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (polynomial_size_bound_of_real_parameter n k q J + i + 1) =
            (q : ℝ) ^ (polynomial_size_bound_of_real_parameter n k q J + 1) * (q : ℝ) ^ i := by ring
        have tan_101 : (0 : ℝ) ≤ (q : ℝ) ^ (polynomial_size_bound_of_real_parameter n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (h_mem_1918.trans hbx) tan_101
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (polynomial_size_bound_of_real_parameter n k q J + 1) * 3 + exists_nonneg_error_bound F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
            ((q : ℝ) ^ (polynomial_size_bound_of_real_parameter n k q J + 1) * 3 + exists_nonneg_error_bound F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ (q : ℝ) ^ (polynomial_size_bound_of_real_parameter n k q J + 1) :=
          one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end
