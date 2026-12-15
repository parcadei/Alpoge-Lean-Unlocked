import P.LogNormLowerBound_M37230

noncomputable section
namespace w_arith.ridout_form_condition
open NumberField Module w_arith.translated_modular_norm w_arith.F
open Ari_102.Pri_101.PrimeSupport_2 (ex)

namespace log_norm_lower_bound_1

variable {F : Type} [Field F] [NumberField F]

theorem one_le_number_field_log_bound_1 (F : Type) [Field F] [NumberField F] : 1 ≤ number_field_log_bound F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold number_field_log_bound
  linarith

theorem combined_bound_estimates (d q r : ℕ) : 3 * d + 2 * q + 2 ≤ combined_polynomial_bound_1 d q r := by
  unfold combined_polynomial_bound_1
  have h1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h2 : d + q + 2 ≤ (d + q + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h3 : d + q + 2 ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := by nlinarith
  have h4 : 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 = 100 * ((q + 1) ^ 3 * (d + q + 2) ^ 2) := by ring
  omega

theorem simultaneous_combined_polynomial_bounds (d q r : ℕ) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    (d : ℝ) * L + Real.log (2 * ((d : ℝ) + q + 1)) < combined_polynomial_bound_1 d q r * (L + B) ∧
      L ≤ combined_polynomial_bound_1 d q r * (L + B) := by
  have hn : Real.log (2 * ((d : ℝ) + q + 1)) ≤ 2 * ((d : ℝ) + q + 1) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hc : (3 * d + 2 * q + 2 : ℝ) ≤ combined_polynomial_bound_1 d q r := by exact_mod_cast combined_bound_estimates d q r
  have extension_size_le : (3 * d + 2 * q + 2 : ℝ) * L ≤ combined_polynomial_bound_1 d q r * L :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h_loc_13642 : (combined_polynomial_bound_1 d q r : ℝ) * L ≤ combined_polynomial_bound_1 d q r * (L + B) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hL' : 0 ≤ ((d : ℝ) + q + 1) * (L - 1) := mul_nonneg (by positivity) (by linarith)
  constructor <;> nlinarith

theorem finrank_mul_log_residue_norm (x : 𝓞 F) (hx : x ≠ 0) :
    log_residue_norm x = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have e : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  unfold log_residue_norm
  rw [e, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx').ne')]
  exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]

theorem log_residue_norm_le_log_norm (x : 𝓞 F) : log_residue_norm x ≤ w_arith.derivation_finset_prod (Algebra.norm ℤ x) := by
  unfold log_residue_norm w_arith.derivation_finset_prod
  rcases eq_or_ne (Algebra.norm ℤ x) 0 with h | h
  · simp [h]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem log_residue_norm_pow (x : 𝓞 F) (k : ℕ) : log_residue_norm (x ^ k) = k * log_residue_norm x := by
  unfold log_residue_norm
  rw [map_pow, Int.cast_pow, abs_pow, Real.log_pow]

variable {q r : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} {a b : 𝓞 F} {R : ShiftedFractionData F r}

theorem beta_ne_zero (hR : R.Num_100 q G a b B) : R.local_exponent_sum_sub_correction ≠ 0 := by
  have height_bound_prod : (∏ j, R.part j ^ ex r j) ≠ 0 := by
    intro hp
    have hs := hR.split
    rw [hp, zero_mul] at hs
    exact mul_ne_zero (by exact_mod_cast hR.parameters_ne_zero.2.1) hR.value_ne_zero_iff_is_unit_at hs
  intro h0
  unfold ShiftedFractionData.local_exponent_sum_sub_correction at h0
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h0
  have hex : ex r j - 1 ≠ 0 := by
    intro he
    rw [he, pow_zero] at hj
    exact one_ne_zero hj
  have shear_error_le_max : R.part j = 0 := pow_eq_zero_iff hex |>.mp hj
  exact height_bound_prod (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [shear_error_le_max, zero_pow (by omega)]))

theorem le_log_residue_norm_numerator (hR : R.Num_100 q G a b B) (hnum : R.num ≠ 0) :
    finrank ℚ F * (AbcStatement_1.ht ((a : F) / b) - finrank ℚ F * number_field_log_bound F - Real.log (2 * (finrank ℚ F + q + 1))) ≤
      log_residue_norm R.num := by
  have h_loc_2456 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hs := Finset.sum_le_sum fun (w : InfinitePlace F) (_ : w ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hR.height_bound_at_infinite_place w) (Nat.cast_nonneg (α := ℝ) w.mult)
  rw [← Finset.sum_mul, h_loc_2456] at hs
  rw [finrank_mul_log_residue_norm _ hnum]
  exact hs

end log_norm_lower_bound_1

open log_norm_lower_bound_1 in
theorem log_norm_lower_estimate : log_norm_lower_bound_1 := by
  intro hc F _ _ q r K' G B a b R _ _ hB hR hh
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlt, h_loc_6854⟩ := simultaneous_combined_polynomial_bounds (finrank ℚ F) q r (number_field_log_bound F) B (one_le_number_field_log_bound_1 F) hB
  have hnum : R.num ≠ 0 := by
    intro h0
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hw := hR.height_bound_at_infinite_place w
    rw [h0] at hw
    simp only [map_zero, Real.log_zero] at hw
    linarith
  have h_loc_4271 := beta_ne_zero hR
  have hX := le_log_residue_norm_numerator hR hnum
  have height_bound_prod : log_residue_norm (R.num ^ K' * R.local_exponent_sum_sub_correction) = K' * log_residue_norm R.num + log_residue_norm R.local_exponent_sum_sub_correction := by
    rw [(hc F _ _).2.2.2.2.2.2.1 (pow_ne_zero _ hnum) h_loc_4271, log_residue_norm_pow]
  have mul_map_div_of_fixed := log_residue_norm_le_log_norm (R.num ^ K' * R.local_exponent_sum_sub_correction)
  have hg := hR.log_residue_norm_lower_bound
  have h_loc_1568 := hR.radical
  have hgcd := hR.log_norm_span_le
  set o : ℝ := (combined_polynomial_bound_1 (finrank ℚ F) q r : ℝ) * (number_field_log_bound F + B)
  set h := AbcStatement_1.ht ((a : F) / b)
  have h_loc_23015 : (finrank ℚ F : ℝ) * (h - o) ≤ log_residue_norm R.num := by nlinarith
  have h_loc_312 : (K' : ℝ) * ((finrank ℚ F : ℝ) * (h - o)) ≤ K' * log_residue_norm R.num :=
    mul_le_mul_of_nonneg_left h_loc_23015 (Nat.cast_nonneg _)
  have h_le_1971 : (finrank ℚ F : ℝ) * number_field_log_bound F ≤ finrank ℚ F * o := mul_le_mul_of_nonneg_left h_loc_6854 hd.le
  have e : (finrank ℚ F : ℝ) * ((1 - 2 / (r : ℝ)) * (log_residue_norm (R.value_1 G) / finrank ℚ F)) =
      (1 - 2 / (r : ℝ)) * log_residue_norm (R.value_1 G) := by
    field_simp
  nlinarith

end w_arith.ridout_form_condition
