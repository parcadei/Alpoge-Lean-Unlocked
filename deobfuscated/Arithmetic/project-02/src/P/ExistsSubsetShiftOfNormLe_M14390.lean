import P.ValuationExponentMul_M91189

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

namespace admissible_family_bound

variable {F : Type} [Field F] [NumberField F]

variable {x : F} {θ : ℝ} {a b : 𝓞 F} {r : ℕ} {f : AdmissiblePolynomialFamily r} {S : Finset (HeightOneSpectrum (𝓞 F))}
  {m y : HeightOneSpectrum (𝓞 F) → ℕ}

theorem weighted_integral_sum_le (hB : TrivialPolynomialReduction x θ a b) {g : HeightOneSpectrum (𝓞 F) → ℕ}
    (hg : ∀ v ∈ S, g v ≤ 2 * valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b))) :
    ∑ v ∈ S, (g v : ℝ) * paired_integrals_eq_diagonal v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have h_loc_18941 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ paired_integrals_eq_diagonal v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have habc := log_norm_le_of_bad_reduction h0
  have level_ne_one := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F (a * b) (a + b)).1
  have exc_100 := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F a b).1
  obtain ⟨la, lb, lc, -⟩ := hB.le
  calc ∑ v ∈ S, (g v : ℝ) * paired_integrals_eq_diagonal v ≤ ∑ v ∈ S, 2 * ((valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) : ℝ) * paired_integrals_eq_diagonal v) := by
        refine Finset.sum_le_sum fun v wed_100 => ?_
        have h7 : (g v : ℝ) ≤ 2 * (valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) : ℝ) := by exact_mod_cast hg v wed_100
        nlinarith [h_loc_18941 v]
    _ = 2 * ∑ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) : ℝ) * paired_integrals_eq_diagonal v := by rw [Finset.mul_sum]
    _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
        have := weighted_log_le_log_abs_norm h0 S
        nlinarith

theorem exists_auxiliary_integer (hP : witt_variable_renaming_condition) (hB : TrivialPolynomialReduction x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] f.valuation_comparison_of_linear_forms) = valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) + m v ∧
      AuxiliarySizeBounds f (m v) (finite_place_norm_1 v) (y v)) :
    ∃ π : 𝓞 F, π ≠ 0 ∧ lie_hom_of_commutator π ≤ 7 * θ ∧ (∀ v ∈ S, valuation_pow_degree_le_of_total_degree_le v π = y v) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ distinguished_ideal_1 F → π ∈ v.asIdeal ^ j := by
  have hθ := threshold_nonneg hB
  obtain ⟨-, h0⟩ := hB.eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_le_6087 := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2 F).1
  choose ϖ h_ne_zero_1094 hϖ using fun v : HeightOneSpectrum (𝓞 F) => valuation_power_cofinality v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : distinguished_ideal_1 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have h_loc_18941 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ paired_integrals_eq_diagonal v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have h_le_2447 : 0 ≤ Real.log (Ideal.absNorm (distinguished_ideal_1 F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * paired_integrals_eq_diagonal v + Real.log (Ideal.absNorm (distinguished_ideal_1 F)) = W :=
    ⟨_, rfl⟩
  have h_ne_zero_699 : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (h_loc_18941 v)) h_le_2447
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨z, h_loc_8439, h_mem_158, h_loc_5808, h_loc_2755⟩ := hP F S (fun v => ϖ v ^ y v) (fun v => y v + 1) (distinguished_ideal_1 F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  refine ⟨z, h_loc_8439, ?_, fun v wed_100 => ?_, h_loc_5808⟩
  ·
    have hcR := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2 F).2.1
    have h_loc_5653 : 0 ≤ W / finrank ℚ F := div_nonneg h_ne_zero_699 hd.le
    have h_loc_14058 : ∀ w : InfinitePlace F, w (z : F) ≤ 3 * degree_exponential_bound F * Real.exp (W / finrank ℚ F) := fun w => by
      simpa [map_one] using h_loc_2755 w
    have h1 := log_height_le_log_add_log (by nlinarith [Real.one_le_exp h_loc_5653]) h_loc_14058
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp] at h1
    have hsum : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * paired_integrals_eq_diagonal v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
      have habc := log_norm_le_of_bad_reduction h0
      have level_ne_one := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F (a * b) (a + b)).1
      have exc_100 := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F a b).1
      obtain ⟨la, lb, lc, -⟩ := hB.le
      calc ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * paired_integrals_eq_diagonal v ≤ ∑ v ∈ S, 2 * ((valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) : ℝ) * paired_integrals_eq_diagonal v) := by
            refine Finset.sum_le_sum fun v wed_100 => ?_
            obtain ⟨hmem, hm, -, -, h_loc_22616, -⟩ := hS v wed_100
            obtain ⟨-, -, -, -, pairing_sub_left⟩ := pair_height_valuation_bounds hB f.valuation_comparison_of_linear_forms
            have h3 := finite_norm_le_valuation_product hB v
            have h4 : 1 ≤ valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) := (mem_ideal_pow_iff_le_valuation v h0 1).1 (by rwa [pow_one])
            have h5 := pairing_sub_left v
            have abv_100 : y v + 1 ≤ 2 * valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) := by
              rcases le_max_iff.1 h_loc_22616 with h | h <;> omega
            have h7 : ((y v + 1 : ℕ) : ℝ) ≤ 2 * (valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) : ℝ) := by exact_mod_cast abv_100
            nlinarith [h_loc_18941 v]
        _ = 2 * ∑ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) : ℝ) * paired_integrals_eq_diagonal v := by rw [Finset.mul_sum]
        _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
            have := weighted_log_le_log_abs_norm h0 S
            nlinarith
    have exh_100 := log_norm_le_twice_rank_mul_discriminant (F := F)
    have h_le_5096 : W / finrank ℚ F ≤ 6 * θ + 2 * log_discriminant F := by
      rw [div_le_iff₀ hd, ← hW]
      nlinarith
    have h_loc_1121 : Real.log (degree_exponential_bound F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + log_discriminant F := by
      unfold degree_exponential_bound
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
        Real.log_pow]
      push_cast
      ring
    have h_le_6383 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have abv_100 : Real.log 3 + Real.log 2 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have pairing_sub_left := hB.le.2.2.2
    unfold number_field_bound_1 at pairing_sub_left
    push_cast at pairing_sub_left
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  ·
    have hc : ϖ v ^ y v ≠ 0 := pow_ne_zero _ (h_ne_zero_1094 v)
    have ho : valuation_pow_degree_le_of_total_degree_le v (ϖ v ^ y v) = y v := by rw [valuation_exponent_pow v (h_ne_zero_1094 v), hϖ v, mul_one]
    have := order_eq_of_congr_pow v hc (by rw [ho]; exact h_mem_158 v wed_100)
    rw [this.2, ho]

theorem exists_subset_shift_of_norm_le (hP : witt_variable_renaming_condition) (hB : TrivialPolynomialReduction x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] f.valuation_comparison_of_linear_forms) = valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) + m v ∧
      AuxiliarySizeBounds f (m v) (finite_place_norm_1 v) (y v)) (hs : f.shift = true) :
    ∃ A : 𝓞 F, ![a, b, a + b] f.valuation_comparison_of_linear_forms - A * ![b, a, a] f.valuation_comparison_of_linear_forms ≠ 0 ∧
      lie_hom_of_commutator (![a, b, a + b] f.valuation_comparison_of_linear_forms - A * ![b, a, a] f.valuation_comparison_of_linear_forms) ≤ 8 * θ ∧ lie_hom_of_commutator A ≤ 7 * θ ∧
      (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ distinguished_ideal_1 F → A ∈ v.asIdeal ^ j) ∧
      ∀ v ∈ S, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ finite_place_norm_1 v ∧ 0 < N ∧
          A - z ^ N ∈ v.asIdeal ^ (finite_place_norm_1 v + 1)) ∧
        valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) + 1 ≤ valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] f.valuation_comparison_of_linear_forms - A * ![b, a, a] f.valuation_comparison_of_linear_forms) ∧
        valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] f.valuation_comparison_of_linear_forms - A * ![b, a, a] f.valuation_comparison_of_linear_forms) ≤ valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) + finite_place_norm_1 v + 1 := by
  have hθ := threshold_nonneg hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨hlo_200, h_ne_89, h_le_4103, h_arg_6819, -⟩ := pair_height_valuation_bounds hB f.valuation_comparison_of_linear_forms
  rcases S.eq_empty_or_nonempty with hS0 | ⟨v0, height_cons_one_le_sum⟩
  · subst hS0
    refine ⟨0, by rwa [zero_mul, sub_zero], by rw [zero_mul, sub_zero]; linarith, by rw [lie_hom_map_zero]; linarith,
      fun v _ j _ => Submodule.zero_mem _, fun v wed_100 => by simp at wed_100⟩
  have hloc : ∀ v ∈ S, valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] f.valuation_comparison_of_linear_forms) = valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) := fun v wed_100 => by
    obtain ⟨-, hm, -, -, -, h_loc_20222⟩ := hS v wed_100
    simp only [hs, if_true] at h_loc_20222
    rw [hm, h_loc_20222.1, add_zero]
  have hex : ∀ v ∈ S, ∃ c : 𝓞 F, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ finite_place_norm_1 v ∧ 0 < N ∧
      c - z ^ N ∈ v.asIdeal ^ (finite_place_norm_1 v + 1)) ∧ ![a, b, a + b] f.valuation_comparison_of_linear_forms - c * ![b, a, a] f.valuation_comparison_of_linear_forms ≠ 0 ∧
      valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) + 1 ≤ valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] f.valuation_comparison_of_linear_forms - c * ![b, a, a] f.valuation_comparison_of_linear_forms) ∧
      valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] f.valuation_comparison_of_linear_forms - c * ![b, a, a] f.valuation_comparison_of_linear_forms) ≤ valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) + finite_place_norm_1 v + 1 :=
    fun v wed_100 => exists_integral_power_approximation v (finite_place_norm_1 v) hlo_200 h_ne_89 (hloc v wed_100)
  choose! c h_arg_2104 h_loc_1941 hc1 nor_101 using hex
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_le_6087 := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2 F).1
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : distinguished_ideal_1 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have h_loc_18941 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ paired_integrals_eq_diagonal v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have h_le_2447 : 0 ≤ Real.log (Ideal.absNorm (distinguished_ideal_1 F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((finite_place_norm_1 v + 2 : ℕ) : ℝ) * paired_integrals_eq_diagonal v +
      Real.log (Ideal.absNorm (distinguished_ideal_1 F)) = W := ⟨_, rfl⟩
  have h_ne_zero_699 : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (h_loc_18941 v)) h_le_2447
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨A, -, h_le_13, h_arg_4968, h_ne_zero_372⟩ := hP F S c (fun v => finite_place_norm_1 v + 2) (distinguished_ideal_1 F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  have h_loc_11950 : ∀ v ∈ S, ![a, b, a + b] f.valuation_comparison_of_linear_forms - A * ![b, a, a] f.valuation_comparison_of_linear_forms ≠ 0 ∧
      valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] f.valuation_comparison_of_linear_forms - A * ![b, a, a] f.valuation_comparison_of_linear_forms) =
        valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] f.valuation_comparison_of_linear_forms - c v * ![b, a, a] f.valuation_comparison_of_linear_forms) := fun v wed_100 => by
    refine order_eq_of_congr_pow v (h_loc_1941 v wed_100) ?_
    have h1 : -((A - c v) * ![b, a, a] f.valuation_comparison_of_linear_forms) ∈ v.asIdeal ^ (finite_place_norm_1 v + 2 + valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms)) := by
      rw [Ideal.neg_mem_iff, pow_add]
      exact Ideal.mul_mem_mul (h_le_13 v wed_100) ((mem_ideal_pow_iff_le_valuation v h_ne_89 _).2 le_rfl)
    rw [show ![a, b, a + b] f.valuation_comparison_of_linear_forms - A * ![b, a, a] f.valuation_comparison_of_linear_forms - (![a, b, a + b] f.valuation_comparison_of_linear_forms - c v * ![b, a, a] f.valuation_comparison_of_linear_forms) =
      -((A - c v) * ![b, a, a] f.valuation_comparison_of_linear_forms) by ring]
    exact Ideal.pow_le_pow_right (by have := nor_101 v wed_100; omega) h1
  have hcR := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2 F).2.1
  have h_loc_5653 : 0 ≤ W / finrank ℚ F := div_nonneg h_ne_zero_699 hd.le
  have h_loc_14058 : ∀ w : InfinitePlace F, w (A : F) ≤ 3 * degree_exponential_bound F * Real.exp (W / finrank ℚ F) := fun w => by
    simpa [map_one] using h_ne_zero_372 w
  have h1 := log_height_le_log_add_log (by nlinarith [Real.one_le_exp h_loc_5653]) h_loc_14058
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp] at h1
  have hsum := weighted_integral_sum_le (S := S) hB (g := fun v => finite_place_norm_1 v + 2) fun v wed_100 => by
    have h3 := finite_norm_le_valuation_product hB v
    have h4 : 1 ≤ valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) := (mem_ideal_pow_iff_le_valuation v h0 1).1 (by rw [pow_one]; exact (hS v wed_100).1)
    omega
  beta_reduce at hsum
  have exh_100 := log_norm_le_twice_rank_mul_discriminant (F := F)
  have h_le_5096 : W / finrank ℚ F ≤ 6 * θ + 2 * log_discriminant F := by
    rw [div_le_iff₀ hd, ← hW]
    nlinarith
  have h_loc_1121 : Real.log (degree_exponential_bound F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + log_discriminant F := by
    unfold degree_exponential_bound
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Real.log_pow]
    push_cast
    ring
  have h_le_6383 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have abv_100 : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have pairing_sub_left := hB.le.2.2.2
  unfold number_field_bound_1 at pairing_sub_left
  push_cast at pairing_sub_left
  have h_le_8763 : lie_hom_of_commutator A ≤ 6 * θ + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * log_discriminant F) := by
    linarith
  have h_loc_18716 : Real.log 2 + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * log_discriminant F) ≤ θ := by
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  have exc_100 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_loc_12444 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨A, (h_loc_11950 v0 height_cons_one_le_sum).1, ?_, by linarith, h_arg_4968, fun v wed_100 => ⟨?_, ?_, ?_⟩⟩
  · have h7 := log_height_sub_mul_log_le (![a, b, a + b] f.valuation_comparison_of_linear_forms) (A * ![b, a, a] f.valuation_comparison_of_linear_forms)
    have h_loc_9582 := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F A (![b, a, a] f.valuation_comparison_of_linear_forms)).1
    have h_loc_102 := max_le_iff.2 (⟨by linarith, by linarith⟩ : lie_hom_of_commutator (![a, b, a + b] f.valuation_comparison_of_linear_forms) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * log_discriminant F) ∧
      lie_hom_of_commutator (A * ![b, a, a] f.valuation_comparison_of_linear_forms) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * log_discriminant F))
    linarith
  · obtain ⟨z, N, hN, lie_103, hz⟩ := h_arg_2104 v wed_100
    refine ⟨z, N, hN, lie_103, ?_⟩
    rw [show A - z ^ N = (A - c v) + (c v - z ^ N) by ring]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) (h_le_13 v wed_100)) hz
  · rw [(h_loc_11950 v wed_100).2]
    exact hc1 v wed_100
  · rw [(h_loc_11950 v wed_100).2]
    exact nor_101 v wed_100


theorem local_order_estimate (hP : witt_variable_renaming_condition) (hB : TrivialPolynomialReduction x θ a b) (hS1 : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal)
    {π L : 𝓞 F} (hπ : π ≠ 0) (h_lt_325 : L ≠ 0)
    (h_loc_15131 : lie_hom_of_commutator π ≤ 7 * θ) (witt_pullback : lie_hom_of_commutator L ≤ 8 * θ)
    (h_loc_11950 : ∀ v ∈ S, valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) + f.k * valuation_pow_degree_le_of_total_degree_le v π ≤ valuation_pow_degree_le_of_total_degree_le v L) :
    ∃ n E : 𝓞 F, n ≠ 0 ∧ E ≠ 0 ∧ n * L = π ^ f.k * (E * ![b, a, a] f.valuation_comparison_of_linear_forms) ∧
      lie_hom_of_commutator n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ lie_hom_of_commutator E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧
      (∀ v ∈ S, valuation_pow_degree_le_of_total_degree_le v n = finite_place_norm_1 v + 1) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ distinguished_ideal_1 F → n ∈ v.asIdeal ^ j ∧ E ∈ v.asIdeal ^ j := by
  have hθ := threshold_nonneg hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨-, h_ne_89, -, h_arg_6819, -⟩ := pair_height_valuation_bounds hB f.valuation_comparison_of_linear_forms
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_le_6087 := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2 F).1
  obtain ⟨Q, h_loc_22225⟩ : ∃ Q, π ^ f.k * ![b, a, a] f.valuation_comparison_of_linear_forms = Q := ⟨_, rfl⟩
  have h_ne_zero_368 : Q ≠ 0 := h_loc_22225 ▸ mul_ne_zero (pow_ne_zero _ hπ) h_ne_89
  have h_le_4437 : lie_hom_of_commutator Q ≤ (7 * f.k + 1) * θ := by
    have h1 := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F (π ^ f.k) (![b, a, a] f.valuation_comparison_of_linear_forms)).1
    have h2 := height_pow_le_mul π f.k
    have h3 : (f.k : ℝ) * lie_hom_of_commutator π ≤ f.k * (7 * θ) := mul_le_mul_of_nonneg_left h_loc_15131 (by positivity)
    rw [← h_loc_22225]
    nlinarith
  choose ϖ h_ne_zero_1094 hϖ using fun v : HeightOneSpectrum (𝓞 F) => valuation_power_cofinality v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have h_le_986 : distinguished_ideal_1 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have hQs : Ideal.span {Q} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI : Ideal.span {Q} * distinguished_ideal_1 F ≠ ⊥ := mul_ne_zero hQs h_le_986
  have h_loc_18941 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ paired_integrals_eq_diagonal v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((finite_place_norm_1 v + 2 : ℕ) : ℝ) * paired_integrals_eq_diagonal v +
      Real.log (Ideal.absNorm (Ideal.span {Q} * distinguished_ideal_1 F)) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (w ((L : F) / Q)) = W := ⟨_, rfl⟩
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨n, form_nonneg_of_mem, hnS, h_loc_18913, h_arg_6968⟩ := hP F S (fun v => ϖ v ^ (finite_place_norm_1 v + 1)) (fun v => finite_place_norm_1 v + 2)
    (Ideal.span {Q} * distinguished_ideal_1 F) ((L : F) / Q) (W / finrank ℚ F) hI (by rw [hν, ← hW])
  have hon : ∀ v ∈ S, valuation_pow_degree_le_of_total_degree_le v n = finite_place_norm_1 v + 1 := fun v wed_100 => by
    have hc : ϖ v ^ (finite_place_norm_1 v + 1) ≠ 0 := pow_ne_zero _ (h_ne_zero_1094 v)
    have ho : valuation_pow_degree_le_of_total_degree_le v (ϖ v ^ (finite_place_norm_1 v + 1)) = finite_place_norm_1 v + 1 := by rw [valuation_exponent_pow v (h_ne_zero_1094 v), hϖ v, mul_one]
    have := order_eq_of_congr_pow v hc (by rw [ho]; exact hnS v wed_100)
    rw [this.2, ho]
  have h_loc_18624 : ∀ v, valuation_pow_degree_le_of_total_degree_le v Q = f.k * valuation_pow_degree_le_of_total_degree_le v π + valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) := fun v => by
    rw [← h_loc_22225, valuation_exponent_mul v (pow_ne_zero _ hπ) h_ne_89, valuation_exponent_pow v hπ]
  have h_le_2579 : ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ distinguished_ideal_1 F → n ∈ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v Q + j) := fun v wed_100 j hj =>
    h_loc_18913 v wed_100 _ (by rw [pow_add]; exact mul_dvd_mul (pow_multiplicity_dvd _ _) hj)
  have height_ratio_le : Q ∣ n * L := dvd_of_valuation_exponents_le h_ne_zero_368 (mul_ne_zero form_nonneg_of_mem h_lt_325) fun v => by
    rw [valuation_exponent_mul v form_nonneg_of_mem h_lt_325]
    by_cases wed_100 : v ∈ S
    · rw [h_loc_18624 v, hon v wed_100]
      have := h_loc_11950 v wed_100
      omega
    · have := (mem_ideal_pow_iff_le_valuation v form_nonneg_of_mem _).1 (h_le_2579 v wed_100 0 (by simp))
      omega
  obtain ⟨E, hE⟩ := height_ratio_le
  have h_loc_1940 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero form_nonneg_of_mem h_lt_325 hE
  have hEF : ((E : 𝓞 F) : F) = (n : F) * ((L : F) / Q) := by
    have hQF : ((Q : 𝓞 F) : F) ≠ 0 := by exact_mod_cast h_ne_zero_368
    have := congrArg (fun t : 𝓞 F => (t : F)) hE
    simp only [map_mul] at this
    rw [mul_div_assoc', eq_div_iff hQF]
    linear_combination -this
  have hcR := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2 F).2.1
  have h_ne_zero_699 : 0 ≤ W := by
    rw [← hW]
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (h_loc_18941 v))
      (Real.log_nonneg ?_)) (Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (Real.posLog_nonneg))
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI)
  have h_le_5096 : W / finrank ℚ F ≤ (7 * f.k + 15) * θ + 2 * log_discriminant F := by
    have h1 := weighted_integral_sum_le (S := S) hB (g := fun v => finite_place_norm_1 v + 2) fun v wed_100 => by
      have h3 := finite_norm_le_valuation_product hB v
      have h4 : 1 ≤ valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) := (mem_ideal_pow_iff_le_valuation v h0 1).1 (by rw [pow_one]; exact hS1 v wed_100)
      omega
    beta_reduce at h1
    have h2 := log_abs_norm_span_le (L := L) h_ne_zero_368
    have h3 := log_norm_le_twice_rank_mul_discriminant (F := F)
    have h_loc_1709 : 0 < Ideal.absNorm (Ideal.span {Q}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have h_loc_4797 : 0 < Ideal.absNorm (distinguished_ideal_1 F) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have h5 : (finrank ℚ F : ℝ) * (lie_hom_of_commutator L + lie_hom_of_commutator Q) ≤ finrank ℚ F * ((7 * f.k + 9) * θ) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    rw [div_le_iff₀ hd, ← hW, map_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  have h_loc_5653 : 0 ≤ W / finrank ℚ F := div_nonneg h_ne_zero_699 hd.le
  have log_height_le_of_size_bound : ∀ w : InfinitePlace F, w (n : F) ≤ 3 * degree_exponential_bound F * Real.exp (W / finrank ℚ F) ∧
      w (E : F) ≤ 3 * degree_exponential_bound F * Real.exp (W / finrank ℚ F) := fun w => by
    have h := h_arg_6968 w
    have hw0 : 0 ≤ w (n : F) := apply_nonneg w _
    have hm1 := le_max_left 1 (w ((L : F) / Q))
    have par_101 := le_max_right 1 (w ((L : F) / Q))
    constructor
    · nlinarith
    · rw [hEF, map_mul]
      nlinarith
  have hcR := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2 F).2.1
  have h_loc_1121 : Real.log (degree_exponential_bound F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + log_discriminant F := by
    unfold degree_exponential_bound
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Real.log_pow]
    push_cast
    ring
  have h_le_6383 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have abv_100 : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have pairing_sub_left := hB.le.2.2.2
  unfold number_field_bound_1 at pairing_sub_left
  push_cast at pairing_sub_left
  have h_le_5660 : 0 ≤ (f.k : ℝ) * θ := by positivity
  have hB1 : 1 ≤ 3 * degree_exponential_bound F * Real.exp (W / finrank ℚ F) := by nlinarith [Real.one_le_exp h_loc_5653]
  have h_le_2791 : Real.log (3 * degree_exponential_bound F * Real.exp (W / finrank ℚ F)) =
      Real.log 3 + Real.log (degree_exponential_bound F) + W / finrank ℚ F := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp]
  have hsn := log_height_le_log_add_log hB1 fun w => (log_height_le_of_size_bound w).1
  have h_le_329 := log_height_le_log_add_log hB1 fun w => (log_height_le_of_size_bound w).2
  rw [h_le_2791] at hsn h_le_329
  refine ⟨n, E, form_nonneg_of_mem, h_loc_1940, by rw [hE, ← h_loc_22225]; ring, ?_, ?_, hon, fun v wed_100 j hj => ⟨?_, ?_⟩⟩
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · exact Ideal.pow_le_pow_right (Nat.le_add_left _ _) (h_le_2579 v wed_100 j hj)
  · have h1 := (mem_ideal_pow_iff_le_valuation v form_nonneg_of_mem _).1 (h_le_2579 v wed_100 j hj)
    have h2 := congrArg (valuation_pow_degree_le_of_total_degree_le v) hE
    rw [valuation_exponent_mul v form_nonneg_of_mem h_lt_325, valuation_exponent_mul v h_ne_zero_368 h_loc_1940] at h2
    exact (mem_ideal_pow_iff_le_valuation v h_loc_1940 _).2 (by omega)


theorem trivial_reduction_bound (hR : dedekind_ideal_condition_4) (hT : vanishing_differential_condition_1) (hL : has_prime_decomposition) (hP : witt_variable_renaming_condition) {x : F} {θ : ℝ}
    {a b : 𝓞 F} {r : ℕ} {f : AdmissiblePolynomialFamily r} {S : Finset (HeightOneSpectrum (𝓞 F))} {m y : HeightOneSpectrum (𝓞 F) → ℕ}
    (hB : TrivialPolynomialReduction x θ a b) (hf : f.isLeft)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] f.valuation_comparison_of_linear_forms) = valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) + m v ∧
      AuxiliarySizeBounds f (m v) (finite_place_norm_1 v) (y v)) :
    ∃ π A n E L : 𝓞 F, π ≠ 0 ∧ n ≠ 0 ∧ E ≠ 0 ∧ L ≠ 0 ∧
      L = (if f.shift then ![a, b, a + b] f.valuation_comparison_of_linear_forms - A * ![b, a, a] f.valuation_comparison_of_linear_forms else ![a, b, a + b] f.valuation_comparison_of_linear_forms) ∧
      (f.shift = false → A = 0) ∧ n * L = π ^ f.k * (E * ![b, a, a] f.valuation_comparison_of_linear_forms) ∧
      lie_hom_of_commutator π ≤ 7 * θ ∧ lie_hom_of_commutator E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧ lie_hom_of_commutator n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ lie_hom_of_commutator A ≤ 7 * θ ∧
      lie_hom_of_commutator L ≤ ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧
      ring_element_condition_1 2 (π ^ f.e) ∧ ring_element_condition_1 2 E ∧ ring_element_condition_1 2 n ∧ ring_element_condition_1 2 A ∧
      ∀ v ∈ S, valuation_pow_degree_le_of_total_degree_le v π = y v ∧ valuation_pow_degree_le_of_total_degree_le v n = finite_place_norm_1 v + 1 ∧
        (f.shift = true → valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) + 1 ≤ valuation_pow_degree_le_of_total_degree_le v L ∧
          valuation_pow_degree_le_of_total_degree_le v L ≤ valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) + finite_place_norm_1 v + 1) := by
  have hθ := threshold_nonneg hB
  obtain ⟨hlo_200, h_ne_89, h_le_4103, h_arg_6819, -⟩ := pair_height_valuation_bounds hB f.valuation_comparison_of_linear_forms
  obtain ⟨π, hπ, h_loc_15131, h_arg_4171, h_arg_6430⟩ := exists_auxiliary_integer hP hB hS
  obtain ⟨A, h_ne_zero_861, h_loc_11483, witt_pullback, coordinate_row_pairing, transformed_component, h_loc_24748⟩ : ∃ A : 𝓞 F, (f.shift = false → A = 0) ∧
      (if f.shift then ![a, b, a + b] f.valuation_comparison_of_linear_forms - A * ![b, a, a] f.valuation_comparison_of_linear_forms else ![a, b, a + b] f.valuation_comparison_of_linear_forms) ≠ 0 ∧
      lie_hom_of_commutator (if f.shift then ![a, b, a + b] f.valuation_comparison_of_linear_forms - A * ![b, a, a] f.valuation_comparison_of_linear_forms else ![a, b, a + b] f.valuation_comparison_of_linear_forms) ≤
        ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧ lie_hom_of_commutator A ≤ 7 * θ ∧ ring_element_condition_1 2 A ∧
      ∀ v ∈ S, f.shift = true → valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) + 1 ≤
          valuation_pow_degree_le_of_total_degree_le v (if f.shift then ![a, b, a + b] f.valuation_comparison_of_linear_forms - A * ![b, a, a] f.valuation_comparison_of_linear_forms else ![a, b, a + b] f.valuation_comparison_of_linear_forms) ∧
        valuation_pow_degree_le_of_total_degree_le v (if f.shift then ![a, b, a + b] f.valuation_comparison_of_linear_forms - A * ![b, a, a] f.valuation_comparison_of_linear_forms else ![a, b, a + b] f.valuation_comparison_of_linear_forms) ≤
          valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) + finite_place_norm_1 v + 1 := by
    cases hs : f.shift
    · refine ⟨0, fun _ => rfl, by simpa using hlo_200, by simpa using h_le_4103, by rw [lie_hom_map_zero]; linarith,
        by simpa using (hR (𝓞 F) 2).1 0, fun _ _ h => absurd h (by simp)⟩
    · obtain ⟨A, h1, h2, h3, h4, h5⟩ := exists_subset_shift_of_norm_le hP hB hS hs
      refine ⟨A, fun h => absurd h (by simp), by simpa using h1, by simpa using h2, h3, ?_,
        fun v wed_100 _ => by simpa using (h5 v wed_100).2⟩
      refine exists_power_congruent_mod_prime_pow hT hL A fun v e hd _ => ?_
      by_cases wed_100 : v ∈ S
      · obtain ⟨z, N, hN, lie_103, hz⟩ := (h5 v wed_100).1
        have he := exponent_le_finite_norm_add_one v e hd
        exact ⟨z, N, Ideal.pow_le_pow_right (by omega) hN, lie_103, Ideal.pow_le_pow_right he hz⟩
      · obtain ⟨N, hN, lie_103⟩ := exists_pos_nat_mem_prime_power v (e - 1)
        exact ⟨0, N, hN, lie_103, by rw [zero_pow lie_103.ne', sub_zero]; exact h4 v wed_100 e hd⟩
  have h_loc_18181 : ∀ v ∈ S, valuation_pow_degree_le_of_total_degree_le v (![b, a, a] f.valuation_comparison_of_linear_forms) + f.k * valuation_pow_degree_le_of_total_degree_le v π ≤
      valuation_pow_degree_le_of_total_degree_le v (if f.shift then ![a, b, a + b] f.valuation_comparison_of_linear_forms - A * ![b, a, a] f.valuation_comparison_of_linear_forms else ![a, b, a + b] f.valuation_comparison_of_linear_forms) := by
    intro v wed_100
    obtain ⟨-, hm, -, -, -, h_loc_20222⟩ := hS v wed_100
    rw [h_arg_4171 v wed_100]
    cases hs : f.shift
    · simp only [hs, Bool.false_eq_true, if_false] at h_loc_20222 ⊢
      rw [hm]
      generalize f.k * y v = Q at h_loc_20222 ⊢
      omega
    · simp only [hs, if_true] at h_loc_20222
      obtain ⟨-, -, hk, hy⟩ := h_loc_20222
      rw [hk, hy]
      have := (h_loc_24748 v wed_100 hs).1
      simp only [hs, if_true] at this ⊢
      omega
  have h_loc_9582 : ((if f.shift then 8 else 1 : ℕ) : ℝ) ≤ 8 := by split_ifs <;> norm_num
  obtain ⟨n, E, hn, hE, hrel, exists_unit_intertwiner_2, affine_product_remainder_le, on, h_arg_11784⟩ :=
    local_order_estimate hP hB (fun v wed_100 => (hS v wed_100).1) hπ h_loc_11483 h_loc_15131 (le_trans witt_pullback (mul_le_mul_of_nonneg_right h_loc_9582 hθ)) h_loc_18181
  have he1 := admissible_exponent_pos f
  refine ⟨π, A, n, E, _, hπ, hn, hE, h_loc_11483, rfl, h_ne_zero_861, hrel, h_loc_15131, affine_product_remainder_le, exists_unit_intertwiner_2, coordinate_row_pairing, witt_pullback, ?_, ?_, ?_, transformed_component,
    fun v wed_100 => ⟨h_arg_4171 v wed_100, on v wed_100, h_loc_24748 v wed_100⟩⟩
  · refine ring_condition_of_prime_powers hT hL _ fun v e hd _ => ?_
    by_cases wed_100 : v ∈ S
    · have he := exponent_le_finite_norm_add_one v e hd
      obtain ⟨-, -, -, h_loc_17223, -⟩ := hS v wed_100
      refine (mem_ideal_pow_iff_le_valuation v (pow_ne_zero _ hπ) e).2 ?_
      rw [valuation_exponent_pow v hπ, h_arg_4171 v wed_100]
      omega
    · exact Ideal.pow_mem_of_mem _ (h_arg_6430 v wed_100 e hd) _ he1
  · refine ring_condition_of_prime_powers hT hL _ fun v e hd _ => ?_
    by_cases wed_100 : v ∈ S
    · have he := exponent_le_finite_norm_add_one v e hd
      have h1 := h_loc_18181 v wed_100
      have h2 := congrArg (valuation_pow_degree_le_of_total_degree_le v) hrel
      rw [valuation_exponent_mul v hn h_loc_11483, valuation_exponent_mul v (pow_ne_zero _ hπ) (mul_ne_zero hE h_ne_89), valuation_exponent_pow v hπ,
        valuation_exponent_mul v hE h_ne_89, on v wed_100] at h2
      refine (mem_ideal_pow_iff_le_valuation v hE e).2 ?_
      generalize f.k * valuation_pow_degree_le_of_total_degree_le v π = Q at h1 h2
      omega
    · exact (h_arg_11784 v wed_100 e hd).2
  · refine ring_condition_of_prime_powers hT hL _ fun v e hd _ => ?_
    by_cases wed_100 : v ∈ S
    · have he := exponent_le_finite_norm_add_one v e hd
      refine (mem_ideal_pow_iff_le_valuation v hn e).2 ?_
      rw [on v wed_100]
      exact he
    · exact (h_arg_11784 v wed_100 e hd).1

end admissible_family_bound

end w_arith.Flat.LieFactorIsomorphism
