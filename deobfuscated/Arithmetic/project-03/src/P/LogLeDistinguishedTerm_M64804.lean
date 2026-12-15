module
public import P.SpecializationAbsLePower_M50060
public import P.DistinguishedTermOfHomogeneousLift_M81816
public import P.PairingEstimateOfCore_M03987

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem log_le_distinguished_term {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hy : 0 < y)
    (hu : distinguished_relation_term a₀ y m * integer_parameter_bound a₀ y m = y.natAbs) (hc : integer_parameter_bound a₀ y m ∣ a₀.natAbs) :
    Real.log y - Real.log |(a₀ : ℝ)| ≤ derivation_finset_prod (distinguished_relation_term a₀ y m : ℤ) := by
  have h_loc_5047 : (0 : ℝ) < y := by exact_mod_cast hy
  have log_height_nat_cast_le_finrank_mul : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hyR : ((distinguished_relation_term a₀ y m : ℕ) : ℝ) * (integer_parameter_bound a₀ y m : ℕ) = y := by
    rw [← Nat.cast_mul, hu, log_height_nat_cast_le_finrank_mul, abs_of_pos h_loc_5047]
  have hc1 : integer_parameter_bound a₀ y m ≤ a₀.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hc
  have h_loc_1956 : ((integer_parameter_bound a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← log_height_nat_cast_le_finrank_mul]
    exact_mod_cast hc1
  have hcpos : 0 < ((integer_parameter_bound a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (integer_parameter_bound a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hyR
      exact absurd hyR h_loc_5047.ne
    · exact_mod_cast h0
  have h_lt_89 : 0 < ((distinguished_relation_term a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (distinguished_relation_term a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hyR
      exact absurd hyR h_loc_5047.ne
    · exact_mod_cast h0
  have hu1 : (1 : ℝ) ≤ ((distinguished_relation_term a₀ y m : ℕ) : ℝ) := by
    have : 0 < distinguished_relation_term a₀ y m := by exact_mod_cast h_lt_89
    exact_mod_cast this
  have hlu : derivation_finset_prod (distinguished_relation_term a₀ y m : ℤ) = Real.log ((distinguished_relation_term a₀ y m : ℕ) : ℝ) := by
    rw [derivation_finset_prod, Int.cast_natCast, abs_of_pos h_lt_89, max_eq_right hu1]
  have h_loc_8379 : Real.log y = Real.log ((distinguished_relation_term a₀ y m : ℕ) : ℝ) + Real.log ((integer_parameter_bound a₀ y m : ℕ) : ℝ) := by
    rw [← Real.log_mul h_lt_89.ne' hcpos.ne', hyR]
  have hlc : Real.log ((integer_parameter_bound a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log hcpos h_loc_1956
  rw [hlu]
  linarith

theorem log_sub_le_log_congruence {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hm : m ≠ 0) (hs : congruence_bound a₀ y m ∣ m.natAbs)
    (hq : m.natAbs / congruence_bound a₀ y m ∣ a₀.natAbs) :
    Real.log |(m : ℝ)| - Real.log |(a₀ : ℝ)| ≤ Real.log (congruence_bound a₀ y m) := by
  have log_height_nat_cast_le_finrank_mul : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hm0 : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have ha0 : 0 < a₀.natAbs := Int.natAbs_pos.mpr ha
  have h_lt_710 : 0 < congruence_bound a₀ y m := Nat.pos_of_dvd_of_pos hs hm0
  have h_mem_1226 : 0 < m.natAbs / congruence_bound a₀ y m := Nat.pos_of_dvd_of_pos hq ha0
  have h_monic_15 : ((congruence_bound a₀ y m : ℕ) : ℝ) * ((m.natAbs / congruence_bound a₀ y m : ℕ) : ℝ) = |(m : ℝ)| := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hs, log_height_nat_cast_le_finrank_mul]
  have h_loc_22797 : ((m.natAbs / congruence_bound a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← log_height_nat_cast_le_finrank_mul]
    exact_mod_cast Nat.le_of_dvd ha0 hq
  have h_lt_54 : (0 : ℝ) < (congruence_bound a₀ y m : ℕ) := by exact_mod_cast h_lt_710
  have h_loc_17114 : (0 : ℝ) < ((m.natAbs / congruence_bound a₀ y m : ℕ) : ℝ) := by exact_mod_cast h_mem_1226
  have h1 : Real.log |(m : ℝ)| = Real.log ((congruence_bound a₀ y m : ℕ) : ℝ) + Real.log ((m.natAbs / congruence_bound a₀ y m : ℕ) : ℝ) := by
    rw [← h_monic_15, Real.log_mul h_lt_54.ne' h_loc_17114.ne']
  have h2 : Real.log ((m.natAbs / congruence_bound a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log h_loc_17114 h_loc_22797
  linarith

set_option maxHeartbeats 400000 in
theorem polynomial_coefficient_estimate_7 : auxiliary_polynomial_bound_2 := by
  intro hM hS hT hE hFG h_loc_24042 n d k r K h e t₀ J₀ Q κ β _ hG hN hC F hF h_loc_14120 x y hx hy hxy hxH h_loc_3987 hm h_arg_7588
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℤ, exists_partial_specialization_lift F 1 0 = a₀ := ⟨_, rfl⟩
  obtain ⟨m, h_le_3771⟩ : ∃ m : ℤ, exists_partial_specialization_lift F x y = m := ⟨_, rfl⟩
  have h_ne_zero_135 : a₀ ≠ 0 := ha₀ ▸ h_loc_14120
  have hm' : m ≠ 0 := h_le_3771 ▸ hm
  by_contra hcon
  push Not at hcon
  rw [h_le_3771] at hcon
  have hG' := hG
  obtain ⟨hh, ht₀, polynomial_height_condition_holds_8, form_nonneg_of_mem, _, hhk, h_arg_4445, hdk, hrk, h_loc_23653, hdt, rea_104, _, h_loc_20098, h_arg_5902, _⟩ := hG'
  have val_151 : 1 ≤ k := by omega
  have valuation_condition_of_analytic_hypotheses : 2 ≤ k := by omega
  have h_loc_12653 : d ≤ k := by omega
  have h_le_8794 : r ^ 2 + 1 ≤ k := by linarith
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_loc_23798 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
  have h_loc_2307 : ((K : ℝ) + e) ≤ k := by exact_mod_cast h_arg_4445
  have h_loc_5471 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast polynomial_height_condition_holds_8
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact h_loc_14120 (by simp [exists_partial_specialization_lift])
  have coefficient_norm_4 : 1 ≤ CompatibleTorsionAction F := one_le_torsion_complexity hF0
  obtain ⟨witt_pullback, h_arg_6462⟩ : ∃ witt_pullback : ℝ, witt_pullback = Real.log (CompatibleTorsionAction F) := ⟨_, rfl⟩
  have h_le_8272 : 0 ≤ witt_pullback := h_arg_6462 ▸ Real.log_nonneg coefficient_norm_4
  obtain ⟨H, h_loc_20960⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← h_loc_20960] at h_arg_7588 hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have h_loc_17913 : H ≤ x := h_loc_20960 ▸ min_le_left _ _
  have h_mem_1209 : H ≤ y := h_loc_20960 ▸ min_le_right _ _
  have hle_101 : 1 ≤ H := h_loc_20960 ▸ le_min hx1 hy1
  have h_ne_zero_173 : 0 < H := by linarith
  have h_loc_13203 : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h_loc_20960, h2]
      nlinarith
    · rw [h_loc_20960, h2]
      exact h1
  have h_loc_2145 : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast h_loc_3987
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h_loc_20960, h2]
      exact h1
    · rw [h_loc_20960, h2]
      nlinarith
  obtain ⟨pairing_degree_bound_1, h_arg_4035⟩ : ∃ pairing_degree_bound_1 : ℝ, pairing_degree_bound_1 = Real.log H := ⟨_, rfl⟩
  rw [← h_arg_4035] at h_arg_7588 hcon
  unfold auxiliary_degree_bound at h_arg_7588
  push_cast at h_arg_7588
  rw [← h_arg_6462] at h_arg_7588
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = ((k : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hcd] at h_arg_7588
  have hc1 : 1 ≤ c := hcd ▸ one_le_pow₀ (by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hcs : c * witt_pullback = (k : ℝ) * k * witt_pullback + 2 * k * witt_pullback + witt_pullback := by rw [hcd]; ring
  have h_loc_24255 : c = (k : ℝ) * k + 2 * k + 1 := by rw [hcd]; ring
  have h_ne_220 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have h_ne_zero_368 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h_mem_999 : (J₀ : ℝ) * 1 ≤ J₀ * c := mul_le_mul_of_nonneg_left hc1 h_ne_220
  have one_sub_commutes_ad : (Q : ℝ) * witt_pullback * 1 ≤ Q * witt_pullback * c := mul_le_mul_of_nonneg_left hc1 (mul_nonneg h_ne_zero_368 h_le_8272)
  have hn1 : (0 : ℝ) ≤ Q * c := mul_nonneg h_ne_zero_368 hc0
  have hn2 : (0 : ℝ) ≤ J₀ * c * witt_pullback := mul_nonneg (mul_nonneg h_ne_220 hc0) h_le_8272
  have hn3 : (0 : ℝ) ≤ Q * c * witt_pullback := mul_nonneg (mul_nonneg h_ne_zero_368 hc0) h_le_8272
  have h_le_4618 : (0 : ℝ) ≤ c * witt_pullback := mul_nonneg hc0 h_le_8272
  have h_loc_18914 : (0 : ℝ) ≤ J₀ * c := mul_nonneg h_ne_220 hc0
  have h_loc_15676 : c * (1 + witt_pullback) ≤ pairing_degree_bound_1 := by linarith
  have hJ₀ : (J₀ : ℝ) ≤ pairing_degree_bound_1 := by linarith
  have hQl : (Q : ℝ) * witt_pullback ≤ pairing_degree_bound_1 := by linarith
  have h_le_2902 : 1 ≤ pairing_degree_bound_1 := by linarith
  have h_lt_409 : 0 < pairing_degree_bound_1 := by linarith
  have h_loc_16638 : (0 : ℝ) ≤ (k : ℝ) * k * witt_pullback := by positivity
  have h_loc_6017 : (k : ℝ) * k + 2 * k * witt_pullback ≤ pairing_degree_bound_1 := by linarith
  have h_le_4809 : witt_pullback ≤ (k : ℝ) * witt_pullback := le_mul_of_one_le_left h_le_8272 (by exact_mod_cast val_151)
  have h_diff_61 : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have h_le_6173 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
  have h_le_6259 : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → derivation_finset_prod v ≤ Real.log ((d : ℝ) + 2) + pairing_degree_bound_1 := by
    intro v hv1 h_mem_40
    have height_cons_one_le_sum : (0 : ℝ) < v := by linarith
    have h_ne_zero_1148 : v ≠ 0 := by exact_mod_cast height_cons_one_le_sum.ne'
    have has_deriv_at_linear_mul_difference : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [Liouville.int_log_eq_log_abs h_ne_zero_1148, abs_of_pos height_cons_one_le_sum, h_arg_4035, ← Real.log_mul has_deriv_at_linear_mul_difference h_ne_zero_173.ne']
    exact Real.log_le_log height_cons_one_le_sum h_mem_40
  have h_loc_16378 : ∀ v : ℤ, H ≤ (v : ℝ) → pairing_degree_bound_1 ≤ derivation_finset_prod v := by
    intro v wed_100
    have height_cons_one_le_sum : (0 : ℝ) < v := by linarith
    have h_ne_zero_1148 : v ≠ 0 := by exact_mod_cast height_cons_one_le_sum.ne'
    rw [Liouville.int_log_eq_log_abs h_ne_zero_1148, abs_of_pos height_cons_one_le_sum, h_arg_4035]
    exact Real.log_le_log h_ne_zero_173 wed_100
  have h_le_2154 := h_le_6259 x hx1 h_loc_13203
  have h_loc_8379 := h_le_6259 y hy1 h_loc_2145
  have h_loc_20574 := h_loc_16378 x h_loc_17913
  have h_loc_19888 := h_loc_16378 y h_mem_1209
  obtain ⟨J, h_loc_12285⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * pairing_degree_bound_1 := ⟨_, rfl⟩
  have h_loc_16021 : 0 < J := by
    rw [h_loc_12285]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this h_lt_409
  have differential_compatibility_5 : J / 4 = ((d : ℝ) + 2) * pairing_degree_bound_1 := by rw [h_loc_12285]; ring
  have h_le_8776 : pairing_degree_bound_1 ≤ J := by
    have := mul_nonneg has_matrix_derivative_at_ratio h_lt_409.le
    rw [h_loc_12285]; linarith
  obtain ⟨lam, h_lt_94⟩ : ∃ lam : ℝ, lam = pairing_degree_bound_1 / J := ⟨_, rfl⟩
  obtain ⟨s, module_condition_of_valuation_and_aut⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [module_condition_of_valuation_and_aut]; positivity
  have h_le_6593 : 0 ≤ lam := by
    rw [h_lt_94]
    exact div_nonneg h_lt_409.le h_loc_16021.le
  obtain ⟨w, h_loc_18223⟩ : ∃ w : ℝ, w = s * pairing_degree_bound_1 := ⟨_, rfl⟩
  have h_loc_2511 : ((K : ℝ) + e) * w = pairing_degree_bound_1 := by
    rw [h_loc_18223, module_condition_of_valuation_and_aut]
    field_simp
  have hw0 : 0 ≤ w := by rw [h_loc_18223]; positivity
  have hwk : ((k : ℝ) + 2) * (1 + witt_pullback) ≤ w := by
    have h1 : (k : ℝ) * (((k : ℝ) + 2) * (1 + witt_pullback)) ≤ k * w := by
      have h2 : ((K : ℝ) + e) * w ≤ k * w := mul_le_mul_of_nonneg_right h_loc_2307 hw0
      linarith
    exact le_of_mul_le_mul_left h1 matrix_comparison_of_local_data
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
    have : 3 ≤ d := by assumption
    exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨lm, h_arg_3804⟩ : ∃ lm : ℝ, lm = Real.log |(m : ℝ)| := ⟨_, rfl⟩
  have h_loc_11846 : derivation_finset_prod m = lm := by rw [h_arg_3804]; exact Liouville.int_log_eq_log_abs hm'
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm'
    exact_mod_cast this
  have h_le_3802 : 0 ≤ lm := h_arg_3804 ▸ Real.log_nonneg hm1
  have h_le_3866 : lm ≤ witt_pullback + d * Real.log ((d : ℝ) + 2) + d * pairing_degree_bound_1 := by
    have h_loc_24386 : (0 : ℝ) < ((d : ℝ) + 2) * H := by positivity
    have hxa : |(x : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact h_loc_13203
    have hya : |(y : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact h_loc_2145
    have h1 := specialization_abs_le_power hF.1 hxa hya
    rw [h_le_3771] at h1
    have h2 := Real.log_le_log (lt_of_lt_of_le one_pos hm1) h1
    rw [Real.log_mul (lt_of_lt_of_le one_pos coefficient_norm_4).ne' (pow_pos h_loc_24386 _).ne', Real.log_pow,
      Real.log_mul (by positivity : (0 : ℝ) < (d : ℝ) + 2).ne' h_ne_zero_173.ne'] at h2
    rw [h_arg_3804, h_arg_6462, h_arg_4035]
    linarith
  have h_loc_7824 : (d : ℝ) * ((d : ℝ) + 1) ≤ k * k := by
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    have h2 : (d : ℝ) ≤ k := by linarith
    exact mul_le_mul h2 this (by positivity) matrix_comparison_of_local_data.le
  have h_loc_11435 : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left h_diff_61 has_matrix_derivative_at_ratio
  have h_le_1586 : lm ≤ ((d : ℝ) + 1) * pairing_degree_bound_1 := by linarith
  have h_le_1845 : lm ≤ J / 4 := by rw [differential_compatibility_5]; linarith
  have h_le_8840 : lm ≤ d * (1 + s) * pairing_degree_bound_1 := by
    have h1 : (d : ℝ) * (((k : ℝ) + 2) * (1 + witt_pullback)) ≤ d * w := mul_le_mul_of_nonneg_left hwk has_matrix_derivative_at_ratio
    have h2 : (d : ℝ) * ((d : ℝ) + 1) ≤ d * ((k : ℝ) + 2) := by
      have : (d : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      exact mul_le_mul_of_nonneg_left this has_matrix_derivative_at_ratio
    have h3 : (0 : ℝ) ≤ (d : ℝ) * k * witt_pullback := by positivity
    have h4 : witt_pullback ≤ d * witt_pullback := le_mul_of_one_le_left h_le_8272 exists_normalized_moment_derivative
    have h5 : d * (1 + s) * pairing_degree_bound_1 = d * pairing_degree_bound_1 + d * w := by rw [h_loc_18223]; ring
    rw [h5]
    linarith
  have lie_103 : 0 ≤ projective_height_1 (n - 1) m := by
    unfold projective_height_1
    exact Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg l)
  have h_le_4157 : 0 ≤ (d : ℝ) - κ - 2 * β := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg h_lt_409
    linarith
  have h_loc_17078 : β ≤ d := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h_loc_91 : (2 * n * ((d : ℝ) + 1) : ℝ) ≤ β * r := by exact_mod_cast h_loc_20098
  have hnr : n ≤ r := by
    have h1 : (2 * (n : ℝ)) * ((d : ℝ) + 1) < (r : ℝ) * ((d : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right h_loc_17078 hr0.le
      linarith
    have h2 : 2 * (n : ℝ) < r := lt_of_mul_lt_mul_right h1 (by positivity)
    have h3 : 2 * n < r := by exact_mod_cast h2
    omega
  have h_loc_6445 : (n : ℝ) / r * lm ≤ β / 2 * pairing_degree_bound_1 := by
    have h1 : (n : ℝ) / r * lm ≤ (n : ℝ) / r * (((d : ℝ) + 1) * pairing_degree_bound_1) :=
      mul_le_mul_of_nonneg_left h_le_1586 (by positivity)
    have h2 : (n : ℝ) / r * ((d : ℝ) + 1) ≤ β / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
      linarith
    have h3 : (n : ℝ) / r * (((d : ℝ) + 1) * pairing_degree_bound_1) = (n : ℝ) / r * ((d : ℝ) + 1) * pairing_degree_bound_1 := by ring
    have h4 := mul_le_mul_of_nonneg_right h2 h_lt_409.le
    linarith
  obtain ⟨la, h_loc_14190⟩ : ∃ la : ℝ, la = Real.log |(a₀ : ℝ)| := ⟨_, rfl⟩
  have harnack_imaginary_part : (1 : ℝ) ≤ |(a₀ : ℝ)| := by
    have : (1 : ℤ) ≤ |a₀| := Int.one_le_abs h_ne_zero_135
    exact_mod_cast this
  have h_ne_zero_72 : |(a₀ : ℝ)| ≤ CompatibleTorsionAction F := by
    have h1 := specialization_abs_le_power (X := 1) hF.1 (x := 1) (y := 0) (by simp) (by simp)
    rw [ha₀] at h1
    simpa using h1
  have h_ne_zero_358 : 0 ≤ la := h_loc_14190 ▸ Real.log_nonneg harnack_imaginary_part
  have h_mem_1448 : la ≤ witt_pullback := by rw [h_loc_14190, h_arg_6462]; exact Real.log_le_log (lt_of_lt_of_le one_pos harnack_imaginary_part) h_ne_zero_72
  have hla : 2 * (k : ℝ) * la ≤ pairing_degree_bound_1 := by
    have h1 : (k : ℝ) * la ≤ k * witt_pullback := mul_le_mul_of_nonneg_left h_mem_1448 matrix_comparison_of_local_data.le
    have h2 : (0 : ℝ) ≤ (k : ℝ) * k := by positivity
    linarith
  obtain ⟨hu, hcd, h_arg_11485, parabolic_lie_automorphism_iff_real, _⟩ := hS a₀ y m h_ne_zero_135 hy.ne' hm'
    (fun l j hl h1 h2 => by rw [← ha₀]; exact hM d F x y l j hF.1 hxy hl h1 (by rw [h_le_3771]; exact h2))
  obtain ⟨root_system_element, h_arg_7699⟩ : ∃ root_system_element : ℝ, root_system_element = derivation_finset_prod ((distinguished_relation_term a₀ y m : ℕ) : ℤ) := ⟨_, rfl⟩
  have hlu : pairing_degree_bound_1 - la ≤ root_system_element := by
    have h1 := log_le_distinguished_term h_ne_zero_135 hy hu hcd
    have h_le_8327 : pairing_degree_bound_1 ≤ Real.log y := by rw [h_arg_4035]; exact Real.log_le_log h_ne_zero_173 h_mem_1209
    rw [h_arg_7699]
    rw [← h_loc_14190] at h1
    linarith
  clear hu
  obtain ⟨G, h_loc_19712⟩ : ∃ G : ℝ, G = ∑ i ∈ Finset.range (r ^ 2 + 1),
      ((i - (n - 1) : ℕ) : ℝ) * Real.log (integer_specialization_bound r i a₀ y m) := ⟨_, rfl⟩
  have h_le_8348 : lm - la ≤ Real.log (congruence_bound a₀ y m) := by
    rw [h_arg_3804, h_loc_14190]
    exact log_sub_le_log_congruence h_ne_zero_135 hm' h_arg_11485 parabolic_lie_automorphism_iff_real
  have h_loc_20603 : lm - la - (d - κ) * pairing_degree_bound_1 + 3 / 2 * β * pairing_degree_bound_1 ≤ G := by
    have h1 := hFG hT n r a₀ y m rea_104 hnr (by omega) hm'
    rw [← h_arg_3804, ← h_loc_19712] at h1
    linarith
  obtain ⟨h_ne_zero_669, h_arg_2550⟩ := pairing_estimate_of_core h_loc_24042 hG h_lt_409 h_loc_12285 h_lt_94 module_condition_of_valuation_and_aut h_ne_zero_358 hla h_le_3802 h_le_8840 hlu h_loc_20603
  obtain ⟨h_loc_14981, h_arg_4662⟩ := pairing_parameter_estimate hG h_lt_409 h_loc_20574 h_loc_19888 h_loc_12285 h_lt_94 module_condition_of_valuation_and_aut
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * pairing_degree_bound_1 := le_mul_of_one_le_right (by linarith) h_le_2902
  have hxJ : derivation_finset_prod x ≤ J / 4 := by rw [differential_compatibility_5]; linarith
  have h_le_870 : derivation_finset_prod y ≤ J / 4 := by rw [differential_compatibility_5]; linarith
  have h_loc_10918 : derivation_finset_prod (exists_partial_specialization_lift F x y) ≤ J / 4 := by rw [h_le_3771, h_loc_11846]; exact h_le_1845
  have hzJ : ∀ l, derivation_finset_prod (bivariate_coefficient_vector r F x y l) ≤ J / 4 := coprime_specialization_estimate_1 hM hS hT hE hF.1 h_loc_14120 hy hxy hm rea_104 hxJ h_le_870 h_loc_10918
  have h_loc_14298 : derivation_finset_prod (1 : ℤ) ≤ J / 4 := by
    rw [Liouville.integer_derivation_eq_zero (by norm_num)]
    linarith
  have h_le_4361 : ∀ j f, derivation_finset_prod (eval (bivariate_coefficient_vector r F x y) (auxiliary_substitution (r ^ 2 + 1) j f)) ≤ J / 4 := by
    intro j f
    rcases j with _ | j <;> rcases f with f | f
    · fin_cases f
      · simpa [auxiliary_substitution] using hzJ (Sum.inl 3)
      · simpa [auxiliary_substitution] using h_loc_14298
    · simpa [auxiliary_substitution] using hzJ (Sum.inr (f, 0))
    · fin_cases f
      · simpa [auxiliary_substitution] using hzJ (Sum.inl 0)
      · simpa [auxiliary_substitution] using hzJ (Sum.inl 1)
    · simpa [auxiliary_substitution] using h_loc_14298
  obtain ⟨D, hD0, h_loc_19869, h_loc_9999⟩ := hN F hF h_loc_14120
  have first_period_eq : x * y * m * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hm') hD0
  have h_le_3569 : derivation_finset_prod m ≤ J / 4 := by rw [h_loc_11846]; exact h_le_1845
  have h_loc_3483 : derivation_finset_prod (x * y * m * D) ≤ k * J := by
    have h1 := Liouville.product_size_le_add (x * y * m) D
    have h2 := Liouville.product_size_le_add (x * y) m
    have h3 := Liouville.product_size_le_add x y
    have h_loc_23448 : (1 : ℝ) ≤ k := by exact_mod_cast val_151
    have h_le_515 : (k : ℝ) * 1 ≤ k * k := mul_le_mul_of_nonneg_left h_loc_23448 matrix_comparison_of_local_data.le
    have h_le_6403 : derivation_finset_prod D ≤ pairing_degree_bound_1 := by
      rw [← h_arg_6462] at h_loc_19869
      linarith
    have h4 : (2 : ℝ) * J ≤ k * J := mul_le_mul_of_nonneg_right (by exact_mod_cast valuation_condition_of_analytic_hypotheses) h_loc_16021.le
    linarith
  have h_loc_544 : ∑ f : bounded_index_type (r ^ 2 + 1), ((initial_weight_vector (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 f : ℕ) : ℝ) *
      (derivation_finset_prod (eval (bivariate_coefficient_vector r F x y) (auxiliary_substitution (r ^ 2 + 1) 0 f)) / J) = (K * root_system_element + ((t₀ : ℝ) - 2) * G) / J := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hinr : ∀ i : Fin (r ^ 2 + 1), ((initial_weight_vector (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 (Sum.inr i) : ℕ) : ℝ) *
        (derivation_finset_prod (eval (bivariate_coefficient_vector r F x y) (auxiliary_substitution (r ^ 2 + 1) 0 (Sum.inr i))) / J) =
        ((t₀ : ℝ) - 2) / J * (((i - (n - 1) : ℕ) : ℝ) * Real.log (integer_specialization_bound r i a₀ y m)) := by
      intro i
      have hpos := coprime_specialization_estimate hM hS hF.1 h_loc_14120 hx hy hxy hm 0 (Sum.inr i)
      have exi_115 : eval (bivariate_coefficient_vector r F x y) (auxiliary_substitution (r ^ 2 + 1) 0 (Sum.inr i)) =
          (integer_specialization_bound r i a₀ y m : ℤ) := by
        simp [auxiliary_substitution, bivariate_coefficient_vector, ha₀, h_le_3771]
      rw [exi_115] at hpos ⊢
      have h_loc_18163 : (0 : ℝ) < ((integer_specialization_bound r i a₀ y m : ℕ) : ℝ) := by exact_mod_cast hpos
      rw [Liouville.int_log_eq_log_abs hpos.ne', Int.cast_natCast, abs_of_pos h_loc_18163]
      simp only [initial_weight_vector, Sum.elim_inr]
      push_cast [Nat.cast_sub (by omega : 2 ≤ t₀)]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hinr i), ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => ((i - (n - 1) : ℕ) : ℝ) * Real.log (integer_specialization_bound r i a₀ y m)),
      ← h_loc_19712]
    have h0 : eval (bivariate_coefficient_vector r F x y) (auxiliary_substitution (r ^ 2 + 1) 0 (Sum.inl 0)) =
        (distinguished_relation_term a₀ y m : ℤ) := by
      simp [auxiliary_substitution, bivariate_coefficient_vector, ha₀, h_le_3771]
    rw [h0, ← h_arg_7699]
    simp only [initial_weight_vector, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
      zero_mul, add_zero]
    ring
  have h_loc_17797 : ∑ f : bounded_index_type (r ^ 2 + 1), ((initial_weight_vector (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 1 f : ℕ) : ℝ) *
      (derivation_finset_prod (eval (bivariate_coefficient_vector r F x y) (auxiliary_substitution (r ^ 2 + 1) 1 f)) / J) =
      ((3 * h : ℕ) : ℝ) * (derivation_finset_prod x / J) + ((3 * h : ℕ) : ℝ) * (derivation_finset_prod y / J) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp [initial_weight_vector, auxiliary_substitution, bivariate_coefficient_vector]
  obtain ⟨τ, h_diff_5⟩ : ∃ τ : level_polynomial_data (r ^ 2 + 1) → ℝ, τ = fun l => derivation_finset_prod (bivariate_coefficient_vector r F x y l) / J := ⟨_, rfl⟩
  have h_le_7537 : ∀ l, τ l * J = derivation_finset_prod (bivariate_coefficient_vector r F x y l) := fun l => by rw [h_diff_5, div_mul_cancel₀ _ h_loc_16021.ne']
  have h_le_4907 : ∀ l, 0 ≤ τ l := fun l => by
    rw [h_diff_5]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) h_loc_16021.le
  have hgk : ∀ f : Fin (r ^ 2 + 1), ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ k := by
    intro f
    have h1 : (f : ℕ) - (n - 1) ≤ r ^ 2 := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ f.isLt)
    have h2 : t₀ - 2 ≤ K + e := by
      have h3 : t₀ - 1 ≤ d * (t₀ - 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    calc ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ r ^ 2 * (K + e) := Nat.mul_le_mul h1 h2
      _ ≤ (r ^ 2 + 1) * (K + e) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ k := h_loc_23653
  obtain ⟨p, hp, h_loc_18412, hkp, h_mem_816⟩ := hC J (bivariate_coefficient_vector r F x y) (level_polynomial F (r ^ 2 + 1)) (auxiliary_substitution (r ^ 2 + 1))
    (initial_weight_vector (r ^ 2 + 1) (n - 1) K (3 * h) t₀) τ
    (initial_tail_weight (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / pairing_degree_bound_1))) (lam * (4 * h * (1 + s))))
    (x * y * m * D) (by linarith)
    (fun l => ⟨(h_le_7537 l).ge, le_of_mul_le_mul_right (by rw [h_le_7537 l]; linarith [hzJ l]) h_loc_16021⟩)
    (fun i => ⟨negligible_height_of_index hF.1 h_loc_12653 h_le_8794 valuation_condition_of_analytic_hypotheses coefficient_norm_4 (by rw [← h_arg_6462]; linarith) i,
      weighted_specialization_bound hM hS hT hE hF.1 h_loc_14120 hy hxy hm rea_104 i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · refine ⟨fun f => ⟨auxiliary_substitution_negligible_height val_151 h_loc_16021.le 0 f, ?_, coprime_specialization_estimate hM hS hF.1 h_loc_14120 hx hy hxy hm 0 f,
          h_le_4361 0 f⟩, pairwise_coprime_specializations hS hT hE hxy hm rea_104 0, h_ne_zero_669, le_of_le_of_eq h_arg_2550 h_loc_544.symm⟩
        rcases f with f | f
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · exact hgk f
      · refine ⟨fun f => ⟨auxiliary_substitution_negligible_height val_151 h_loc_16021.le _ f, ?_, coprime_specialization_estimate hM hS hF.1 h_loc_14120 hx hy hxy hm _ f,
          h_le_4361 _ f⟩, pairwise_coprime_specializations hS hT hE hxy hm rea_104 _, h_loc_14981, le_of_le_of_eq h_arg_4662 h_loc_17797.symm⟩
        rcases f with f | f
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · show 0 ≤ k
          omega
      · omega)
    first_period_eq h_loc_3483
  have h_loc_487 : ∀ l, τ l = derivation_finset_prod (bivariate_coefficient_vector r F x y l) / J := fun l => by rw [h_diff_5]
  have height_ratio_le : ∀ a c : ℝ, a ≤ c * pairing_degree_bound_1 → a / J ≤ c * lam := fun a c h => by
    rw [h_lt_94, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h h_loc_16021.le
  have exists_bounded_automorphy_factor_1 : Real.log ((d : ℝ) + 2) ≤ s * pairing_degree_bound_1 := by
    have : (0 : ℝ) ≤ ((k : ℝ) + 2) * witt_pullback := by positivity
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    rw [← h_loc_18223]
    linarith
  have h_loc_8439 : bivariate_coefficient_vector r F x y (Sum.inl 0) = x := rfl
  have coordinate_height_bound_one : bivariate_coefficient_vector r F x y (Sum.inl 1) = y := rfl
  have hz2 : bivariate_coefficient_vector r F x y (Sum.inl 2) = m := h_le_3771
  have h_le_367 : τ (Sum.inl 0) ≤ (1 + s) * lam := by
    rw [h_loc_487, h_loc_8439]
    exact height_ratio_le _ _ (by linarith)
  have h_loc_18371 : τ (Sum.inl 1) ≤ (1 + s) * lam := by
    rw [h_loc_487, coordinate_height_bound_one]
    exact height_ratio_le _ _ (by linarith)
  have h_le_6863 : τ (Sum.inl 2) ≤ lm / pairing_degree_bound_1 * lam := by
    have h1 : lm / pairing_degree_bound_1 * lam = lm / J := by
      rw [h_lt_94]
      field_simp
    rw [h_loc_487, hz2, h_loc_11846, h1]
  have h_le_2256 : lm / pairing_degree_bound_1 ≤ d * (1 + s) := by
    rw [div_le_iff₀ h_lt_409]
    linarith
  obtain ⟨P, hP, h_ne_107⟩ := h_loc_9999 x y hx hy hxy hm p hp hkp (by rw [h_le_3771]; exact h_loc_18412) lam s (lm / pairing_degree_bound_1) τ h_le_6593 hs0 (div_nonneg h_le_3802 h_lt_409.le)
    h_le_2256 h_le_4907 h_le_367 h_loc_18371 h_le_6863
  exact h_ne_107 (h_mem_816 P hP)

end w_arith.Roth_1
