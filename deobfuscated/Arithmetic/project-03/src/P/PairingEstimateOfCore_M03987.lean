module
public import P.PolynomialEstimateOfPrimeIdeal_M04309

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open MvPolynomial

theorem pairing_estimate_of_core (h_loc_24042 : polynomial_elimination_condition_16) {n d k r K h e t₀ : ℕ} {κ β pairing_degree_bound_1 la lm root_system_element G J lam s : ℝ}
    (hG : effective_polynomial_estimate_1 n d k r K h e t₀ (κ + β) β) (hlH : 0 < pairing_degree_bound_1) (blo_104 : J = 4 * ((d : ℝ) + 2) * pairing_degree_bound_1)
    (homogeneous_pred : lam = pairing_degree_bound_1 / J) (hs : s = 1 / ((K : ℝ) + e)) (h_ne_zero_358 : 0 ≤ la) (hla : 2 * k * la ≤ pairing_degree_bound_1) (h_le_3802 : 0 ≤ lm)
    (hlm : lm ≤ d * (1 + s) * pairing_degree_bound_1) (hlu : pairing_degree_bound_1 - la ≤ root_system_element) (h_loc_20603 : lm - la - (d - κ) * pairing_degree_bound_1 + 3 / 2 * β * pairing_degree_bound_1 ≤ G) :
    0 ≤ lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / pairing_degree_bound_1)) ∧
      lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / pairing_degree_bound_1)) + 1 / k ≤
        (K * root_system_element + ((t₀ : ℝ) - 2) * G) / J := by
  obtain ⟨-, ht₀, polynomial_height_condition_holds_8, hn, -, -, h_le_2489, hdk, hrk, -, hdt, -, -, hnr, -, hei_109⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h_loc_522 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast polynomial_height_condition_holds_8
  have h_loc_1330 : (K : ℝ) + e ≤ k := by exact_mod_cast h_le_2489
  have h_loc_12653 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
  have h_loc_11030 : 2 * (r : ℝ) ^ 2 + 7 ≤ k := by exact_mod_cast hrk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_loc_13726 : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have hdt' : (d : ℝ) * ((t₀ : ℝ) - 1) ≤ K + e := by
    have h := hdt
    have h1 : 1 ≤ t₀ := by omega
    have : ((d * (t₀ - 1) : ℕ) : ℝ) ≤ ((K + e : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub h1] at this
    exact this
  have h_loc_7132 : 0 < J := by rw [blo_104]; positivity
  have h_loc_27 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [homogeneous_pred, blo_104]; field_simp
  have h_le_6593 : 0 ≤ lam := by rw [h_loc_27]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsk : 1 / (k : ℝ) ≤ s := by
    rw [hs]; exact one_div_le_one_div_of_le (by linarith) h_loc_1330
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_loc_8539 : (r : ℝ) ≤ k := by nlinarith
  have h_le_8150 : 1 / (k : ℝ) ≤ β := by
    have h2 : 2 * (1 : ℝ) * 1 ≤ β * r := by
      have : 2 * (1 : ℝ) * 1 ≤ 2 * (n : ℝ) * ((d : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        nlinarith
      exact_mod_cast (le_trans this (by exact_mod_cast hnr))
    have h_ne_zero_1056 : 0 ≤ β := by
      by_contra hb; push_neg at hb; nlinarith
    rw [div_le_iff₀ matrix_comparison_of_local_data]
    nlinarith
  have hlt_103 : 0 ≤ la / pairing_degree_bound_1 := div_nonneg h_ne_zero_358 hlH.le
  have hη : la / pairing_degree_bound_1 ≤ 1 / (2 * k) := by
    rw [div_le_div_iff₀ hlH (by positivity)]; linarith
  have h_le_2958 : la / pairing_degree_bound_1 ≤ β / 2 := by
    calc la / pairing_degree_bound_1 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ β / 2 := by linarith
  have h_loc_22427 : la / pairing_degree_bound_1 ≤ s / 2 := by
    calc la / pairing_degree_bound_1 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ s / 2 := by linarith
  have first_period_eq : 0 ≤ lm / pairing_degree_bound_1 := div_nonneg h_le_3802 hlH.le
  have hM : lm / pairing_degree_bound_1 ≤ (1 + s) * d := by
    rw [div_le_iff₀ hlH]; linarith
  have h_le_8718 : (1 - la / pairing_degree_bound_1) * pairing_degree_bound_1 ≤ root_system_element := by
    have : (1 - la / pairing_degree_bound_1) * pairing_degree_bound_1 = pairing_degree_bound_1 - la := by field_simp
    rw [this]; exact hlu
  have hG' : (lm / pairing_degree_bound_1 - la / pairing_degree_bound_1 - (d - (κ + β)) + β / 2) * pairing_degree_bound_1 ≤ G := by
    have : (lm / pairing_degree_bound_1 - la / pairing_degree_bound_1 - (d - (κ + β)) + β / 2) * pairing_degree_bound_1 = lm - la - (d - κ) * pairing_degree_bound_1 + 3 / 2 * β * pairing_degree_bound_1 := by
      field_simp; ring
    rw [this]; exact h_loc_20603
  have h_loc_3471 := h_loc_24042 d K e t₀ k (κ + β) β (la / pairing_degree_bound_1) s pairing_degree_bound_1 (lm / pairing_degree_bound_1) root_system_element G (by omega) hs hlt_103 h_le_2958 h_loc_22427 hlH.le first_period_eq
    hM ht₀ (by exact_mod_cast matrix_comparison_of_local_data) h_le_8718 hG' hei_109
  have module_condition_of_valuation_and_aut : (0 : ℝ) ≤ (1 + s) * d := by positivity
  refine ⟨mul_nonneg h_le_6593 ?_, ?_⟩
  · have h1 : ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / pairing_degree_bound_1) ≤ ((t₀ : ℝ) - 1) * ((1 + s) * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : ((t₀ : ℝ) - 1) * ((1 + s) * d) ≤ (1 + s) * (K + e) := by
      have : ((t₀ : ℝ) - 1) * ((1 + s) * d) = (1 + s) * ((d : ℝ) * ((t₀ : ℝ) - 1)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hdt' (by linarith)
    linarith
  · rw [le_div_iff₀ h_loc_7132]
    have h_loc_3267 : lam * J = pairing_degree_bound_1 := by rw [homogeneous_pred]; field_simp
    have h_loc_12468 : 1 / (k : ℝ) * J = 4 * ((d : ℝ) + 2) * pairing_degree_bound_1 / k := by rw [blo_104]; field_simp
    have : (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / pairing_degree_bound_1)) + 1 / k) * J =
        (1 + s) * (K + e) * pairing_degree_bound_1 - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / pairing_degree_bound_1) * pairing_degree_bound_1 + 4 * ((d : ℝ) + 2) * pairing_degree_bound_1 / k := by
      rw [add_mul, h_loc_12468]
      have : lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / pairing_degree_bound_1)) * J =
          (lam * J) * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / pairing_degree_bound_1)) := by ring
      rw [this, h_loc_3267]; ring
    rw [this]
    exact h_loc_3471

theorem pairing_parameter_estimate {n d k r K h e t₀ : ℕ} {κ β pairing_degree_bound_1 lx ly J lam s : ℝ} (hG : effective_polynomial_estimate_1 n d k r K h e t₀ κ β)
    (hlH : 0 < pairing_degree_bound_1) (h_le_2154 : pairing_degree_bound_1 ≤ lx) (h_loc_8379 : pairing_degree_bound_1 ≤ ly) (blo_104 : J = 4 * ((d : ℝ) + 2) * pairing_degree_bound_1) (homogeneous_pred : lam = pairing_degree_bound_1 / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧
      lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h : ℕ) * (ly / J) := by
  obtain ⟨hh, -, polynomial_height_condition_holds_8, -, -, -, -, hdk, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h_loc_522 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast polynomial_height_condition_holds_8
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h_loc_12653 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have h_loc_7132 : 0 < J := by rw [blo_104]; positivity
  have h_loc_27 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [homogeneous_pred, blo_104]; field_simp
  have h_le_6593 : 0 ≤ lam := by rw [h_loc_27]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have h_le_1065 : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) h_loc_522
  refine ⟨mul_nonneg h_le_6593 (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [homogeneous_pred]; exact div_le_div_of_nonneg_right h_le_2154 h_loc_7132.le
  have hy : lam ≤ ly / J := by rw [homogeneous_pred]; exact div_le_div_of_nonneg_right h_loc_8379 h_loc_7132.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  have h_loc_18248 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
  have exists_bounded_automorphy_factor_1 : (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left h_le_1065 (by positivity)
  have hk : 1 / (k : ℝ) ≤ h * lam := by
    calc 1 / (k : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) h_loc_12653
      _ = 1 * lam := by rw [h_loc_27, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' h_le_6593
  push_cast at hx3 h_loc_18248 ⊢
  have h5 : lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith

end w_arith.Roth_1
