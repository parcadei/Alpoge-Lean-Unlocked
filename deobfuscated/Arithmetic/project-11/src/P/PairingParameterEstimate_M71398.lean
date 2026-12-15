import P.DegreeGrowthBound_M10391

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1 MvPolynomial

theorem pairing_parameter_estimate_1 {n d k K h e t₀ : ℕ} {κ pairing_degree_bound_1 ly J lam s : ℝ} (hG : degree_growth_condition_2 n d k K
    h e t₀ κ) (hlH : 0 < pairing_degree_bound_1)
    (h_loc_8379 : pairing_degree_bound_1 ≤ ly) (blo_104 : J = 4 * ((d : ℝ) + 2) * pairing_degree_bound_1) (homogeneous_pred : lam = pairing_degree_bound_1 / J) (hs : s = 1 / ((K : ℝ) +
        e)) :
    0 ≤ lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) ∧
      lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) + 1 / k ≤ K * (ly / J) := by
  obtain ⟨-, -, polynomial_height_condition_holds_8, -, -, -, -, -, -, height_linear_forms_le, hei_109⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h_loc_522 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast polynomial_height_condition_holds_8
  have h_loc_7132 : 0 < J := by rw [blo_104]; positivity
  have h_loc_27 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [homogeneous_pred, blo_104]; field_simp
  have h_le_6593 : 0 ≤ lam := by rw [h_loc_27]; positivity
  have hsK : (1 + s) * ((K : ℝ) + e) = K + e + 1 := by
    rw [hs]; field_simp
  rw [hsK]
  refine ⟨mul_nonneg h_le_6593 (by linarith), ?_⟩
  have h1 : (K : ℝ) * lam ≤ K * (ly / J) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
    rw [homogeneous_pred]; exact div_le_div_of_nonneg_right h_loc_8379 h_loc_7132.le
  have h2 : 1 / (k : ℝ) ≤ lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by
    have h3 : 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1) - e - 1 := by linarith
    calc 1 / (k : ℝ) = 1 / (4 * ((d : ℝ) + 2)) * (4 * ((d : ℝ) + 2) / k) := by
          field_simp
      _ ≤ _ := by rw [h_loc_27]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 : lam * ((K : ℝ) + e + 1 - κ * ((t₀ : ℝ) - 1)) =
      K * lam - lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by ring
  rw [h4]
  linarith

theorem pairing_degree_estimate {n d k K h e t₀ : ℕ} {κ pairing_degree_bound_1 lx ly J lam s : ℝ} (hG : degree_growth_condition_2 n d k
    K h e t₀ κ) (hlH : 0 < pairing_degree_bound_1)
    (h_le_2154 : pairing_degree_bound_1 ≤ lx) (h_loc_8379 : pairing_degree_bound_1 ≤ ly) (blo_104 : J = 4 * ((d : ℝ) + 2) * pairing_degree_bound_1) (homogeneous_pred : lam = pairing_degree_bound_1 / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧ lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h
        : ℕ) * (ly / J) := by
  obtain ⟨-, hh, polynomial_height_condition_holds_8, -, -, -, -, hdk, -, -, -⟩ := hG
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
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx
      (Nat.cast_nonneg _)
  have h_loc_18248 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy
      (Nat.cast_nonneg _)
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

end ExplicitBounds_1.PolynomialGrowthBounds
