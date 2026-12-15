module
public import P.DiscriminantNormLeExp_M59015
public import P.NormExpTwoPiMul_M16071

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma half_le_im_of_mem_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) : 1 / 2 ≤ τ.im := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hpos := τ.im_pos
  nlinarith

private lemma constant_le_exp_hundred : (108000 : ℝ) ≤ Real.exp 100 := by
  have h_loc_12469 : (26 : ℝ) ≤ Real.exp 25 := by linarith [Real.add_one_le_exp (25 : ℝ)]
  have finite_prime_condition_of_max_valuation_diff : Real.exp 100 = Real.exp 25 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [finite_prime_condition_of_max_valuation_diff]
  calc (108000 : ℝ) ≤ 26 ^ 4 := by norm_num
    _ ≤ Real.exp 25 ^ 4 := pow_le_pow_left₀ (by norm_num) h_loc_12469 4

private lemma norm_modular_discriminant_eq_div (τ : ℍ) :
    ‖modular_discriminant τ‖ = ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖ := by
  rw [modular_discriminant, norm_div, norm_pow]

private lemma norm_j_le_exp (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    ‖modular_discriminant τ‖ ≤ Real.exp (2 * π * τ.im + 100) := by
  set e := Real.exp (2 * π * τ.im) with he
  have he0 : 0 < e := Real.exp_pos _
  have hinv : Real.exp (-2 * π * τ.im) = e⁻¹ := by
    rw [he, ← Real.exp_neg]; ring_nf
  have hD := discriminant_norm_lower_bound_1 τ hτ
  rw [hinv] at hD
  have hE := eisenstein_four_norm_le_four τ hτ
  have specialize_rename_eq_aeval : ‖ModularForm.E₄ τ‖ ^ 3 ≤ 30 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hE 3
  have hpos : 0 < e⁻¹ / 4 := by positivity
  rw [norm_modular_discriminant_eq_div, Real.exp_add, ← he]
  calc ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖
      ≤ ‖ModularForm.E₄ τ‖ ^ 3 / (e⁻¹ / 4) :=
        div_le_div_of_nonneg_left (by positivity) hpos hD
    _ ≤ 30 ^ 3 / (e⁻¹ / 4) := div_le_div_of_nonneg_right specialize_rename_eq_aeval hpos.le
    _ = 108000 * e := by field_simp; norm_num
    _ ≤ Real.exp 100 * e := mul_le_mul_of_nonneg_right constant_le_exp_hundred he0.le
    _ = e * Real.exp 100 := mul_comm _ _

private lemma exp_le_norm_j (τ : ℍ) (hτ : 2 ≤ τ.im) :
    Real.exp (2 * π * τ.im - 100) ≤ ‖modular_discriminant τ‖ := by
  have hτ' : 1 / 2 ≤ τ.im := by linarith
  set e := Real.exp (2 * π * τ.im) with he
  have he0 : 0 < e := Real.exp_pos _
  have hinv : Real.exp (-2 * π * τ.im) = e⁻¹ := by
    rw [he, ← Real.exp_neg]; ring_nf
  have hD := discriminant_norm_le_exp τ hτ'
  rw [hinv] at hD
  have hlt_101 : 0 < ‖ModularForm.discriminant τ‖ := by
    have := discriminant_norm_lower_bound_1 τ hτ'
    exact lt_of_lt_of_le (by positivity) this
  have hE : 1 / 2 ≤ ‖ModularForm.E₄ τ‖ := by
    have h1 := eisenstein_geometric_error_bound τ hτ
    have h2 := norm_sub_norm_le (1 : ℂ) (ModularForm.E₄ τ)
    rw [norm_sub_rev] at h2
    simp only [norm_one] at h2
    linarith
  have specialize_rename_eq_aeval : (1 / 2 : ℝ) ^ 3 ≤ ‖ModularForm.E₄ τ‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hE 3
  have h_loc_18083 : (32 : ℝ) ≤ Real.exp 100 := le_trans (by norm_num) constant_le_exp_hundred
  rw [norm_modular_discriminant_eq_div, Real.exp_sub, ← he]
  calc e / Real.exp 100 ≤ e / 32 := div_le_div_of_nonneg_left he0.le (by norm_num) h_loc_18083
    _ = (1 / 2) ^ 3 / (4 * e⁻¹) := by field_simp; norm_num
    _ ≤ ‖ModularForm.E₄ τ‖ ^ 3 / (4 * e⁻¹) := div_le_div_of_nonneg_right specialize_rename_eq_aeval (by positivity)
    _ ≤ ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖ :=
        div_le_div_of_nonneg_left (by positivity) hlt_101 hD

theorem complex_matrix_group_property : torsion_coordinate_polynomial_valuation_condition := by
  intro τ hτ
  have hy := half_le_im_of_mem_fd hτ
  have hpi := Real.pi_pos
  have h_loc_22461 := Real.pi_le_four
  have hnn : 0 ≤ log⁺ ‖modular_discriminant τ‖ := Real.posLog_nonneg
  rw [abs_le]
  constructor
  ·
    rcases lt_or_ge τ.im 2 with h2 | h2
    · nlinarith
    · have hei_109 := exp_le_norm_j τ h2
      have h_lt_753 : 0 < ‖modular_discriminant τ‖ := lt_of_lt_of_le (Real.exp_pos _) hei_109
      have exh_100 : 2 * π * τ.im - 100 ≤ Real.log ‖modular_discriminant τ‖ := by
        rw [← Real.log_exp (2 * π * τ.im - 100)]
        exact Real.log_le_log (Real.exp_pos _) hei_109
      have : Real.log ‖modular_discriminant τ‖ ≤ log⁺ ‖modular_discriminant τ‖ := by
        rw [Real.posLog_apply]; exact le_max_right _ _
      linarith
  ·
    have height_linear_forms_le := norm_j_le_exp τ hy
    have exh_100 : Real.log ‖modular_discriminant τ‖ ≤ 2 * π * τ.im + 100 := by
      rcases (norm_nonneg (modular_discriminant τ)).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]; nlinarith
      · rw [← Real.log_exp (2 * π * τ.im + 100)]
        exact Real.log_le_log h0 height_linear_forms_le
    have : log⁺ ‖modular_discriminant τ‖ ≤ 2 * π * τ.im + 100 := by
      rw [Real.posLog_apply]
      exact max_le (by nlinarith) exh_100
    linarith

end Corollaries_1
