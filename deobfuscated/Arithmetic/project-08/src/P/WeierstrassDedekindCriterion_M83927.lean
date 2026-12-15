module
public import P.FinitePlaceOrder_M44073

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 NumberField Real Module

private lemma delta_ratio_mem_interval {δ : ℝ} (hδ : 0 < δ) :
    0 < δ / (36 + 5 * δ) ∧ δ / (36 + 5 * δ) < 1 / 5 := by
  have hc : 0 < 36 + 5 * δ := by linarith
  refine ⟨div_pos hδ hc, ?_⟩
  rw [div_lt_div_iff₀ hc (by norm_num)]
  linarith

private lemma linear_error_absorption {δ X L A D : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D)
    (h : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * X ≤
      (1 + δ / (36 + 5 * δ)) * (L + 8) + A * (1 + D)) :
    X ≤ (6 + δ) * L + ((36 + 5 * δ) / 6 * max A 0 + 8 * (6 + δ)) * (1 + D) := by
  have hc : 0 < 36 + 5 * δ := by linarith
  have e1 : (1 - 5 * (δ / (36 + 5 * δ))) / 6 = 6 / (36 + 5 * δ) := by
    field_simp; ring
  have e2 : 1 + δ / (36 + 5 * δ) = (36 + 6 * δ) / (36 + 5 * δ) := by
    field_simp; ring
  rw [e1, e2] at h
  have h' : X ≤ (6 + δ) * (L + 8) + (36 + 5 * δ) / 6 * (A * (1 + D)) := by
    have hk : 0 < (36 + 5 * δ) / 6 := by positivity
    have := mul_le_mul_of_nonneg_left h hk.le
    have l1 : (36 + 5 * δ) / 6 * (6 / (36 + 5 * δ) * X) = X := by field_simp
    have exists_square_decomposition_of_quartic : (36 + 5 * δ) / 6 * ((36 + 6 * δ) / (36 + 5 * δ) * (L + 8) + A * (1 + D)) =
        (6 + δ) * (L + 8) + (36 + 5 * δ) / 6 * (A * (1 + D)) := by
      field_simp; ring
    linarith
  have hA : A * (1 + D) ≤ max A 0 * (1 + D) :=
    mul_le_mul_of_nonneg_right (le_max_left A 0) (by linarith)
  have hA' : (36 + 5 * δ) / 6 * (A * (1 + D)) ≤ (36 + 5 * δ) / 6 * (max A 0 * (1 + D)) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have h_loc_9582 : 8 * (6 + δ) ≤ 8 * (6 + δ) * (1 + D) := by nlinarith
  nlinarith

private lemma log_abs_number_field_discr_nonneg_1 (F : Type) [Field F] [NumberField F] :
    0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem weierstrass_dedekind_criterion_3 : szpiro_uniform_condition := by
  intro h_loc_14065
  have key : ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ,
      ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
        logMinDisc_1 W ≤ (6 + δ) * logTameCond_1 W + A * (1 + log |(discr F : ℝ)|) ∧
        ht (jInv_1 W) ≤ (6 + δ) * logTameCond_1 W + A * (1 + log |(discr F : ℝ)|) := by
    intro δ hδ d
    obtain ⟨hε0, congruent_one_pow⟩ := delta_ratio_mem_interval hδ
    obtain ⟨A, hA⟩ := h_loc_14065 _ hε0 congruent_one_pow d
    refine ⟨(36 + 5 * δ) / 6 * max A 0 + 8 * (6 + δ) + log 1728, ?_⟩
    intro F _ _ hd W hW
    have hD := log_abs_number_field_discr_nonneg_1 F
    have h := hA F hd W hW
    have hmax := linear_error_absorption hδ hD h
    have exh_100 : 0 ≤ log (1728 : ℝ) := Real.log_nonneg (by norm_num)
    have h_le_6487 : 0 ≤ log 1728 * (1 + log |(discr F : ℝ)|) := by positivity
    have hM : logMinDisc_1 W ≤ max (logMinDisc_1 W) (ht (jInv_1 W) - log 1728) := le_max_left _ _
    have blo_104 : ht (jInv_1 W) - log 1728 ≤ max (logMinDisc_1 W) (ht (jInv_1 W) - log 1728) :=
      le_max_right _ _
    constructor <;> nlinarith
  exact ⟨fun δ hδ d => (key δ hδ d).imp fun A hA F _ _ hd W hW => (hA F hd W hW).1,
    fun δ hδ d => (key δ hδ d).imp fun A hA F _ _ hd W hW => (hA F hd W hW).2⟩

end Corollaries_1
