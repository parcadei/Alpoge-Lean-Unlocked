module
public import P.FinprodPos_M14107
public import P.FinrankMulHeightEqPlaceSum_M82330
public import P.WeightedLocalBoundSum_M99409

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

theorem weighted_sum_bound {L : Type} [Field L] [NumberField L] {ρ j₁ j₂ : L}
    {p N A : ℕ} {B C : ℝ} {g : HeightOneSpectrum (𝓞 L) → ℝ} (hp : 1 ≤ p) (hN : 0 < N)
    (hBC : B ≤ C) (hA : (A / p : ℝ) ≤ B * N) (hρ : ρ ≠ 0) (hg : ∀ w, 0 ≤ g w)
    (h_loc_4271 : ∀ w, local_weierstrass_bound_1 p A N ρ j₁ j₂ w (g w))
    (h_loc_1904 : ∀ σ : L →+* ℂ,
      log ‖σ ρ‖ ≤ C * N * (log⁺ ‖σ j₁‖ + log⁺ ‖σ j₂‖ + log p ^ 3)) :
    (∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal : ℝ)) / finrank ℚ L ≤
      C * (ht j₁ + ht j₂ + log p ^ 3) := by
  classical
  set d : ℝ := (finrank ℚ L : ℝ) with hd
  set S := ∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal : ℝ)
  set P₁ := ∑ᶠ w : HeightOneSpectrum (𝓞 L),
    max 0 (-(finite_place_order w j₁ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ) with hP₁
  set P₂ := ∑ᶠ w : HeightOneSpectrum (𝓞 L),
    max 0 (-(finite_place_order w j₂ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ) with hP₂
  have hG := weighted_local_bound_sum hN hg h_loc_4271
  rw [sum_order_log_norm_eq_sum_log_embeddings_1 hρ] at hG
  have hH₁ := finrank_mul_height_eq_place_sum j₁
  have hH₂ := finrank_mul_height_eq_place_sum j₂
  have h_ne_zero_1106 : 0 ≤ P₁ := finsum_nonneg fun w =>
    mul_nonneg (le_max_left _ _) (Real.log_natCast_nonneg _)
  have h_ne_zero_862 : 0 ≤ P₂ := finsum_nonneg fun w =>
    mul_nonneg (le_max_left _ _) (Real.log_natCast_nonneg _)
  have hcard : (Fintype.card (L →+* ℂ) : ℝ) = d := by
    rw [hd, NumberField.Embeddings.card L ℂ]
  have hsum : ∑ σ : L →+* ℂ, log ‖σ ρ‖ ≤
      C * N * (∑ σ : L →+* ℂ, log⁺ ‖σ j₁‖ + ∑ σ : L →+* ℂ, log⁺ ‖σ j₂‖ + d * log p ^ 3) := by
    calc ∑ σ : L →+* ℂ, log ‖σ ρ‖
        ≤ ∑ σ : L →+* ℂ, C * N * (log⁺ ‖σ j₁‖ + log⁺ ‖σ j₂‖ + log p ^ 3) :=
          Finset.sum_le_sum fun σ _ => h_loc_1904 σ
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast hN
  have h_loc_9470 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have h_loc_23794 : (0 : ℝ) ≤ (A / p : ℝ) := by positivity
  have hAC : (A / p : ℝ) ≤ C * N := hA.trans (mul_le_mul_of_nonneg_right hBC h_le_1119.le)
  have h_loc_5209 : (A / p : ℝ) * (P₁ + P₂) ≤ C * N * (P₁ + P₂) :=
    mul_le_mul_of_nonneg_right hAC (add_nonneg h_ne_zero_1106 h_ne_zero_862)
  have hlo_102 : (N : ℝ) * S ≤ (N : ℝ) * (d * (C * (ht j₁ + ht j₂ + log p ^ 3))) := by
    have : (N : ℝ) * (d * (C * (ht j₁ + ht j₂ + log p ^ 3))) =
        C * N * (d * ht j₁ + d * ht j₂ + d * log p ^ 3) := by ring
    rw [this, hH₁, hH₂]
    linarith
  have hS : S ≤ d * (C * (ht j₁ + ht j₂ + log p ^ 3)) := le_of_mul_le_mul_left hlo_102 h_le_1119
  rw [div_le_iff₀ h_loc_9470]
  linarith

end Corollaries_1
