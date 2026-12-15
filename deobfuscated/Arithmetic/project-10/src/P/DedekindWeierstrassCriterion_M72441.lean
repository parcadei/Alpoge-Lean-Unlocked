module

public import P.FinitePlaceOrder_M44073

public section

namespace Corollaries_1

open AbcStatement_1 Height IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma conductor_eq_zero_of_min_disc_zero {v : HeightOneSpectrum (𝓞 F)}
    {W : WeierstrassCurve F} (h : minDiscOrd_1 v W = 0) : condExp_1 v W = 0 := by
  simp [condExp_1, h]

private lemma conductor_exponent_le_two (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    condExp_1 v W ≤ 2 := by
  unfold condExp_1
  split_ifs <;> norm_num

private lemma log_tame_conductor_le_sum {S : Finset (HeightOneSpectrum (𝓞 F))}
    {W : WeierstrassCurve F} (hS : ∀ v ∉ S, minDiscOrd_1 v W = 0) :
    logTameCond_1 W ≤ (∑ v ∈ S, 2 * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold logTameCond_1
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast conductor_exponent_le_two v W)
      (log_natCast_nonneg _)
  · intro v wed_100
    by_contra h_mem_1658
    exact wed_100 (by simp [conductor_eq_zero_of_min_disc_zero (hS v h_mem_1658)])

theorem dedekind_weierstrass_criterion_8 : szpiro_height_condition_1 := by
  intro blo_104 F _ _ S
  obtain ⟨A, hA⟩ := blo_104 1 one_pos (finrank ℚ F)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine (finite_setOfPred_logHeight₁_le F
    (((6 + 1) * ((∑ v ∈ S, 2 * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
      A * (1 + log |(discr F : ℝ)|)) * finrank ℚ F)).subset ?_
  rintro j ⟨W, hΔ, rfl, hS⟩
  change logHeight₁ (jInv_1 W) ≤ _
  rw [← div_le_iff₀ hd]
  calc logHeight₁ (jInv_1 W) / finrank ℚ F = ht (jInv_1 W) := rfl
    _ ≤ (6 + 1) * logTameCond_1 W + A * (1 + log |(discr F : ℝ)|) := hA F rfl W hΔ
    _ ≤ _ := by gcongr; exact log_tame_conductor_le_sum hS

end Corollaries_1
