module

public import P.ArithmeticProjectorCondition_M22359

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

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

theorem weierstrass_dedekind_condition_2 : bad_place_j_height_of_conductor_bound := by
  intro A hH d F _ _ hd S W hΔ hS
  have blo_104 := hH d 0 F hd W hΔ
  have h_loc_24122 : (6 + 1 / (((0 : ℕ) : ℝ) + 1)) = 7 := by norm_num
  rw [h_loc_24122] at blo_104
  have hT := log_tame_conductor_le_sum hS
  rw [hd, ← Finset.mul_sum] at hT
  have hconst : ((szpiro_degree_bound A d : ℕ) : ℝ) = (szpiro_bound_of_binary_function A d 0 : ℝ) := rfl
  have h7 : 7 * logTameCond_1 W ≤ 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d := by
    calc 7 * logTameCond_1 W
        ≤ 7 * ((2 * ∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d) := by gcongr
      _ = 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d := by ring
  rw [hconst]
  linarith

end Corollaries_1
