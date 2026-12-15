module

public import P.WeierstrassRepresentationSpace_M92196

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma ht_nonneg_of_number_field (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private lemma one_le_one_add_log_discr : 1 ≤ 1 + log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

private lemma curve_height_le_normalized_prime_sum (W : WeierstrassCurve F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v ∉ S, condExp_1 v W ≤ 1) :
    elliptic_curve_height W ≤ (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold elliptic_curve_height
  gcongr
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun v wed_100 ↦ ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs
    exacts [le_rfl, Real.log_natCast_nonneg _]
  · by_contra h_mem_1658
    have h2 : condExp_1 v W ≠ 2 := by have := hS v h_mem_1658; omega
    simp [Function.mem_support, h2] at wed_100

private lemma uniform_serre_bound_of_curve_condition (hR : j_denominator_radical_height_bound) (hT : log_tame_conductor_le_and_height_nonneg) (blo_104 : bilinear_comparison_condition) :
    uniform_serre_bound := by
  intro d
  obtain ⟨C, hC⟩ := hR
  obtain ⟨A, hA⟩ := blo_104 (1 / 200) (by norm_num) d
  refine ⟨8 * (7 * |C| + |A|), fun F _ _ hd W p hΔ hp h_le_6195 h_loc_15676 ↦ ?_⟩
  have hl := one_le_one_add_log_discr (F := F)
  have h_loc_23437 := hA F hd W hΔ
  set l := 1 + log |(discr F : ℝ)|
  have hh := ht_nonneg_of_number_field (jInv_1 W)
  have h_loc_12389 := hC F W p hΔ hp (by omega) h_loc_15676
  obtain ⟨hsplit, ha⟩ := hT F W hΔ
  have hp' : (14 : ℝ) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ h_le_6195
  have h_loc_19293 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h_loc_24588 := mul_le_mul_of_nonneg_right h_loc_19293 hh
  have h_le_1259 : |C| ≤ |C| * l := le_mul_of_one_le_right (abs_nonneg C) hl
  have h_loc_3500 : A * l ≤ |A| * l := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have h_le_7774 : 0 ≤ |A| * l := mul_nonneg (abs_nonneg A) (by linarith)
  linarith [le_abs_self C, abs_nonneg C]

theorem local_weierstrass_criterion : serre_uniformity_question_7 := by
  intro hR hT blo_104
  have h_loc_17475 := uniform_serre_bound_of_curve_condition hR hT blo_104
  refine ⟨h_loc_17475, fun F _ _ S ↦ ?_⟩
  obtain ⟨A, hA⟩ := h_loc_17475 (finrank ℚ F)
  set B := 85 * ((∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
    A * (1 + log |(discr F : ℝ)|) with h_arg_4920
  refine (finite_setOfPred_logHeight₁_le F (finrank ℚ F * B)).subset ?_
  rintro _ ⟨W, p, hΔ, rfl, hS, hp, h_le_6195, h_loc_15676⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h := hA F rfl W p hΔ hp h_le_6195 h_loc_15676
  have hS' := curve_height_le_normalized_prime_sum W S hS
  have h_loc_19600 : ht (jInv_1 W) ≤ B := by rw [h_arg_4920]; linarith
  exact (div_le_iff₀' hd).mp h_loc_19600

end Corollaries_1
