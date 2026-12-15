module
public import P.FractionalLinearDifference_M62941
public import P.HeightInvariantUnderFieldAut_M52888
public import P.DedekindHeightConditionHolds_M68142
public import P.DedekindLocalBoundConditionHolds_M47806

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1

private theorem lift_ge_shifted_bound {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    50 * (g + 1) + 3 * G (g + 40) ≤ G' g := by
  have h₀ := hG.1.thousand_le_majorant g
  have h₀' : 1000 ≤ G^[3] g := hG.1.up h₀ (by norm_num)
  have h₁ : g + 40 ≤ G^[3] g := hG.1.lev_100 (hG.1.le_iterate_of_growth 2 g) (by omega)
  have h₂ : 3 * G (g + 40) ≤ G^[5] g :=
    hG.1.mat_101 (hG.1.up (i := 3) (by omega) (by norm_num)) (hG.1.apply_le_iterate_succ h₁)
  have h₃ : 50 * (g + 1) ≤ G^[4] g := hG.1.mat_101 (by omega) (by omega)
  exact hG.le (hG.1.lev_100 (hG.1.up h₃ (by norm_num)) h₂) (by norm_num)

open scoped Classical in
theorem dedekind_field_estimate : dedekind_bound_condition_5 := by
  intro G G' hG h_loc_17868 h_loc_18314 com_102 g F _ _ τ T p A B hF hT hp hpT hpg hAn h_le_952 hA hB hAB z hz hL
  have h_le_663 : ∀ ρ ∈ conjugate_coordinate_set τ p, ht ρ ≤ g := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    · exact hpg i
    · rw [height_invariant_under_field_aut F τ]
      exact hpg i
  have hR : (conjugate_coordinate_set τ p).card ≤ 40 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 20))) (f := p)
    have h₂ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 20))) (f := fun i => τ (p i))
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  have hN : ((50 * (g + 1) + 3 * G (g + 40) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast lift_ge_shifted_bound hG g
  refine le_trans ?_ hN
  push_cast
  have hG₁ : (0 : ℝ) ≤ G (g + 40) := Nat.cast_nonneg _
  by_cases h_mem_1236 : z ∈ conjugate_coordinate_set τ p
  · linarith [h_le_663 z h_mem_1236]
  have hg₁ : (g : ℝ) ≤ (g + 40 : ℕ) := by exact_mod_cast (by omega : g ≤ g + 40)
  have hei_109 := h_loc_17868 g F hF (g + 40) (conjugate_coordinate_set τ p) (by omega) (by omega)
    (fun ρ hρ => (h_le_663 ρ hρ).trans hg₁) z h_mem_1236
  have height_linear_forms_le := h_loc_18314 (g + 40) F τ 20 p A B (by omega) (fun i => (hpg i).trans hg₁)
    (hA.mono (by omega)) (hB.mono (by omega)) hAB z (fun i => hT z hz (p i) (hpT i)) h_mem_1236 hL
  have h_loc_23182 := com_102 (g + 40) 10 F A B (by omega) hAn h_le_952 (hA.mono (by omega))
    (hB.mono (by omega)) z (τ z)
  rw [height_invariant_under_field_aut F τ] at height_linear_forms_le h_loc_23182
  set R := conjugate_coordinate_set τ p
  set E := R \ Finset.univ.image p
  have hsub : Finset.univ.image p ⊆ R := Finset.subset_union_left
  have hcard : (R.card : ℝ) = 20 + E.card := by
    rw [← Finset.card_sdiff_add_card_eq_card hsub,
      Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have hE : (E.card : ℝ) ≤ 40 := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hR
  have hdiff : ∑ i, ht (z - p i) ≤ ∑ _i : Fin 20, (ht z + (g + 1)) :=
    Finset.sum_le_sum fun i _ => by
      linarith [dedekind_height_condition_holds F z (p i), hpg i, Real.log_two_lt_d9]
  have h_le_1417 : ∑ ρ ∈ E, ht (z - ρ) ≤ ∑ h_arg_9018 ∈ E, (ht z + (g + 1)) :=
    Finset.sum_le_sum fun ρ hρ => by
      linarith [dedekind_height_condition_holds F z ρ, h_le_663 ρ (Finset.sdiff_subset hρ), Real.log_two_lt_d9]
  clear_value E R
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hdiff h_le_1417
  rw [hcard] at hei_109
  push_cast at hei_109 h_loc_23182
  have hh := dedekind_local_bound_condition_holds F z
  have hε : 1 / ((g : ℝ) + 40 + 1) * ht z ≤ 1 / 2 * ht z :=
    mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by norm_num) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])) hh
  have h_le_943 : (E.card : ℝ) * ((g : ℝ) + 1) ≤ 40 * ((g : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hE (by positivity)
  linarith

end Corollaries_1.NumberFieldPolynomials_4
