module
public import P.ExistsUniformWeightPowerBound_M38826
public import P.ModularEstimateOfDomination_M58996
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.BinarySumComm_M19347

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel)

theorem dist_eq_of_pairing_and_norm {X Y : Type*} [MetricSpace X] [MetricCone X] [MetricSpace Y] [MetricCone Y] {x x' : X} {y y' : Y}
    (h : matrix_family_bilinear_form y y' = matrix_family_bilinear_form x x') (h1 : isi_100 y = isi_100 x) (h2 : isi_100 y' = isi_100 x') : dist y y' = dist x x' := by
  have e1 : dist y y' ^ 2 = dist x x' ^ 2 := by
    unfold matrix_family_bilinear_form at h
    rw [h1, h2] at h
    linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 e1

theorem FlatUltrafilterModel.cone_pairing_eq_inner (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    (hb : nonnegative_function_family_bound n b) {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (w.con_100 P n a E) (w.con_100 P n b E) = Cone.sum_100 P n a b := by
  unfold FlatUltrafilterModel.con_100
  rw [dif_pos h7, dif_pos h7, ((w.core P).preserves_pairing_and_invariant _ _).1]
  exact Cone.bilinear_sum_filtration_increments (w.sys P h7) ha hb hE

theorem local_transform_eq_self_of_support {p : ℕ} (hW : pri_102) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : mat_100 p γ = γ := by
  funext μ
  unfold mat_100
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨h1, lt_of_lt_of_le h2 hlo⟩) γ

theorem integral_eq_div_of_support {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂rea_101 p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  unfold rea_101
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∫ μ in Set.Ico (1 : ℝ) p, (ENNReal.ofReal μ⁻¹).toReal • f μ =
      ∫ μ in Set.Ioo (1 : ℝ) p, f μ / μ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico Set.Ioo_subset_Ico_self]
    · refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith [hμ.1])), smul_eq_mul, div_eq_inv_mul]
    · intro μ hμ
      by_cases h : f μ = 0
      · simp [h]
      · exact absurd ⟨(hf μ h).1, (hf μ h).2⟩ hμ.2
  rw [h1, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun μ (hμ : μ ∈ Set.Ioo (1 : ℝ) p) => (show (0 : ℝ) < μ by linarith [hμ.1]))]
  intro μ hμ
  by_cases h : f μ = 0
  · simp [h]
  · exact absurd (hf μ h) hμ.2

theorem inner_eq_profile_comparison {p : ℕ} [Fact p.Prime] (hW : pri_102) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.sum_100 p n a b = profile_comparison n a b := by
  unfold Cone.sum_100 profile_comparison
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [local_transform_eq_self_of_support hW hlo (ha m), local_transform_eq_self_of_support hW hlo (hb m)]
  unfold Ari_102.Pri_101.pri_101
  refine integral_eq_div_of_support fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

theorem FlatUltrafilterModel.cone_projection_pairing_lower (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) :
    0 ≤ matrix_family_bilinear_form (w.con_100 P n a E) (witt_lift_matrix_condition (w.A.res P) Z) := by
  unfold FlatUltrafilterModel.con_100
  split_ifs with h
  · rw [← (w.core P).map_valuation_matrix_of_loc int_109, ((w.core P).preserves_pairing_and_invariant _ _).1]
    exact com_125.Cone.pairing_increments_nonneg (w.sys P h) ha hE ((bounded_parameter_set_of_loc int_109).parameter_condition_of_local int_109)
  · simp

theorem FlatUltrafilterModel.local_pairing_support_formula (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {lo : ℝ} (hlo : lo ≤ (P : ℕ)) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) (hsa : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (qua_113 : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) {Γ : Type}
    {Z : characteristic_locus → Γ} (int_109 : Loc Z) :
    profile_comparison n b a ≤ matrix_family_bilinear_form (w.con_100 P n b E) (w.con_100 P n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) := by
  have h1 := ContinuousWeights.pairing_box_add_of_opposite (w.con_100 P n b E) (w.con_100 P n a E) (witt_lift_matrix_condition (w.A.res P) Z)
  have h2 := w.cone_projection_pairing_lower P hb hE int_109
  have h3 : matrix_family_bilinear_form (w.con_100 P n b E) (w.con_100 P n a E) = profile_comparison n b a := by
    rw [w.cone_pairing_eq_inner P h7 hb ha hE, inner_eq_profile_comparison w.exists_int_of_linear_tests hlo qua_113 hsa]
  linarith

theorem FlatUltrafilterModel.residue_linear_combination_estimate (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : nonnegative_function_family_bound n a) (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z)
    (κ : Δ → ZMod ((P : ℕ) ^ n)) {E E' : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) (h_subset_72 : Indep E Z)
    (hle_121 : siegel_uniformization_1 E') (h_loc_6175 : siegel_uniformization_1 fun ω => E ω + κ (Z ω)) :
    dist (w.con_100 P n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) (w.con_100 P n a E' ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) ≤
      4 * √(H fun ω => E ω + κ (Z ω) - E' ω) := by
  have := (w.core P).dense
  have hs := Cone.filtration_shift_eq (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => harnack_imaginary_part 0 μ) hE h_subset_72
  simp only [one_smul] at hs
  have hm := Cone.filtration_increment_dist_le (w.sys P h7) ha (ϱ := 1) (fun μ _ => harnack_imaginary_part 0 μ) h_loc_6175 hle_121
  simp only [NNReal.coe_one, mul_one] at hm
  unfold FlatUltrafilterModel.con_100
  rw [dif_pos h7, dif_pos h7, ← (w.core P).map_valuation_matrix_of_loc int_109, ← (w.core P).map_pair_add, ← (w.core P).map_pair_add, ← hs]
  have hd : dist ((w.core P).exi_102 (sum_filtration_increments (w.sys P h7) n a (fun ω => E ω + κ (Z ω)) ⊞₂ witt_lift_matrix_condition (w.core P).W' Z))
      ((w.core P).exi_102 (sum_filtration_increments (w.sys P h7) n a E' ⊞₂ witt_lift_matrix_condition (w.core P).W' Z)) =
      dist (sum_filtration_increments (w.sys P h7) n a (fun ω => E ω + κ (Z ω)) ⊞₂ witt_lift_matrix_condition (w.core P).W' Z)
        (sum_filtration_increments (w.sys P h7) n a E' ⊞₂ witt_lift_matrix_condition (w.core P).W' Z) :=
    dist_eq_of_pairing_and_norm ((w.core P).preserves_pairing_and_invariant _ _).1 ((w.core P).preserves_pairing_and_invariant _ 0).2 ((w.core P).preserves_pairing_and_invariant _ 0).2
  rw [hd]
  calc _ ≤ dist (sum_filtration_increments (w.sys P h7) n a (fun ω => E ω + κ (Z ω))) (sum_filtration_increments (w.sys P h7) n a E') +
        dist (witt_lift_matrix_condition (w.core P).W' Z) (witt_lift_matrix_condition (w.core P).W' Z) := ContinuousWeights.dist_translate_scaled_sum _ _ _ _
    _ ≤ _ := by rw [dist_self, add_zero]; exact hm

end com_125
