module
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.EventFunctionalMono_M01722
public import P.EntropyLeOfObservable_M67268

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {Γ Δ : Type}

theorem entropy_le_prediction_error {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : Loc Z) (hZ' : Loc Z') (f : Δ → Γ) (s : Finset Γ)
    (hs : ∀ o, Z o ∈ s) :
    H (exi_114 Z Z') - H Z' ≤ Real.binEntropy (thi_100 fun o => Z o ≠ f (Z' o)) +
      (thi_100 fun o => Z o ≠ f (Z' o)) * Real.log s.card := by
  obtain ⟨I, hI, hI'⟩ := ResidueSums.exists_common_number_field_extension int_109 hZ'
  have hp := FiniteMeasureModels.depends_on_trace_pairing hI hI'
  have hpr : (thi_100 fun o => Z o ≠ f (Z' o)) = complex_function_condition_2.thi_100 fun x => Z (exists_countable_compatible_extension I x) ≠ f (Z' (exists_countable_compatible_extension I x)) :=
    FiniteMeasureModels.compatible_extension_property hp (fun q => q.1 ≠ f q.2)
  rw [FiniteMeasureModels.entropy_eq_finite_restriction hp, FiniteMeasureModels.entropy_eq_finite_restriction hI', hpr]
  exact complex_function_condition_2.conditional_entropy_error_bound (fun x => Z (exists_countable_compatible_extension I x)) (fun x => Z' (exists_countable_compatible_extension I x)) f s (fun x => hs _)

theorem joint_entropy_comm {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : Loc Z) (hZ' : Loc Z') : H (exi_114 Z Z') = H (exi_114 Z' Z) := by
  have h₁ : Loc (exi_114 Z Z') := ResidueSums.loc_map_two int_109 hZ' Prod.mk
  have h₂ : Loc (exi_114 Z' Z) := ResidueSums.loc_map_two hZ' int_109 Prod.mk
  refine le_antisymm (entropy_le_of_observable h₂ ?_) (entropy_le_of_observable h₁ ?_)
  · intro o o' h
    simp only [exi_114, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  · intro o o' h
    simp only [exi_114, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩

theorem log_le_twice_log_add_two {k M : ℕ} (hM : 1 ≤ M) (hk : k ≤ 3 * M * M) :
    Real.log k ≤ 2 * Real.log M + 2 := by
  have first_period_eq : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, Real.log_zero]
    linarith
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have h1 : Real.log k ≤ Real.log ((3 * M * M : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hk)
    have h2 : Real.log ((3 * M * M : ℕ) : ℝ) = Real.log 3 + 2 * Real.log M := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
      ring
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    linarith

theorem entropy_bound_of_frame_error {X : characteristic_locus → Γ} {X' : characteristic_locus → Δ} (hX : Loc X) (hX' : Loc X') (φ : Δ → Γ) (t : Finset Γ)
    (ht : ∀ o, X o ∈ t) {τ h : ℝ} (h_loc_6163 : 0 ≤ τ) (hπ : (thi_100 fun o => X o ≠ φ (X' o)) ≤ τ)
    (exh_100 : Real.log t.card ≤ h) : H (exi_114 X X') - H X' ≤ int_to_lex_product τ h ^ 2 := by
  have hF := entropy_le_prediction_error hX hX' φ t ht
  have uniformizer_ne_zero_1 : 0 ≤ thi_100 fun o => X o ≠ φ (X' o) := ResidueSums.frame_weight_nonneg _
  have h_loc_6046 : (thi_100 fun o => X o ≠ φ (X' o)) ≤ 1 := ResidueSums.event_weight_le_one _
  have hb : Real.binEntropy (thi_100 fun o => X o ≠ φ (X' o)) ≤ 3 * τ ^ ((3 : ℝ) / 4) :=
    (bin_entropy_le_three_mul_rpow uniformizer_ne_zero_1 h_loc_6046).trans (by gcongr)
  have hcard : 0 ≤ Real.log t.card := by
    have h_loc_18639 : characteristic_locus := fun _ => 0
    have : 1 ≤ t.card := Finset.card_pos.mpr ⟨_, ht h_loc_18639⟩
    exact Real.log_nonneg (by exact_mod_cast this)
  have hl : (thi_100 fun o => X o ≠ φ (X' o)) * Real.log t.card ≤ τ * h := mul_le_mul hπ exh_100 hcard h_loc_6163
  have hk : int_to_lex_product τ h ^ 2 = 3 * τ ^ ((3 : ℝ) / 4) + τ * h := by
    unfold int_to_lex_product
    have : 0 ≤ τ * h := mul_nonneg h_loc_6163 (hcard.trans exh_100)
    rw [Real.sq_sqrt (by positivity)]
  linarith

theorem finite_range_comparison {K : Type} [Field K] (W : NormalizedMeasureAction K) {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : Loc Z)
    (hZ' : Loc Z') (f : Δ → Γ) (g : Γ → Δ) (s : Finset Γ) (s' : Finset Δ) (hs : ∀ o, Z o ∈ s)
    (hs' : ∀ o, Z' o ∈ s') {τ h : ℝ} (h_loc_6163 : 0 ≤ τ) (hf : (thi_100 fun o => Z o ≠ f (Z' o)) ≤ τ)
    (hg : (thi_100 fun o => Z' o ≠ g (Z o)) ≤ τ) (hh : Real.log s.card ≤ h) (hh' : Real.log s'.card ≤ h) :
    dist (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W Z') ≤ 2 * int_to_lex_product τ h := by
  have h1 := entropy_bound_of_frame_error int_109 hZ' f s hs h_loc_6163 hf hh
  have h2 := entropy_bound_of_frame_error hZ' int_109 g s' hs' h_loc_6163 hg hh'
  rw [← joint_entropy_comm int_109 hZ'] at h2
  have matrix_comparison_of_local_data : 0 ≤ int_to_lex_product τ h := Real.sqrt_nonneg _
  have e1 : √(H (exi_114 Z Z') - H Z') ≤ int_to_lex_product τ h :=
    (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq matrix_comparison_of_local_data)
  have e2 : √(H (exi_114 Z Z') - H Z) ≤ int_to_lex_product τ h :=
    (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq matrix_comparison_of_local_data)
  have hd := prime_power_shift_estimate (W := W) int_109 hZ'
  linarith

end com_125
