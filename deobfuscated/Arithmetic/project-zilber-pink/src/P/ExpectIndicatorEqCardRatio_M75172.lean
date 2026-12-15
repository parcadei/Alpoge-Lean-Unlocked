module
public import P.FlatUltrafilterModel_M04735
import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125.FiniteSelection
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {Γ Δ : Type}

open Classical in
theorem expect_indicator_eq_card_ratio [Fintype Γ] (A : Finset Γ) :
    (𝔼 x : Γ, if x ∈ A then (1 : ℝ) else 0) = A.card / Fintype.card Γ := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  simp

open Classical in
theorem frame_measure_eq_card_div_card [Fintype Γ] {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (A : Finset Γ) :
    thi_100 (fun o => E o ∈ A) = A.card / Fintype.card Γ := by
  rw [ResidueSums.event_measure_eq_average hE]
  convert expect_indicator_eq_card_ratio A

open Classical in
theorem average_section_eq_product_average [Fintype Γ] [Fintype Δ] {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) (A : Set (Γ × Δ)) :
    (𝔼 c : Δ, thi_100 fun o => (E o, c) ∈ A) = 𝔼 x : Γ × Δ, if x ∈ A then (1 : ℝ) else 0 := by
  have key : ∀ c : Δ, (thi_100 fun o => (E o, c) ∈ A) = 𝔼 g : Γ, if (g, c) ∈ A then (1 : ℝ) else 0 := fun c => by
    convert ResidueSums.event_measure_eq_average hE (fun g => (g, c) ∈ A)
  simp_rw [key]
  rw [Finset.expect_comm, ← Finset.univ_product_univ, Finset.expect_product]

open Classical in
theorem approximate_uniform_projection_bound [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ]
    {V : characteristic_locus → Γ × Δ} (hV : Loc V) {τ τ₀ : ℝ}
    (h_loc_11455 : ∀ A : Finset (Γ × Δ), thi_100 (fun o => V o ∈ A) ≤ A.card / Fintype.card (Γ × Δ) + τ)
    {Ê : characteristic_locus → Γ} (h_loc_23810 : siegel_uniformization_1 Ê) (h₀ : thi_100 (fun o => Ê o ≠ (V o).1) ≤ τ₀) :
    ∃ Z : characteristic_locus → Δ, siegel_uniformization_1 (exi_114 Ê Z) ∧ thi_100 (fun o => Z o ≠ (V o).2) ≤ τ + τ₀ := by
  have hV2 : Loc fun o => (V o).2 := ResidueSums.loc_map_two hV hV (fun a _ => a.2)
  obtain ⟨Z, int_109, hi, eva_108⟩ := ResidueSums.exists_exceptional_set_of_average_bound (Z := Ê) (V := fun o => (V o).2) h_loc_23810.1 hV2
    (τ := τ + τ₀) (by
      intro A
      have h1 : thi_100 (fun o => (Ê o, (V o).2) ∈ A) ≤ thi_100 (fun o => V o ∈ A) +
          thi_100 (fun o => (Ê o, (V o).2) ≠ V o) := ResidueSums.event_probability_le_of_disagreement (fun o => (Ê o, (V o).2)) V (· ∈ A)
      have h2 : (thi_100 fun o => (Ê o, (V o).2) ≠ V o) = thi_100 fun o => Ê o ≠ (V o).1 :=
        ResidueSums.frame_matrix_congr fun o => by simp [Prod.ext_iff]
      have h3 : (thi_100 fun o => V o ∈ A) ≤ A.toFinset.card / Fintype.card (Γ × Δ) + τ := by
        have := h_loc_11455 A.toFinset
        simpa using this
      have h4 : (𝔼 c : Δ, thi_100 fun o => (Ê o, c) ∈ A) = A.toFinset.card / Fintype.card (Γ × Δ) := by
        rw [average_section_eq_product_average h_loc_23810 A, ← expect_indicator_eq_card_ratio A.toFinset]
        refine Finset.expect_congr rfl fun x _ => ?_
        simp [Set.mem_toFinset]
      linarith)
  exact ⟨Z, uniform_pair_iff.2 ⟨h_loc_23810, int_109, hi.symm⟩, eva_108⟩

open Classical in
theorem image_probability_le_card_ratio {α : Type} [Fintype α] [Fintype Γ] {T : characteristic_locus → α} (hT : siegel_uniformization_1 T)
    (φ : α → Γ) {G : Set α} (hφ : Set.InjOn φ G) (hc : Fintype.card Γ ≤ Fintype.card α) (A : Finset Γ) :
    thi_100 (fun o => φ (T o) ∈ A) ≤ A.card / Fintype.card Γ + thi_100 (fun o => T o ∉ G) := by
  set S : Finset α := Finset.univ.filter fun a => φ a ∈ A ∧ a ∈ G with hS
  have h1 : thi_100 (fun o => φ (T o) ∈ A) ≤ thi_100 (fun o => T o ∈ S) + thi_100 (fun o => T o ∉ G) :=
    ResidueSums.measure_le_add_of_cover fun o hB hC hA => hB (by simp [hS, hA, not_not.1 hC])
  have h2 : thi_100 (fun o => T o ∈ S) = S.card / Fintype.card α := frame_measure_eq_card_div_card hT S
  have h3 : S.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro a ha
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at ha ⊢
      exact ha.1
    · intro a ha b hb e
      simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hφ ha.2 hb.2 e
  have h4 : (S.card : ℝ) / Fintype.card α ≤ A.card / Fintype.card Γ := by
    rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | h0
    · have hA : A.card = 0 := by
        have := A.card_le_univ
        omega
      have hS0 : S.card = 0 := by omega
      simp [hS0, hA]
    · calc (S.card : ℝ) / Fintype.card α ≤ A.card / Fintype.card α :=
            div_le_div_of_nonneg_right (by exact_mod_cast h3) (by positivity)
        _ ≤ A.card / Fintype.card Γ :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h0) (by exact_mod_cast hc)
  linarith

end com_125.FiniteSelection
