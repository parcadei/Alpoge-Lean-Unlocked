module

public import P.PeriodUniformization_M53389
public import P.MapFinsetSum_M10057

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def coordinate_triple_equiv {σ : Type} [DecidableEq σ] {m : ℕ} (i j : σ) (hij : i ≠ j) (s : ZMod m) :
    (σ → ZMod m) ≃ (σ → ZMod m) where
  toFun f := Function.update f i (f i + s * f j)
  invFun f := Function.update f i (f i - s * f j)
  left_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne h]
  right_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne h]

theorem coordinate_change_exception_bound {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ τ₀ τ' : ℝ}
    {E : σ → characteristic_locus → ZMod m} {V V' : σ → characteristic_locus → ℤ} (hE : prime_power_residue_condition_1 τ E V) {i j : σ} (hij : i ≠ j) (u : ℤ)
    (h_arg_11035 : thi_100 (fun ω => V' i ω ≠ V i ω + u * V j ω) ≤ τ₀) (hV' : ∀ α, α ≠ i → V' α = V α)
    (hτ : 2 * τ + τ₀ ≤ τ') (h_le_4907 : 0 ≤ τ) : prime_power_residue_condition_1 τ' (row_transvection E i j (u : ZMod m)) V' := by
  obtain ⟨hU, hpr⟩ := hE
  have h_loc_6163 : 0 ≤ τ₀ := le_trans (FiniteMeasureModels.frame_weight_nonneg _) h_arg_11035
  refine ⟨?_, fun α => ?_⟩
  · have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hU (coordinate_triple_equiv i j hij (u : ZMod m))
    convert h using 1
    funext ω α
    by_cases hα : α = i
    · subst hα; simp [row_transvection, coordinate_triple_equiv]
    · simp [row_transvection, coordinate_triple_equiv, Function.update_of_ne hα]
  · by_cases hα : α = i
    · subst hα
      have hsub : {ω | row_transvection E α j (u : ZMod m) α ω ≠ derivation_residue_set m (V' α) ω} ⊆
          ({ω | E α ω ≠ derivation_residue_set m (V α) ω} ∪ {ω | E j ω ≠ derivation_residue_set m (V j) ω}) ∪
            {ω | V' α ω ≠ V α ω + u * V j ω} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hc
        push Not at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply hω
        simp only [row_transvection, Function.update_self, derivation_residue_set] at h1 h2 ⊢
        rw [h1, h2, h3]
        push_cast
        ring
      calc thi_100 (fun ω => row_transvection E α j (u : ZMod m) α ω ≠ derivation_residue_set m (V' α) ω)
          ≤ IntegralFieldRealization.real (({ω | E α ω ≠ derivation_residue_set m (V α) ω} ∪ {ω | E j ω ≠ derivation_residue_set m (V j) ω}) ∪
              {ω | V' α ω ≠ V α ω + u * V j ω}) := MeasureTheory.measureReal_mono hsub
        _ ≤ IntegralFieldRealization.real ({ω | E α ω ≠ derivation_residue_set m (V α) ω} ∪ {ω | E j ω ≠ derivation_residue_set m (V j) ω}) +
              IntegralFieldRealization.real {ω | V' α ω ≠ V α ω + u * V j ω} := MeasureTheory.measureReal_union_le _ _
        _ ≤ (IntegralFieldRealization.real {ω | E α ω ≠ derivation_residue_set m (V α) ω} + IntegralFieldRealization.real {ω | E j ω ≠ derivation_residue_set m (V j) ω}) +
              IntegralFieldRealization.real {ω | V' α ω ≠ V α ω + u * V j ω} := by
            gcongr; exact MeasureTheory.measureReal_union_le _ _
        _ ≤ (τ + τ) + τ₀ := by
            gcongr
            · exact hpr α
            · exact hpr j
            · exact h_arg_11035
        _ ≤ τ' := by linarith
    · have h1 : row_transvection E i j (u : ZMod m) α = E α := by
        simp [row_transvection, Function.update_of_ne hα]
      rw [h1, hV' α hα]
      exact (hpr α).trans (by linarith)

theorem FlatUltrafilterModel.prime_filtration_constant_bound (w : FlatUltrafilterModel) (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} [Fintype σ]
    (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) :
    w.homogeneous_mem_span_of_degree_gt P n a E = (w.core P).exi_102 (Cone.homogeneous_mem_span_of_degree_gt (w.sys P h) n a fun ω α => E α ω) := by
  simp only [FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt, FlatUltrafilterModel.con_100, dite_eq_left, h, Cone.homogeneous_mem_span_of_degree_gt]
  rw [map_finset_sum_2]

end com_125
