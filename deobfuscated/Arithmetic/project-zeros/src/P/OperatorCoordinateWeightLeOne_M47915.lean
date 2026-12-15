module

public import P.FiniteMeasureScaleBounds_M03453
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteRealMeasure

open com_125 Ari_102 ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem operator_coordinate_weight_le_one {β : ℝ} {r : ℕ} (l : Fin (coordinates_of_weight_operator β r + 1)) : operator_coordinate_weight β r l ≤ 1 := by
  unfold operator_coordinate_weight
  have hle : coordinates_of_weight_operator β r - (l : ℕ) + r ≤ scale_threshold β r := by unfold scale_threshold; omega
  rcases Nat.eq_zero_or_pos (scale_threshold β r) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast hle

theorem invariant_box_estimate_1 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q q : ℕ} [NeZero Q] [NeZero q]
    {ξ : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => Q)} {y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q)}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : Le combine_residue_families_1 ξ y δ) :
    Le combine_residue_families_1 (admissible_scale_preimage_shear (β := β) ξ) (admissible_scale_preimage_shear (β := β) y) (δ * Real.sqrt (coordinates_of_weight_operator β r + 1)) := by
  have hl : ∀ l : Fin (coordinates_of_weight_operator β r + 1), Le combine_residue_families_1 (ξ.smul (operator_coordinate_weight β r l)) (y.smul (operator_coordinate_weight β r l)) δ := by
    intro l
    refine FiniteIndexData.family_le_mono (FiniteIndexData.le_smul h _) ?_
    have h1 : ((operator_coordinate_weight β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast operator_coordinate_weight_le_one l
    have h0 : (0 : ℝ) ≤ operator_coordinate_weight β r l := (operator_coordinate_weight β r l).2
    nlinarith
  have hc := FiniteIndexData.family_le_reindex (FiniteIndexData.action_le_reindex (FiniteIndexData.weighted_product_estimate_1 hl) (FiniteIndexData.uniform_fibers_of_equiv (scale_box_equiv (Φ := Φ) (β := β) (r := r) q)))
    (scale_box_equiv (Φ := Φ) (β := β) (r := r) Q)
  refine FiniteIndexData.family_le_mono hc (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg δ),
    Real.sqrt_sq hδ, mul_comm]
  push_cast
  ring_nf


end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteRealMeasure
