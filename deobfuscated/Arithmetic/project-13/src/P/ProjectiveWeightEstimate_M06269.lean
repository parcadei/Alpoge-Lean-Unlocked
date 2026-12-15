module

public import P.ExistsScaledComparisonMaps_M34018
public import P.PairedWeightedOrderEstimates_M58930
import P.NormKroneckerEqMul_M21198

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis

section R
variable {p : ℕ} [Fact p.Prime]
theorem ratio_at_six_cases (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < weighted_order_sum (fun _ => a) (projective_residues p) f g) :
    rational_map_apply f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨ rational_map_apply f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) :=
  PolynomialEvaluation_2.ratio_at_six_alternative hp ha h hpos
variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)
theorem projective_weight_estimate (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) :
    (projective_set_weight N ω : ℝ) = N.card * ω - 2 ∧ (0 < projective_set_weight N ω → exists_scaled_comparison_maps N ω = id) := by
  have hd := PolynomialEvaluation_2.projective_set_weight_eq N ω h₁ h₂
  refine ⟨hd, fun h => (PolynomialEvaluation_2.scaled_comparison_eq_id N ω ?_).2⟩
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  rw [min_eq_left (by linarith), ← hd]
  exact h
theorem projection_formula_and_identity (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) :
    (projective_set_weight N ω : ℝ) = 4 - 3 * ω ∧ (0 < projective_set_weight N ω → exists_scaled_comparison_maps N ω = id) := by
  have hd := PolynomialEvaluation_2.projection_eq_four_sub N ω h3 h₁ h₂
  refine ⟨hd, fun h => (PolynomialEvaluation_2.scaled_comparison_eq_id N ω ?_).2⟩
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h' : (0 : ℝ) < projective_set_weight N ω := h
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith
theorem projective_set_weight_upper_bound (h3 : N.card = 3) (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) :
    5 * projective_set_weight N ω ≤ 3 * ω := by
  have := PolynomialEvaluation_2.projection_le_three_fifths N ω h3 h
  rw [← NNReal.coe_le_coe]
  push_cast
  linarith
theorem projective_image_cases (hp : 7 ≤ p) (h : 0 < projective_set_weight (projective_residues p) ω) :
    exists_scaled_comparison_maps (projective_residues p) ω ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      exists_scaled_comparison_maps (projective_residues p) ω ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  obtain ⟨a, f, g, ha, hfg, hpos, com_102⟩ := PolynomialEvaluation_2.exists_coprime_ratio (projective_residues p) ω h
  exact com_102 ▸ ratio_at_six_cases hp ha hfg hpos
end R

end Ari_102.PrimeLocalAnalysis
