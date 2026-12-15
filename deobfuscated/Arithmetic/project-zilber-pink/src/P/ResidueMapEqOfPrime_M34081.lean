module
public import P.DistLeOfRareResidueError_M33057
import P.DistNormalizeLeOfZero_M88122

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1.ArithmeticMeasure_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_const_of_filtration_level {L : Type} [CompleteValuedLattice L] {x : Mri_100 L} {R : ℝ} (h : filtration_level_condition x R) : x ≤ Mri_100.const R := by
  intro a
  rw [Mri_100.const_step]
  split_ifs with ha
  · exact le_top
  · exact le_of_eq (h.2 a (not_le.mp ha))

theorem neg_const_le_of_filtration_level {L : Type} [CompleteValuedLattice L] {x : Mri_100 L} {R : ℝ} (h : filtration_level_condition x R) : Mri_100.const (-R) ≤ x := by
  intro a
  rw [Mri_100.const_step]
  split_ifs with ha
  · calc (⊤ : L) = x.step (-R) := h.1.symm
      _ ≤ x.step a := x.anti ha
  · exact bot_le

theorem max_add_margin_bounds {S δ R R' : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (hlo_118 : 0 ≤ R) (h_loc_22411 : 0 ≤ R')
    (hR : R ≤ S) (hR' : R' ≤ S) :
    max R R' + 2 * (δ / 40) ≤ R + R' + 1 ∧ max R R' + 2 * (δ / 40) ≤ 2 * S ∧
      Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ 3 * Real.log S := by
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hmax : max R R' ≤ R + R' := max_le (by linarith) (by linarith)
  have h_le_2710 : max R R' ≤ S := max_le hR hR'
  have hm0 : 0 ≤ max R R' := le_trans hlo_118 (le_max_left R R')
  refine ⟨by linarith, by linarith, ?_⟩
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h2 : 2 * (max R R' + 2 * (δ / 40)) / (δ / 40) ≤ S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 80 * S * 1 ≤ 80 * S * (S * δ) := mul_le_mul_of_nonneg_left hSd (by positivity)
    have h4 : S ^ 3 * (δ / 40) = S * (S * δ) * (S / 40) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hSd (by positivity : (0 : ℝ) ≤ S * (S / 40))]
  calc Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ Real.log (S ^ 3) :=
        Real.log_le_log (by positivity) h2
    _ = 3 * Real.log S := by rw [Real.log_pow]; norm_num

theorem diagonal_mass_eq_one (w : FlatUltrafilterModel L) : Ari_102.paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := Fin_101.weight_integral_eq_double_sum.trans w.W.mass

theorem paired_integral_eq_one (w : FlatUltrafilterModel L) (q : PadicComplexValuation L) : Ari_102.paired_integrals_eq_diagonal ((w.A.res q.1.P).M.Sub Unit) = 1 :=
  Fin_101.weight_integral_eq_double_sum.trans (w.A.res q.1.P).mass

theorem dist_eq_bilinear_expression (w : FlatUltrafilterModel L) (q : PadicComplexValuation L) (y z : w.W.M.F) :
    dist y z ^ 2 = dist (w.map_105 q y) (w.map_105 q z) ^ 2 +
      2 * (matrix_family_bilinear_form (w.map_105 q y).exists_maximal_ideal_of_valuation (w.map_105 q z).exists_maximal_ideal_of_valuation - matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation) := by
  obtain ⟨m1, n1⟩ := MaskedCoefficientBounds.residue_map_preserves_invariants (h := w.toMaskedCoefficientBounds) q y
  obtain ⟨dot_product_singleton_words, power_growth_estimate_of_le_pow⟩ := MaskedCoefficientBounds.residue_map_preserves_invariants (h := w.toMaskedCoefficientBounds) q z
  rw [Mri_100.bilinear_form_centered (paired_integral_eq_one w q), Mri_100.bilinear_form_centered (diagonal_mass_eq_one w), m1, dot_product_singleton_words]
  unfold matrix_family_bilinear_form
  rw [n1, power_growth_estimate_of_le_pow]
  ring

theorem residue_pair_dist_estimate (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {y z : w.W.M.F} (hy : w.type_a_weight_parity_condition y) (hz : w.type_a_weight_parity_condition z) {R : ℝ}
    (hR : 0 < R) :
    0 ≤ w.local_pair_estimate p y z R ∧
      dist (w.map_105 p (y ⊞₂ z)) (w.map_105 p y ⊞₂ w.map_105 p z) ^ 2 ≤ 8 * R * w.local_pair_estimate p y z R ∧
        dist y z ^ 2 ≤ dist (w.map_105 p y) (w.map_105 p z) ^ 2 + 8 * R * w.local_pair_estimate p y z R := by
  have e := MaskedCoefficientBounds.pair_form_comparison (h := w.toMaskedCoefficientBounds) (p := p) hy hz hR
  have i := MaskedCoefficientBounds.bilinear_form_le_residue (h := w.toMaskedCoefficientBounds) p y z
  have d := dist_eq_bilinear_expression w p y z
  have s := sq_nonneg (dist (w.map_105 p (y ⊞₂ z)) (w.map_105 p y ⊞₂ w.map_105 p z))
  have h_loc_9582 : 0 ≤ 8 * R * w.local_pair_estimate p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 h_loc_9582, by linarith, by linarith⟩

def local_divisor_spaces (w : FlatUltrafilterModel L) : w.LocalDivisorSpaces := ⟨∅, fun _ => ProjectiveKobayashiChain.o, fun q => (w.exists_alg_closed_valuation_extension q).map_origin_eq_zero⟩

theorem model_divisor_weight_eq_height (w : FlatUltrafilterModel L) (x : w.W.M.F) : w.local_divisor_weight (local_divisor_spaces w) x = w.height_1 x := by
  simp [MaskedCoefficientBounds.local_divisor_weight, local_divisor_spaces]

theorem weight_parity_scalar_action (w : FlatUltrafilterModel L) {y : w.W.M.F} (hy : w.type_a_weight_parity_condition y) (c : ℝ) : w.type_a_weight_parity_condition (y.represents_ultralimit_scalar_action c) := by
  refine ⟨hy.1.subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨a - c, by simp only [Mri_100.shift_step]⟩
  · simp only [Mri_100.shift_step]
    exact hy.2 (a - c)

theorem residue_map_eq_of_prime (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (y : w.W.M.F) :
    w.dist_le_of_rare_residue_error P y = w.map_105 (w.pair_of_node_eq_some P hP) y := by
  unfold FlatUltrafilterModel.dist_le_of_rare_residue_error FlatUltrafilterModel.pair_of_node_eq_some
  rw [dif_pos hP]

end com_125.Field.Quantitative_1.ArithmeticMeasure_5
