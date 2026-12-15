module
public import P.FiniteMeasureScaleBounds_M03453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem pairing_perturbation_bound {w : com_125.FlatUltrafilterModel} (a b s p : w.A.M.F) {δ ε : ℝ}
    (hd : dist (a ⊞₂ p) (b ⊞₂ p) ≤ δ) (he : dist (a ⊞₂ s) (a ⊞₂ b) ≤ ε)
    (h1 : matrix_family_bilinear_form (a ⊞₂ p) (a ⊞₂ s) = isi_100 a ^ 2 + matrix_family_bilinear_form p s) (h2 : matrix_family_bilinear_form (a ⊞₂ p) a = isi_100 a ^ 2)
    (h3 : matrix_family_bilinear_form (b ⊞₂ p) b = isi_100 b ^ 2) (hab : isi_100 b = isi_100 a) :
    isi_100 a ^ 2 - isi_100 a * δ - isi_100 (a ⊞₂ p) * ε ≤ matrix_family_bilinear_form p s := by
  have ist_101 := pairing_box_add_of_opposite (a ⊞₂ p) a b
  have ite_101 := pairing_sub_profile_bound b (a ⊞₂ p) (b ⊞₂ p)
  have ite_102 := pairing_sub_profile_bound (a ⊞₂ p) (a ⊞₂ s) (a ⊞₂ b)
  rw [matrix_family_pairing_comm b (a ⊞₂ p), matrix_family_pairing_comm b (b ⊞₂ p), h3, hab] at ite_101
  have analytic_polynomial_condition_of_special_linear := matrix_norm_nonneg a
  have hδ : isi_100 a * dist (a ⊞₂ p) (b ⊞₂ p) ≤ isi_100 a * δ := mul_le_mul_of_nonneg_left hd analytic_polynomial_condition_of_special_linear
  have hε : isi_100 (a ⊞₂ p) * dist (a ⊞₂ s) (a ⊞₂ b) ≤ isi_100 (a ⊞₂ p) * ε :=
    mul_le_mul_of_nonneg_left he (matrix_norm_nonneg _)
  have a2 := abs_le.1 ite_101
  have a3 := abs_le.1 ite_102
  rw [h1] at a3
  linarith [a2.1, a2.2, a3.1, a3.2]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures
