module

public import P.WeightedFiberDistanceBound_M57983

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.RealEstimates

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem polynomial_radius_estimate (w : com_125.FlatUltrafilterModel) {x x' : w.A.M.F} {R R' B B' e e' δ S K ε b : ℝ}
    (hx : w.WeightedFiberEstimate x R B e) (hx' : w.WeightedFiberEstimate x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S)
    (hS' : R' + 2 * δ ≤ S) (hK : 0 < K) (ω : indexed_polynomial_family_parameter_condition)
    (h : ω.hol_101 ε fun P => b ≤ matrix_family_bilinear_form (w.A.map_105 P x) (w.A.map_105 P x')) (congruent_one_pow : ε < 1)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - ((isi_100 x + isi_100 x') * (2 * (e + e' + 4 * δ) + √(8 * S * K)) +
      (2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ matrix_family_bilinear_form x x' := by
  have he : 0 ≤ e := by obtain ⟨y, -, hy⟩ := hx; exact dist_nonneg.trans hy
  have lie_bracket_eq_zero_of_ne : 0 ≤ e' := by obtain ⟨y, -, hy⟩ := hx'; exact dist_nonneg.trans hy
  have hn := matrix_norm_nonneg x
  have hn' := matrix_norm_nonneg x'
  set A := isi_100 x ^ 2 + isi_100 x' ^ 2 with hA
  obtain ⟨P, -, hP⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists ω h congruent_one_pow
  have h_loc_5200 : 2 * b ≤ A := by
    have h1 := le_abs_self (matrix_family_bilinear_form (w.A.map_105 P x) (w.A.map_105 P x'))
    have h2 := abs_bilinear_form_le_1 (w.A.map_105 P x) (w.A.map_105 P x')
    rw [DenseRationalPlaceSystem.integrality_test_map_residue, DenseRationalPlaceSystem.integrality_test_map_residue] at h2
    nlinarith [sq_nonneg (isi_100 x - isi_100 x')]
  set η := min (√(A - 2 * b)) (isi_100 x + isi_100 x') with hη
  have hlt_103 : 0 ≤ η := le_min (Real.sqrt_nonneg _) (by linarith)
  have h_le_310 : η ^ 2 ≤ A - 2 * b := by
    have h1 : η ≤ √(A - 2 * b) := min_le_left _ _
    have h2 := pow_le_pow_left₀ hlt_103 h1 2
    rwa [Real.sq_sqrt (by linarith)] at h2
  have h_le_7144 : η ≤ isi_100 x + isi_100 x' := min_le_right _ _
  have h_loc_10644 : ω.hol_101 ε fun P => dist (w.A.map_105 P x) (w.A.map_105 P x') ≤ η := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω h le_rfl ?_
    intro Q _ hQ
    refine le_min ?_ ?_
    · apply Real.le_sqrt_of_sq_le
      rw [dist_sq_eq_symm_integral, DenseRationalPlaceSystem.integrality_test_map_residue, DenseRationalPlaceSystem.integrality_test_map_residue]
      linarith
    · have := dist_triangle (w.A.map_105 Q x) 0 (w.A.map_105 Q x')
      have e1 : dist (w.A.map_105 Q x) 0 = isi_100 x := by
        rw [← DenseRationalPlaceSystem.integrality_test_map_residue Q x]; rfl
      have e2 : dist 0 (w.A.map_105 Q x') = isi_100 x' := by
        rw [dist_comm, ← DenseRationalPlaceSystem.integrality_test_map_residue Q x']; rfl
      linarith
  have hd := w.weighted_fiber_comparison hx hx' hδ hS hS' hK ω h_loc_10644 hε
  set inverse_matrix_relations := 2 * (e + e' + 4 * δ) + √(8 * S * K) with h_loc_1940
  have h_le_4938 : 0 ≤ inverse_matrix_relations := by have := Real.sqrt_nonneg (8 * S * K); linarith
  have has_matrix_derivative_at_ratio := dist_nonneg (x := x) (y := x')
  have hd' : dist x x' ≤ η + inverse_matrix_relations := by rw [h_loc_1940]; linarith [hd]
  have h_loc_12723 : dist x x' ^ 2 ≤ (η + inverse_matrix_relations) ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio hd' 2
  have hip : dist x x' ^ 2 = A - 2 * matrix_family_bilinear_form x x' := by rw [dist_sq_eq_symm_integral]
  have h_loc_4251 : η * inverse_matrix_relations ≤ (isi_100 x + isi_100 x') * inverse_matrix_relations := mul_le_mul_of_nonneg_right h_le_7144 h_le_4938
  nlinarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.RealEstimates
