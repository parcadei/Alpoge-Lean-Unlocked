import P.UpdateIndexPairOneZero_M35724

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E

theorem char_zero_coordinate_estimate (h_arg_266 : coordinate_data_update_pair) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
    (top bot : B → σ) (c : B → ℤ) (Z : σ → augmented_index_sum) (z : σ → ℝ) (π ε : ℝ) (hs : FilteredValuationUnit top bot) (int_109 : CharZeroCoordinateData Z z π)
    (hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε) :
    CharZeroCoordinateData (cont_diff_at_complex_linear_apply (incidence_update top bot c) Z) z (π + Fintype.card B * ε) := by
  classical
  have key : ∀ s : Finset B,
      CharZeroCoordinateData (cont_diff_at_complex_linear_apply (incidence_update top bot fun β => if β ∈ s then c β else 0) Z) z (π + ∑ _β ∈ s, ε) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [incidence_update_zero top bot _ Z fun β => by simp, Finset.sum_empty, add_zero]
      exact int_109
    · intro b s hb ih
      rw [incidence_update_insert top bot hs c Z hb, Finset.sum_insert hb]
      have h := h_arg_266 _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by linarith [hc b])⟩
  simpa [restrict_univ_eq_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using key Finset.univ

theorem logarithmic_coordinate_bound : real_approximation_condition := by
  intro logarithmic_bound_data A d n K hK σ _ _ B _ top bot c Z z hs hcard int_109 h_loc_18716
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_266, h_loc_24619⟩ := logarithmic_bound_data.var
  have he : 0 < Real.exp (-K.prime_parameter_2) := Real.exp_pos _
  have hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ 2 * Real.exp (-K.prime_parameter_2) := by
    intro β
    have e1 : Real.exp (z (bot β) - z (top β)) = Real.exp (z (bot β) + K.prime_parameter_2) * Real.exp (-K.prime_parameter_2 - z (top β)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (z (top β)) * Real.exp (-K.prime_parameter_2 - z (top β)) = Real.exp (-K.prime_parameter_2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.prime_parameter_2) * Real.exp (-K.prime_parameter_2 - z (top β))) := by rw [e1]; ring
      _ ≤ 2 * (Real.exp (z (top β)) * Real.exp (-K.prime_parameter_2 - z (top β))) := by gcongr; exact h_loc_18716 β
      _ = 2 * Real.exp (-K.prime_parameter_2) := by rw [e2]
  obtain ⟨g, hg⟩ := h_loc_24619 Z _ z 0 _ int_109 (char_zero_coordinate_estimate h_arg_266 top bot c Z z 0 _ hs int_109 hc)
  refine ⟨g, ?_⟩
  unfold uniform_polynomial_criterion at hg ⊢
  refine hg.trans ?_
  have hB : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hcard
  have h_loc_18083 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.mul_pow_le_of_mul_le (by norm_num)
  rw [pow_one] at h_loc_18083
  have hp := hK.analytic_component_size.2.1
  have hQ := hK.re_quadratic_form_pos
  have h1 : (Fintype.card B : ℝ) * (2 * Real.exp (-K.prime_parameter_2)) ≤ K.Q * (2 * Real.exp (-K.prime_parameter_2)) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right h_loc_18083 he.le]

end w_arith.E.RationalUltrascale
