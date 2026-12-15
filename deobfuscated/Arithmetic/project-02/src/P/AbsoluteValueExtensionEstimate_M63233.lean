import P.ExistsChartForParameterFiber_M53953
import P.Jump_M35996

noncomputable section

namespace w_arith.ExtensionMatrices.PolynomialHeight

open w_arith.V.EffectiveForm_1

theorem absolute_value_extension_estimate {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    1 ≤ G g ∧ g + 1 ≤ (g + 1) ^ 5 * G g ∧ (g + 1) ^ 3 ≤ (g + 1) ^ 5 * G g ∧
      G ((g + 1) ^ 5 * G g) + 1 ≤ G' g ∧ g * g * G ((g + 1) ^ 5 * G g) ≤ G' g := by
  have h := hL.1
  have continuous_matrix_eq : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (h.2 g)
  have h_lt_190 : g + 1 ≤ (g + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  have h_le_2910 : (g + 1) ^ 3 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hm : (g + 1) ^ 5 ≤ (g + 1) ^ 5 * G g := Nat.le_mul_of_pos_right _ continuous_matrix_eq
  have h1 : g + 1 ≤ G^[2] g := by have := h.add_le_iterate_succ_of_le_iterate_2 2 g; omega
  have h5 : 5 ≤ G^[2] g := le_trans (by norm_num) (h.thousand_le_majorant g)
  have five_le_prime_1 : (g + 1) ^ 5 ≤ G^[3] g := h.pow_le_span_bounded_monomials h1 h5
  have h_le_422 : G g ≤ G^[3] g := h.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl
  have hg' : (g + 1) ^ 5 * G g ≤ G^[4] g := h.mat_101 five_le_prime_1 h_le_422
  have h_le_413 : G ((g + 1) ^ 5 * G g) ≤ G^[5] g := h.apply_le_iterate_succ hg'
  have h_loc_21736 : 1 ≤ G^[5] g := by have := h.add_le_iterate_succ_of_le_iterate_2 5 g; omega
  have log_height_add_le_of_finrank_le : G ((g + 1) ^ 5 * G g) + 1 ≤ G^[6] g := h.lev_100 h_le_413 h_loc_21736
  have hgg : g ≤ G^[6] g := h.le_iterate_of_growth 6 g
  have h_le_465 : g * g ≤ G^[7] g := h.mat_101 hgg hgg
  have polynomial_matrix_identity_2 : G ((g + 1) ^ 5 * G g) ≤ G^[7] g := h.up h_le_413 (by norm_num)
  have hfin : g * g * G ((g + 1) ^ 5 * G g) ≤ G^[8] g := h.mat_101 h_le_465 polynomial_matrix_identity_2
  exact ⟨continuous_matrix_eq, h_lt_190.trans hm, h_le_2910.trans hm, (h.up log_height_add_le_of_finrank_le (by norm_num : 6 ≤ 99)).trans (hL.2 g),
    (h.up hfin (by norm_num : 8 ≤ 99)).trans (hL.2 g)⟩

end w_arith.ExtensionMatrices.PolynomialHeight
