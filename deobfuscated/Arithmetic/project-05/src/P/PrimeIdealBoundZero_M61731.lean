module
public import P.PoleBoundData_M70210
public import P.EtaleSolutionCombinedBound_M98778

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition
open w_arith.translated_modular_norm

def polynomial_complexity_bound_7 (s : ℕ) (matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ) (d q t : ℕ) : ℕ :=
  combined_polynomial_complexity_bound s (matrix_coordinate_polynomial_of_nondegenerate (six_mul_shifted_parameter_product s q t)) (kf (six_mul_shifted_parameter_product s q t)) d q t

def matrix_block_bound (cF : ℕ → ℕ → ℕ → ℕ) (B blockSize_1 : ℕ → ℕ) (s : ℕ) (matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ) (d q t : ℕ) : ℕ :=
  recursive_complexity_bound cF s (matrix_coordinate_polynomial_of_nondegenerate (six_mul_shifted_parameter_product s q t)) d q t (B (blockSize_1 (polynomial_complexity_bound_7 s matrix_coordinate_polynomial_of_nondegenerate kf d q t)))
    ((B (blockSize_1 (polynomial_complexity_bound_7 s matrix_coordinate_polynomial_of_nondegenerate kf d q t)) + 1) * blockSize_1 (polynomial_complexity_bound_7 s matrix_coordinate_polynomial_of_nondegenerate kf d q t))

theorem prime_ideal_bound_zero (q : ℕ) (δ A : ℝ) : prime_ideal_bound_condition_2 0 q δ A :=
  fun _ _ _ h => absurd h Module.finrank_pos.ne'

theorem finite_parameter_bound_of_pole_data {cF : ℕ → ℕ → ℕ → ℕ} {B blockSize_1 matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ} {s q : ℕ} (hG : PoleBoundData) (hF : is_field_bound cF)
    (hA : number_field_polynomial_condition_17) (hR : witt_linear_factorization_1) (hS : has_algebraic_point) (hB : polynomial_bound_condition B) (hO : block_size_condition blockSize_1) (hc : prime_sequence_growth q s matrix_coordinate_polynomial_of_nondegenerate kf)
    (hq : 3 ≤ q) (d t : ℕ) : prime_ideal_bound_condition_2 d q (1 / (t + 1)) (matrix_block_bound cF B blockSize_1 s matrix_coordinate_polynomial_of_nondegenerate kf d q t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact prime_ideal_bound_zero _ _ _
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, -⟩ := hS s (matrix_coordinate_polynomial_of_nondegenerate (six_mul_shifted_parameter_product s q t)) (kf (six_mul_shifted_parameter_product s q t)) d q t hd hq
  refine hG cF hF hA hR s _ _ d q t _ _ hd hq (hc _) ?_
  unfold polynomial_complexity_bound_7
  generalize combined_polynomial_complexity_bound s (matrix_coordinate_polynomial_of_nondegenerate (six_mul_shifted_parameter_product s q t)) (kf (six_mul_shifted_parameter_product s q t)) d q t = k at h1 h2 h3 h4 h5 ⊢
  have hs := hO.1 k
  have h_le_515 : k ≤ blockSize_1 k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h2 (by rw [Fintype.card_fin]; omega) (by omega) (Nat.succ_pos _) h5 h4
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [show d ≤ k by omega])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h5.trans h_le_515) (h4.trans h_le_515))

end w_arith.ridout_form_condition
