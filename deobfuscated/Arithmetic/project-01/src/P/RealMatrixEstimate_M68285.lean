module
public import P.PeriodFrameCoordinates_M57805

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

private lemma quadratic_sub_diagonal_even {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (hB : B.IsSymm) (n : Fin g → ℤ) :
    Even (n ⬝ᵥ B *ᵥ n - n ⬝ᵥ fun j => B j j) := by
  set L : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => if j < i then B i j else 0
  have h_mem_1416 : B = L + Lᵀ + diagonal (fun j => B j j) := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [L, h, not_lt.mpr h.le, h.ne, hB.apply]
    · simp [L]
    · simp [L, h, not_lt.mpr h.le, h.ne']
  have hT : n ⬝ᵥ Lᵀ *ᵥ n = n ⬝ᵥ L *ᵥ n := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hsplit : n ⬝ᵥ B *ᵥ n =
      2 * (n ⬝ᵥ L *ᵥ n) + n ⬝ᵥ diagonal (fun j => B j j) *ᵥ n := by
    conv_lhs => rw [h_mem_1416]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hT]
    ring
  have hD : n ⬝ᵥ diagonal (fun j => B j j) *ᵥ n - (n ⬝ᵥ fun j => B j j) =
      ∑ i, B i i * (n i * (n i - 1)) := by
    rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]
    ring
  rw [hsplit, add_sub_assoc, hD]
  refine (even_two_mul _).add (even_iff_two_dvd.mpr (Finset.dvd_sum fun i _ => ?_))
  exact Dvd.dvd.mul_left (even_iff_two_dvd.mp (Int.even_mul_pred_self (n i))) _

private lemma symmetric_dot_mul_vec {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ)
    (hA : Aᵀ = A) (v w : Fin g → ℂ) : v ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

theorem real_matrix_estimate : polynomial_coefficient_condition_22 := by
  intro g τ _ B hB α β
  unfold theta_characteristic_value
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨m, hm⟩ := quadratic_sub_diagonal_even B hB n
  refine ⟨m, ?_⟩
  set u : Fin g → ℂ := fun j => (n j : ℂ) + α j
  set Int_101 : Matrix (Fin g) (Fin g) ℂ := B.map (Int.cast : ℤ → ℂ)
  set not_countable_image_ball : Fin g → ℂ := fun j => (n j : ℂ)
  set ac : Fin g → ℂ := fun j => (α j : ℂ)
  set bounded_polynomial_projection : Fin g → ℂ := fun j => (B j j : ℂ)
  have hsymm : Int_101ᵀ = Int_101 := by
    ext i j
    simp [Int_101, hB.apply i j]
  have huv : u = not_countable_image_ball + ac := rfl
  have h1 : u ⬝ᵥ (τ + Int_101) *ᵥ u = u ⬝ᵥ τ *ᵥ u +
      (not_countable_image_ball ⬝ᵥ Int_101 *ᵥ not_countable_image_ball + 2 * (not_countable_image_ball ⬝ᵥ Int_101 *ᵥ ac) + ac ⬝ᵥ Int_101 *ᵥ ac) := by
    rw [add_mulVec, dotProduct_add]
    congr 1
    rw [huv, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      symmetric_dot_mul_vec Int_101 hsymm ac not_countable_image_ball]
    ring
  have weierstrass_root_parameters :
      (fun j => ((β + B.map (Int.cast : ℤ → ℝ) *ᵥ α + fun j => (B j j : ℝ) / 2) j : ℂ)) =
        (fun j => (β j : ℂ)) + Int_101 *ᵥ ac + (1 / 2 : ℂ) • bounded_polynomial_projection := by
    ext j
    simp [Int_101, ac, bounded_polynomial_projection, mulVec, dotProduct]
    ring
  have h2 : u ⬝ᵥ (fun j => ((β + B.map (Int.cast : ℤ → ℝ) *ᵥ α +
      fun j => (B j j : ℝ) / 2) j : ℂ)) = u ⬝ᵥ (fun j => (β j : ℂ)) +
      (not_countable_image_ball ⬝ᵥ Int_101 *ᵥ ac + ac ⬝ᵥ Int_101 *ᵥ ac) + (not_countable_image_ball ⬝ᵥ bounded_polynomial_projection + ac ⬝ᵥ bounded_polynomial_projection) / 2 := by
    rw [weierstrass_root_parameters, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, huv]
    simp only [add_dotProduct]
    ring
  have h3 : (((α ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ α : ℝ)) : ℂ) = ac ⬝ᵥ Int_101 *ᵥ ac := by
    simp [Int_101, ac, mulVec, dotProduct]
  have h4 : (((α ⬝ᵥ fun j => (B j j : ℝ) : ℝ)) : ℂ) = ac ⬝ᵥ bounded_polynomial_projection := by
    simp [ac, bounded_polynomial_projection, dotProduct]
  have h5 : not_countable_image_ball ⬝ᵥ Int_101 *ᵥ not_countable_image_ball - not_countable_image_ball ⬝ᵥ bounded_polynomial_projection = 2 * (m : ℂ) := by
    have := congrArg (Int.cast : ℤ → ℂ) hm
    push_cast [dotProduct, mulVec] at this
    simp only [Int_101, not_countable_image_ball, bounded_polynomial_projection, dotProduct, mulVec, Matrix.map_apply]
    rw [this]
    ring
  linear_combination (Real.pi * I) * h1 - (2 * Real.pi * I) * h2 + (Real.pi * I) * h3 +
    (Real.pi * I) * h4 + (Real.pi * I) * h5

end w_arith.AbelianHeights_1
