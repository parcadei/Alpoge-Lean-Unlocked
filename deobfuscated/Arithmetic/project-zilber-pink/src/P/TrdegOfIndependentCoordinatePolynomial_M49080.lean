import P.ScaledMulMemFiltration_M32929

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace finite_scale_index.L
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H H' W g g' : 𝔸}

def algebra_transform_1 (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H + H * H)
def algebra_transform_2 (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H * H - H)
def preserves_product_and_polynomial (H v : 𝔸) : Prop := algebra_transform_1 H * v * (1 - algebra_transform_1 H) = 0 ∧ (1 - algebra_transform_2 H) * v * algebra_transform_2 H = 0

theorem mul_transform_eq_neg (h : H * H * H = H) : H * algebra_transform_2 H = -algebra_transform_2 H := by
  linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem mul_transform_eq_of_cube_eq_self (h : H * H * H = H) : H * algebra_transform_1 H = algebra_transform_1 H := by
  linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem eventually_plane_integral_estimate (h : H * H * H = H) (e : H * W - W * H = -W) : W * algebra_transform_2 H = 0 ∧ algebra_transform_1 H * W = 0 ∧ W ^ 3 = 0 := by
  have shifted_commutator_sandwich_eq_zero : W * algebra_transform_2 H = 0 := by
    linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + H * H * e + H * e * (H - 1) + e * (H - 1) * (H - 1) - e)
  have mul_106 : W * W * H = W * W := by
    linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      W * shifted_commutator_sandwich_eq_zero - shifted_commutator_sandwich_eq_zero * W + (2 : ℂ)⁻¹ • (W * H * e + W * e * (H - 1) - W * e)
  refine ⟨shifted_commutator_sandwich_eq_zero, ?_, ?_⟩
  · linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + e * H * H + (H + 1) * e * H + (H + 1) * (H + 1) * e - e)
  · linear_combination (norm := noncomm_ring) W * mul_106 - mul_106 * W + W * W * e
theorem adjoint_sub_eq_smul_imaginary_unit (h : H * H * H = H) (e : H * H' - H' * H = H - H') : algebra_transform_1 H * algebra_transform_1 H' = algebra_transform_1 H ∧ algebra_transform_2 H' * algebra_transform_2 H = algebra_transform_2 H := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := eventually_plane_integral_estimate (W := H' - H) h (by linear_combination (norm := noncomm_ring) e)
  have a : algebra_transform_1 H * H' = algebra_transform_1 H := by
    linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) mul_106 + (2 : ℂ)⁻¹ • h
  have b : H' * algebra_transform_2 H = -algebra_transform_2 H := by
    linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) shifted_commutator_sandwich_eq_zero + (2 : ℂ)⁻¹ • h
  generalize algebra_transform_1 H = P at a ⊢
  generalize algebra_transform_2 H = Q at b ⊢
  constructor
  · linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (a + a * H' + a)
  · linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (H' * b - b - b)
theorem ope_100 (e : H * H' - H' * H = H - H') : H' * H - H * H' = H' - H := by rw [← neg_sub, e, neg_sub]
theorem preserves_product_and_polynomial.trdeg_of_independent_coordinate_polynomials (h : H * H * H = H) (h' : H' * H' * H' = H') (e : H * H' - H' * H = H - H') {v : 𝔸} (k : preserves_product_and_polynomial H v) : preserves_product_and_polynomial H' v := by
  obtain ⟨f1, f2⟩ := adjoint_sub_eq_smul_imaginary_unit h e
  obtain ⟨map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := adjoint_sub_eq_smul_imaginary_unit h' (ope_100 e)
  constructor
  · linear_combination (norm := noncomm_ring) algebra_transform_1 H' * k.1 * (1 - algebra_transform_1 H') - map_ring_bifiltration_exp_mul_exp * v * (1 - algebra_transform_1 H') - algebra_transform_1 H' * algebra_transform_1 H * v * f1
  · linear_combination (norm := noncomm_ring) (1 - algebra_transform_2 H') * k.2 * algebra_transform_2 H' - (1 - algebra_transform_2 H') * v * lie_bracket_matrix_intertwine - f2 * v * algebra_transform_2 H * algebra_transform_2 H'
theorem conjugate_tripotent (e : g' * g = 1) (h : H * H * H = H) : g * H * g' * (g * H * g') * (g * H * g') = g * H * g' := by
  linear_combination (norm := noncomm_ring) g * h * g' + g * H * e * H * g' * g * H * g' + g * H * H * e * H * g'
theorem algebra_transform_conjugate (e : g' * g = 1) : algebra_transform_1 (g * H * g') = g * algebra_transform_1 H * g' := by
  linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem algebra_transform_conjugate_1 (e : g' * g = 1) : algebra_transform_2 (g * H * g') = g * algebra_transform_2 H * g' := by
  linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem preserves_product_iff_conjugate (e : g' * g = 1) (e' : g * g' = 1) (v : 𝔸) : preserves_product_and_polynomial (g * H * g') v ↔ preserves_product_and_polynomial H (g' * v * g) := by
  have z : ∀ X, g * X * g' = 0 ↔ X = 0 := fun X => ⟨fun h => by
    linear_combination (norm := noncomm_ring) g' * h * g - e * X * g' * g - X * e, fun h => by rw [h, mul_zero, zero_mul]⟩
  rw [preserves_product_and_polynomial, preserves_product_and_polynomial, algebra_transform_conjugate e, algebra_transform_conjugate_1 e, ← z (algebra_transform_1 H * _ * _), ← z ((1 - algebra_transform_2 H) * _ * _)]
  generalize algebra_transform_1 H = P
  generalize algebra_transform_2 H = Q
  refine and_congr (Eq.congr_left ?_) (Eq.congr_left ?_)
  · linear_combination (norm := noncomm_ring) -(g * P * g' * v * e')
  · linear_combination (norm := noncomm_ring) -(e' * v * g * Q * g')

def scaled_matrix_intertwining (A : 𝔸) : 𝔸 := 1 + A + (2 : ℂ)⁻¹ • A ^ 2
theorem scaled_matrix_mul_neg_eq_one {A : 𝔸} (h : A ^ 3 = 0) : scaled_matrix_intertwining A * scaled_matrix_intertwining (-A) = 1 := by
  simp only [scaled_matrix_intertwining]
  linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (4 : ℂ)⁻¹ • (h * A)
theorem scaled_intertwining_add {A B : 𝔸} (c : A * B = B * A) (t1 : A * B * B = 0) (t2 : A * A * B = 0) : scaled_matrix_intertwining (A + B) = scaled_matrix_intertwining A * scaled_matrix_intertwining B := by
  simp only [scaled_matrix_intertwining]
  linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • (c + t1 + t2)) - (4 : ℂ)⁻¹ • (t2 * B)
theorem nilpotent_conjugation_expansion {A X : 𝔸} (h : A ^ 3 = 0)
    (a : A * (A * (A * X - X * A) - (A * X - X * A) * A) - (A * (A * X - X * A) - (A * X - X * A) * A) * A = 0) :
    scaled_matrix_intertwining A * X = (X + (A * X - X * A) + (2 : ℂ)⁻¹ • (A * (A * X - X * A) - (A * X - X * A) * A)) * scaled_matrix_intertwining A := by
  have r : A * A * X * A = A * X * A * A := by
    linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (3 : ℂ)⁻¹ • (h * X - X * h - a)
  simp only [scaled_matrix_intertwining]
  linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • r) - (4 : ℂ)⁻¹ • (r * A - A * X * h + X * h * A)

end finite_scale_index.L
