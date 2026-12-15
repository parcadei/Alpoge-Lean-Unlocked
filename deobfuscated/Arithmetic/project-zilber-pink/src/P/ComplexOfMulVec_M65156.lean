module
public import P.ThetaValueEqPhase_M04194
public import P.SymmetricQuadraticFormParity_M91193
public import P.AffineChartToSections_M13684

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private lemma exp_mul_eq_of_add_eq {t x y u v w : ℂ} (h : x + y + w = u + v) :
    exp x * (exp y * t) * exp w = exp u * (t * exp v) := by
  calc exp x * (exp y * t) * exp w = t * exp (x + y + w) := by
        rw [Complex.exp_add, Complex.exp_add]; ring
    _ = exp u * (t * exp v) := by rw [h, Complex.exp_add]; ring

abbrev complex_of_int_matrix (A : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  A.map (Int.cast : ℤ → ℂ)

private lemma complex_of_mul_vec (A : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    complex_of_integer_vector (A *ᵥ n) = complex_of_int_matrix A *ᵥ complex_of_integer_vector n := by
  ext j
  simp [complex_of_integer_vector, mulVec, dotProduct]

private lemma complex_of_integer_vector_neg (n : Fin g → ℤ) : complex_of_integer_vector (-n) = -complex_of_integer_vector n := by
  ext j
  simp [complex_of_integer_vector]

private lemma mul_vec_dot_eq_dot_transpose_1 (M : Matrix (Fin g) (Fin g) ℂ) (v w : Fin g → ℂ) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ Mᵀ *ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

private theorem theta_phase_first_translation {τ' P : Matrix (Fin g) (Fin g) ℂ}
    {A C : Matrix (Fin g) (Fin g) ℤ} (hτ' : τ'.IsSymm)
    (hP : P = complex_of_int_matrix A - τ' * complex_of_int_matrix C) (hN : ((complex_of_int_matrix C)ᵀ * P).IsSymm)
    (a b α : Fin g → ℂ)
    (ha : ∀ n : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ complex_of_integer_vector (A *ᵥ n)) +
        2 * Real.pi * I * (b ⬝ᵥ complex_of_integer_vector (C *ᵥ n)) -
        Real.pi * I * (complex_of_integer_vector n ⬝ᵥ ((complex_of_int_matrix C)ᵀ * complex_of_int_matrix A) *ᵥ complex_of_integer_vector n)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ complex_of_integer_vector n)))
    (n : Fin g → ℤ) (z : Fin g → ℂ) :
    theta_phase_2 τ' a b (P *ᵥ (z + complex_of_integer_vector n)) *
        exp (-(Real.pi * I * ((z + complex_of_integer_vector n) ⬝ᵥ ((complex_of_int_matrix C)ᵀ * P) *ᵥ (z + complex_of_integer_vector n)))) =
      exp (2 * Real.pi * I * (α ⬝ᵥ complex_of_integer_vector n)) *
        (theta_phase_2 τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((complex_of_int_matrix C)ᵀ * P) *ᵥ z)))) := by
  set N := (complex_of_int_matrix C)ᵀ * P with h_loc_22791
  set integral_field_realization_norm_of_coords := complex_of_integer_vector n
  have hsplit : P *ᵥ (z + integral_field_realization_norm_of_coords) = P *ᵥ z + τ' *ᵥ complex_of_integer_vector (-(C *ᵥ n)) + complex_of_integer_vector (A *ᵥ n) := by
    rw [complex_of_integer_vector_neg, complex_of_mul_vec, complex_of_mul_vec, hP]
    simp only [mulVec_add, sub_mulVec, mulVec_neg, ← mulVec_mulVec]
    abel
  rw [hsplit, theta_phase_add_integer, theta_phase_add_period hτ', ← ha n]
  have f1 : complex_of_integer_vector (-(C *ᵥ n)) ⬝ᵥ τ' *ᵥ complex_of_integer_vector (-(C *ᵥ n)) =
      integral_field_realization_norm_of_coords ⬝ᵥ ((complex_of_int_matrix C)ᵀ * complex_of_int_matrix A) *ᵥ integral_field_realization_norm_of_coords - integral_field_realization_norm_of_coords ⬝ᵥ N *ᵥ integral_field_realization_norm_of_coords := by
    rw [complex_of_integer_vector_neg, complex_of_mul_vec, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      mul_vec_dot_eq_dot_transpose_1, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
      show τ' * complex_of_int_matrix C = complex_of_int_matrix A - P by rw [hP]; abel, Matrix.mul_sub, sub_mulVec,
      dotProduct_sub]
  have f2 : complex_of_integer_vector (-(C *ᵥ n)) ⬝ᵥ (P *ᵥ z + b) = -(integral_field_realization_norm_of_coords ⬝ᵥ N *ᵥ z) -
      b ⬝ᵥ complex_of_integer_vector (C *ᵥ n) := by
    rw [complex_of_integer_vector_neg, neg_dotProduct, dotProduct_add, h_loc_22791, ← mulVec_mulVec,
      ← mul_vec_dot_eq_dot_transpose_1, dotProduct_comm (complex_of_integer_vector (C *ᵥ n)) b, complex_of_mul_vec]
    ring
  have lie_bracket_matrix_intertwine : (z + integral_field_realization_norm_of_coords) ⬝ᵥ N *ᵥ (z + integral_field_realization_norm_of_coords) = z ⬝ᵥ N *ᵥ z + 2 * (integral_field_realization_norm_of_coords ⬝ᵥ N *ᵥ z) + integral_field_realization_norm_of_coords ⬝ᵥ N *ᵥ integral_field_realization_norm_of_coords := by
    have := dot_mul_vec_comm_of_symm hN z integral_field_realization_norm_of_coords
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  refine exp_mul_eq_of_add_eq ?_
  rw [f1, f2, lie_bracket_matrix_intertwine]
  ring

private theorem theta_phase_second_translation {τ τ' P : Matrix (Fin g) (Fin g) ℂ}
    {B C D : Matrix (Fin g) (Fin g) ℤ} (hτ : τ.IsSymm) (hτ' : τ'.IsSymm)
    (hP : P * τ = τ' * complex_of_int_matrix D - complex_of_int_matrix B)
    (hQ : ((complex_of_int_matrix D)ᵀ + τ * (complex_of_int_matrix C)ᵀ) * P = 1)
    (hN : ((complex_of_int_matrix C)ᵀ * P).IsSymm) (a b β : Fin g → ℂ)
    (hb : ∀ m : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ complex_of_integer_vector (-(B *ᵥ m))) -
        2 * Real.pi * I * (b ⬝ᵥ complex_of_integer_vector (D *ᵥ m)) -
        Real.pi * I * (complex_of_integer_vector m ⬝ᵥ ((complex_of_int_matrix D)ᵀ * complex_of_int_matrix B) *ᵥ complex_of_integer_vector m)) =
      exp (-(2 * Real.pi * I * (β ⬝ᵥ complex_of_integer_vector m))))
    (m : Fin g → ℤ) (z : Fin g → ℂ) :
    theta_phase_2 τ' a b (P *ᵥ (z + τ *ᵥ complex_of_integer_vector m)) *
        exp (-(Real.pi * I * ((z + τ *ᵥ complex_of_integer_vector m) ⬝ᵥ ((complex_of_int_matrix C)ᵀ * P) *ᵥ
          (z + τ *ᵥ complex_of_integer_vector m)))) =
      exp (-(Real.pi * I * (complex_of_integer_vector m ⬝ᵥ τ *ᵥ complex_of_integer_vector m)) -
          2 * Real.pi * I * (complex_of_integer_vector m ⬝ᵥ (z + β))) *
        (theta_phase_2 τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((complex_of_int_matrix C)ᵀ * P) *ᵥ z)))) := by
  set N := (complex_of_int_matrix C)ᵀ * P with h_loc_22791
  set mv := complex_of_integer_vector m
  have hsplit : P *ᵥ (z + τ *ᵥ mv) =
      P *ᵥ z + τ' *ᵥ complex_of_integer_vector (D *ᵥ m) + complex_of_integer_vector (-(B *ᵥ m)) := by
    rw [complex_of_integer_vector_neg, complex_of_mul_vec, complex_of_mul_vec, mulVec_add, mulVec_mulVec, hP,
      sub_mulVec, ← mulVec_mulVec]
    abel
  rw [hsplit, theta_phase_add_integer, theta_phase_add_period hτ']
  have hb' := hb m
  have hQ' : (complex_of_int_matrix D)ᵀ * P + τ * (N) = 1 := by
    rw [h_loc_22791, ← Matrix.mul_assoc, ← Matrix.add_mul]; exact hQ
  have exists_galois_compatible_level : complex_of_integer_vector (D *ᵥ m) ⬝ᵥ τ' *ᵥ complex_of_integer_vector (D *ᵥ m) +
      (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) = mv ⬝ᵥ τ *ᵥ mv + mv ⬝ᵥ ((complex_of_int_matrix D)ᵀ * complex_of_int_matrix B) *ᵥ mv := by
    rw [complex_of_mul_vec, mul_vec_dot_eq_dot_transpose_1, mul_vec_dot_eq_dot_transpose_1, mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, mulVec_mulVec, hτ.eq, ← dotProduct_add, ← add_mulVec]
    have : (complex_of_int_matrix D)ᵀ * τ' * complex_of_int_matrix D + τ * N * τ =
        τ + (complex_of_int_matrix D)ᵀ * complex_of_int_matrix B := by
      rw [Matrix.mul_assoc _ τ', show τ' * complex_of_int_matrix D = P * τ + complex_of_int_matrix B by
        rw [hP]; abel, Matrix.mul_add, ← Matrix.mul_assoc, add_right_comm, ← Matrix.add_mul, hQ',
        Matrix.one_mul]
    rw [this, add_mulVec, dotProduct_add]
  have g2 : complex_of_integer_vector (D *ᵥ m) ⬝ᵥ P *ᵥ z + (τ *ᵥ mv) ⬝ᵥ N *ᵥ z = mv ⬝ᵥ z := by
    rw [complex_of_mul_vec, mul_vec_dot_eq_dot_transpose_1, mul_vec_dot_eq_dot_transpose_1, mulVec_mulVec, mulVec_mulVec,
      hτ.eq, ← dotProduct_add, ← add_mulVec, hQ', one_mulVec]
  have lie_bracket_matrix_intertwine : (z + τ *ᵥ mv) ⬝ᵥ N *ᵥ (z + τ *ᵥ mv) =
      z ⬝ᵥ N *ᵥ z + 2 * ((τ *ᵥ mv) ⬝ᵥ N *ᵥ z) + (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) := by
    have := dot_mul_vec_comm_of_symm hN z (τ *ᵥ mv)
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  have hu : exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ (z + β))) =
      exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ z) +
        (2 * Real.pi * I * (a ⬝ᵥ complex_of_integer_vector (-(B *ᵥ m))) -
          2 * Real.pi * I * (b ⬝ᵥ complex_of_integer_vector (D *ᵥ m)) -
          Real.pi * I * (mv ⬝ᵥ ((complex_of_int_matrix D)ᵀ * complex_of_int_matrix B) *ᵥ mv))) := by
    rw [Complex.exp_add _ (_ - _), hb', ← Complex.exp_add]
    congr 1
    rw [dotProduct_add, dotProduct_comm mv β]
    ring
  rw [hu]
  refine exp_mul_eq_of_add_eq ?_
  rw [lie_bracket_matrix_intertwine, dotProduct_add, dotProduct_comm (complex_of_integer_vector (D *ᵥ m)) b]
  linear_combination (-(↑Real.pi * I)) * exists_galois_compatible_level - 2 * ↑Real.pi * I * g2

private lemma complex_symplectic_block_identities {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) :
    (complex_of_int_matrix A)ᵀ * complex_of_int_matrix C = (complex_of_int_matrix C)ᵀ * complex_of_int_matrix A ∧
      (complex_of_int_matrix B)ᵀ * complex_of_int_matrix D = (complex_of_int_matrix D)ᵀ * complex_of_int_matrix B ∧
      (complex_of_int_matrix A)ᵀ * complex_of_int_matrix D - (complex_of_int_matrix C)ᵀ * complex_of_int_matrix B = 1 ∧
      complex_of_int_matrix C * (complex_of_int_matrix D)ᵀ = complex_of_int_matrix D * (complex_of_int_matrix C)ᵀ ∧
      (complex_of_int_matrix D)ᵀ * complex_of_int_matrix A - (complex_of_int_matrix B)ᵀ * complex_of_int_matrix C = 1 := by
  obtain ⟨h₁, h₂, h₃, -, h₅, -⟩ := symplectic_block_transpose_eq h
  have h₆ := symplectic_transpose_block_identity h
  have hc : ∀ X Y : Matrix (Fin g) (Fin g) ℤ, X = Y → complex_of_int_matrix X = complex_of_int_matrix Y :=
    fun X Y hXY => by rw [hXY]
  have hmul : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      complex_of_int_matrix (X * Y) = complex_of_int_matrix X * complex_of_int_matrix Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_mul X Y
  have hsub : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      complex_of_int_matrix (X - Y) = complex_of_int_matrix X - complex_of_int_matrix Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_sub X Y
  have bounded_field_representation_one : complex_of_int_matrix (1 : Matrix (Fin g) (Fin g) ℤ) = 1 :=
    (Int.castRingHom ℂ).mapMatrix.map_one
  have trace_bound_of_entry_bounds : ∀ X : Matrix (Fin g) (Fin g) ℤ, complex_of_int_matrix Xᵀ = (complex_of_int_matrix X)ᵀ :=
    fun X => Matrix.transpose_map
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hc _ _ h₁; rwa [hmul, hmul, trace_bound_of_entry_bounds, trace_bound_of_entry_bounds] at this
  · have := hc _ _ h₂; rwa [hmul, hmul, trace_bound_of_entry_bounds, trace_bound_of_entry_bounds] at this
  · have := hc _ _ h₃; rwa [hsub, hmul, hmul, trace_bound_of_entry_bounds, trace_bound_of_entry_bounds, bounded_field_representation_one] at this
  · have := hc _ _ h₅; rwa [hmul, hmul, trace_bound_of_entry_bounds, trace_bound_of_entry_bounds] at this
  · have := hc _ _ h₆; rwa [hsub, hmul, hmul, trace_bound_of_entry_bounds, trace_bound_of_entry_bounds, bounded_field_representation_one] at this

theorem period_action_inverse_transpose_unit (hact : siegel_transform_action_laws)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    Siegel_1 (siegel_transform γ τ) ∧ IsUnit ((period_matrix_action γ τ)⁻¹ᵀ).det ∧
      (period_matrix_action γ τ)⁻¹ᵀ =
        complex_of_int_matrix γ.toBlocks₁₁ - siegel_transform γ τ * complex_of_int_matrix γ.toBlocks₂₁ ∧
      (period_matrix_action γ τ)⁻¹ᵀ * τ =
        siegel_transform γ τ * complex_of_int_matrix γ.toBlocks₂₂ - complex_of_int_matrix γ.toBlocks₁₂ ∧
      ((complex_of_int_matrix γ.toBlocks₂₂)ᵀ + τ * (complex_of_int_matrix γ.toBlocks₂₁)ᵀ) *
        (period_matrix_action γ τ)⁻¹ᵀ = 1 ∧
      ((complex_of_int_matrix γ.toBlocks₂₁)ᵀ * (period_matrix_action γ τ)⁻¹ᵀ).IsSymm := by
  obtain ⟨dif_105, h_loc_7532, -⟩ := hact g γ hγ τ hτ
  obtain ⟨hCA, hBD, hAD, hCD, hDA⟩ :=
    complex_symplectic_block_identities (from_blocks_mem_symplectic_group hγ)
  set MultiplicativeBifiltration := complex_of_int_matrix γ.toBlocks₁₁
  set Int_101 := complex_of_int_matrix γ.toBlocks₁₂
  set has_scaled_derivative_denominators := complex_of_int_matrix γ.toBlocks₂₁
  set Dc := complex_of_int_matrix γ.toBlocks₂₂
  set Q := period_matrix_action γ τ with h_loc_22225
  set τ' := siegel_transform γ τ with h_arg_1740
  have h_loc_969 : Q * Q⁻¹ = 1 := mul_nonsing_inv Q dif_105
  have hQQ' : Q⁻¹ * Q = 1 := nonsing_inv_mul Q dif_105
  have hPQ : Q⁻¹ᵀ * Qᵀ = 1 := by rw [← transpose_mul, h_loc_969, transpose_one]
  have hQP : Qᵀ * Q⁻¹ᵀ = 1 := by rw [← transpose_mul, hQQ', transpose_one]
  have h_loc_18107 : Qᵀ = Dcᵀ + τ * has_scaled_derivative_denominatorsᵀ := by
    rw [h_loc_22225, period_matrix_action, transpose_add, transpose_mul, hτ.1.eq, add_comm]
  have huniq : ∀ X Y : Matrix (Fin g) (Fin g) ℂ, Qᵀ * X = Y → X = Q⁻¹ᵀ * Y := by
    intro X Y hXY
    rw [← hXY, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have h_loc_155 : Qᵀ * τ' = τ * MultiplicativeBifiltrationᵀ + Int_101ᵀ := by
    conv_lhs => rw [← h_loc_7532.1.eq]
    rw [h_arg_1740, siegel_transform, transpose_mul, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
      siegel_matrix_transform, transpose_add, transpose_mul, hτ.1.eq]
  refine ⟨h_loc_7532, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_transpose]
    exact (isUnit_nonsing_inv_det Q dif_105)
  · symm
    rw [← Matrix.mul_one (Q⁻¹ᵀ)]
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h_loc_155, h_loc_18107]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hCA, ← hDA]
    abel
  · symm
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h_loc_155, h_loc_18107]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hBD, sub_eq_iff_eq_add.mp hAD, Matrix.mul_add, Matrix.mul_one]
    abel
  · rw [← h_loc_18107, hQP]
  · have hC : Q * has_scaled_derivative_denominatorsᵀ = has_scaled_derivative_denominators * Qᵀ := by
      rw [h_loc_18107, h_loc_22225, period_matrix_action, Matrix.add_mul, Matrix.mul_add, hCD,
        Matrix.mul_assoc]
      abel
    have hsym : has_scaled_derivative_denominatorsᵀ * Q⁻¹ᵀ = Q⁻¹ * has_scaled_derivative_denominators := by
      calc has_scaled_derivative_denominatorsᵀ * Q⁻¹ᵀ = Q⁻¹ * (Q * has_scaled_derivative_denominatorsᵀ) * Q⁻¹ᵀ := by
            rw [← Matrix.mul_assoc, hQQ', Matrix.one_mul]
        _ = Q⁻¹ * has_scaled_derivative_denominators := by rw [hC, Matrix.mul_assoc, Matrix.mul_assoc, hQP, Matrix.mul_one]
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_transpose, transpose_transpose, hsym]

private lemma half_dot_product_cast (u v : Fin g → ℤ) :
    (fun i => (u i : ℂ) / 2) ⬝ᵥ complex_of_integer_vector v = ((u ⬝ᵥ v : ℤ) : ℂ) / 2 := by
  simp only [dotProduct, complex_of_integer_vector, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma complex_cast_quadratic_form (S : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    complex_of_integer_vector n ⬝ᵥ complex_of_int_matrix S *ᵥ complex_of_integer_vector n = ((n ⬝ᵥ S *ᵥ n : ℤ) : ℂ) := by
  rw [← complex_of_mul_vec]
  simp [dotProduct, complex_of_integer_vector]

private lemma complex_cast_transpose_mul (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (complex_of_int_matrix X)ᵀ * complex_of_int_matrix Y = complex_of_int_matrix (Xᵀ * Y) := by
  rw [show complex_of_int_matrix (Xᵀ * Y) = complex_of_int_matrix Xᵀ * complex_of_int_matrix Y from
    (Int.castRingHom ℂ).mapMatrix.map_mul _ _]
  rfl

private lemma exp_pi_mul_even_int (j : ℤ) : exp (Real.pi * I * (2 * j)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨j, by ring⟩

private lemma theta_characteristic_first_phase {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (n : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ complex_of_integer_vector (γ.toBlocks₁₁ *ᵥ n)) +
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ complex_of_integer_vector (γ.toBlocks₂₁ *ᵥ n)) -
        Real.pi * I * (complex_of_integer_vector n ⬝ᵥ ((complex_of_int_matrix γ.toBlocks₂₁)ᵀ *
          complex_of_int_matrix γ.toBlocks₁₁) *ᵥ complex_of_integer_vector n)) =
      exp (2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ complex_of_integer_vector n)) := by
  have hb := from_blocks_mem_symplectic_group hγ
  obtain ⟨hCA, -, -, -, -, -⟩ := symplectic_block_transpose_eq hb
  obtain ⟨k, hk⟩ := symplectic_first_diagonal_parity hb
  have hS : (γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hCA]
  obtain ⟨k', hk'⟩ := symmetric_quadratic_form_parity hS n
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₁₁ *ᵥ n) +
      (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₂₁ *ᵥ n) -
      n ⬝ᵥ (γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁) *ᵥ n = 2 * j := by
    refine ⟨k ⬝ᵥ n - k', ?_⟩
    rw [← hCA, hk', dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose, ← add_dotProduct, hk, add_dotProduct, smul_dotProduct]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [zero_dotProduct, mul_zero, Complex.exp_zero, half_dot_product_cast,
    half_dot_product_cast, complex_cast_transpose_mul,
    complex_cast_quadratic_form]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← exp_pi_mul_even_int j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

private lemma theta_characteristic_second_phase {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (m : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          complex_of_integer_vector (-(γ.toBlocks₁₂ *ᵥ m))) -
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          complex_of_integer_vector (γ.toBlocks₂₂ *ᵥ m)) -
        Real.pi * I * (complex_of_integer_vector m ⬝ᵥ ((complex_of_int_matrix γ.toBlocks₂₂)ᵀ *
          complex_of_int_matrix γ.toBlocks₁₂) *ᵥ complex_of_integer_vector m)) =
      exp (-(2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ complex_of_integer_vector m))) := by
  have hb := from_blocks_mem_symplectic_group hγ
  obtain ⟨-, hBD, -, -, -, -⟩ := symplectic_block_transpose_eq hb
  obtain ⟨k, hk⟩ := symplectic_second_diagonal_parity hb
  have hS : (γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hBD]
  obtain ⟨k', hk'⟩ := symmetric_quadratic_form_parity hS m
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ
      (-(γ.toBlocks₁₂ *ᵥ m)) - (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ
      (γ.toBlocks₂₂ *ᵥ m) - m ⬝ᵥ (γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂) *ᵥ m = 2 * j := by
    refine ⟨-(k ⬝ᵥ m + k'), ?_⟩
    have valuation_condition_of_analytic_hypotheses := congrArg (· ⬝ᵥ m) hk
    simp only [add_dotProduct, smul_dotProduct] at valuation_condition_of_analytic_hypotheses
    rw [← hBD, hk', dotProduct_neg, dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose]
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at valuation_condition_of_analytic_hypotheses
    linear_combination (-1 : ℤ) * valuation_condition_of_analytic_hypotheses
  rw [zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, half_dot_product_cast,
    half_dot_product_cast, complex_cast_transpose_mul,
    complex_cast_quadratic_form]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← exp_pi_mul_even_int j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

theorem exists_theta_transformation_scalar (hact : siegel_transform_action_laws) (hlo_136 : mv_polynomial_filtration_condition)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    ∃ s : ℂ, ∀ z : Fin g → ℂ,
      theta_phase_2 (siegel_transform γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((period_matrix_action γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((complex_of_int_matrix γ.toBlocks₂₁)ᵀ *
          (period_matrix_action γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * theta_phase_2 τ 0 0 z := by
  obtain ⟨h_loc_7532, -, hP₁, hP₂, hQ, hN⟩ := period_action_inverse_transpose_unit hact hγ hτ
  refine quasiperiodic_integer_translation hlo_136 hτ 0 0 ?_
    (fun n z => theta_phase_first_translation h_loc_7532.1 hP₁ hN _ _ 0
      (theta_characteristic_first_phase hγ) n z)
    (fun m z => theta_phase_second_translation hτ.1 h_loc_7532.1 hP₂ hQ hN _ _ 0
      (theta_characteristic_second_phase hγ) m z)
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2]
  have hq : Differentiable ℂ fun z : Fin g → ℂ => z ⬝ᵥ ((complex_of_int_matrix γ.toBlocks₂₁)ᵀ *
      (period_matrix_action γ τ)⁻¹ᵀ) *ᵥ z := by
    unfold dotProduct mulVec dotProduct; fun_prop
  exact (differentiable_theta_phase_mul_vec 2 two_pos h_loc_7532 _ _ _).mul
    ((hq.const_mul _).neg.cexp)

theorem exists_nonzero_theta_multiplier (hact : siegel_transform_action_laws)
    (hlo_136 : mv_polynomial_filtration_condition) (hnz : exists_ne_zero_theta_value)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ z : Fin g → ℂ,
      theta_phase_2 (siegel_transform γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((period_matrix_action γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((complex_of_int_matrix γ.toBlocks₂₁)ᵀ *
          (period_matrix_action γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * theta_phase_2 τ 0 0 z := by
  obtain ⟨s, hs⟩ := exists_theta_transformation_scalar hact hlo_136 hγ hτ
  refine ⟨s, fun h0 => ?_, hs⟩
  obtain ⟨h_loc_7532, h_loc_14659, -⟩ := period_action_inverse_transpose_unit hact hγ hτ
  set P := (period_matrix_action γ τ)⁻¹ᵀ
  obtain ⟨z₀, hz₀⟩ := hnz g 2 _ h_loc_7532
    (prime_local_projector 2 two_pos fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i,
      prime_local_projector 2 two_pos fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i)
  have hPz : P *ᵥ (P⁻¹ *ᵥ z₀) = z₀ := by
    rw [mulVec_mulVec, mul_nonsing_inv P ((P.isUnit_iff_isUnit_det).1
      ((P.isUnit_iff_isUnit_det).2 h_loc_14659)), one_mulVec]
  have h := hs (P⁻¹ *ᵥ z₀)
  rw [h0, zero_mul, hPz] at h
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2, grid_point_dot_integer_vector 2 two_pos] at h
  simp only [mul_eq_zero, Complex.exp_ne_zero, false_or, or_false] at h
  exact hz₀ h

end w_arith.AbelianHeights_1
