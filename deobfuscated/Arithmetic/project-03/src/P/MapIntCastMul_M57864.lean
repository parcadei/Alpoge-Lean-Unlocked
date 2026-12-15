module
public import P.SiegelTransformActionLaws_M48005

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private theorem complex_of_mul_vec (X : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℤ) :
    complex_of_integer_vector (X *ᵥ v) = X.map (Int.cast : ℤ → ℂ) *ᵥ complex_of_integer_vector v := by
  ext i
  simp [complex_of_integer_vector, mulVec, dotProduct]

private theorem complex_of_integer_vector_add (u v : Fin g → ℤ) :
    complex_of_integer_vector (u + v) = complex_of_integer_vector u + complex_of_integer_vector v := by
  ext i
  simp [complex_of_integer_vector]

private theorem complex_of_integer_vector_sub (u v : Fin g → ℤ) :
    complex_of_integer_vector (u - v) = complex_of_integer_vector u - complex_of_integer_vector v := by
  ext i
  simp [complex_of_integer_vector]

private theorem complex_of_integer_vector_neg (u : Fin g → ℤ) : complex_of_integer_vector (-u) = -complex_of_integer_vector u := by
  ext i
  simp [complex_of_integer_vector]

private theorem complex_of_integer_vector_dot_product (u v : Fin g → ℤ) :
    complex_of_integer_vector u ⬝ᵥ complex_of_integer_vector v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [complex_of_integer_vector, dotProduct]

private theorem map_int_cast_mul (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map (Int.cast : ℤ → ℂ) * Y.map (Int.cast : ℤ → ℂ) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private theorem map_complex_cast_congr {X Y : Matrix (Fin g) (Fin g) ℤ} (h : X = Y) :
    X.map (Int.cast : ℤ → ℂ) = Y.map (Int.cast : ℤ → ℂ) := by
  rw [h]

private theorem dot_product_mul_vec_transpose {R : Type*} [CommRing R]
    (A C : Matrix (Fin g) (Fin g) R) (x y : Fin g → R) :
    (A *ᵥ x) ⬝ᵥ (C *ᵥ y) = x ⬝ᵥ (Aᵀ * C) *ᵥ y := by
  rw [dotProduct_mulVec x, ← vecMul_vecMul, vecMul_transpose, dotProduct_mulVec]

private theorem symplectic_block_identity_1 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁ = γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁ ∧
      γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂ = γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂ ∧
      γ.toBlocks₁₁ᵀ * γ.toBlocks₂₂ - γ.toBlocks₂₁ᵀ * γ.toBlocks₁₂ = 1) ∧
    (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ = γ.toBlocks₁₂ * γ.toBlocks₁₁ᵀ ∧
      γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ = γ.toBlocks₂₂ * γ.toBlocks₂₁ᵀ ∧
      γ.toBlocks₁₁ * γ.toBlocks₂₂ᵀ - γ.toBlocks₁₂ * γ.toBlocks₂₁ᵀ = 1) := by
  have h₁ := hγ
  have h₂ := SymplecticGroup.transpose_mem hγ
  rw [← fromBlocks_toBlocks γ] at h₁ h₂
  rw [fromBlocks_transpose] at h₂
  rw [SymplecticGroup.fromBlocks_mem_iff] at h₁ h₂
  simp only [transpose_transpose] at h₂
  exact ⟨h₁, h₂⟩

private theorem symplectic_difference_identity {A B C D : Matrix (Fin g) (Fin g) ℂ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (σ τ : Matrix (Fin g) (Fin g) ℂ) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have e : (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) - (τ - σ) =
      σ * (Cᵀ * A - Aᵀ * C) * τ + σ * (1 - (Aᵀ * D - Cᵀ * B)) +
        (Dᵀ * A - Bᵀ * C - 1) * τ + (Dᵀ * B - Bᵀ * D) := by
    noncomm_ring
  rw [hAC, hAD, hDA, hBD] at e
  simpa [sub_eq_zero] using e

private theorem real_part_hermitian_form_eq_sum (Y : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℂ) :
    (star v ⬝ᵥ Y.map (fun t : ℝ => (t : ℂ)) *ᵥ v).re =
      (fun i => (v i).re) ⬝ᵥ Y *ᵥ (fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ Y *ᵥ (fun i => (v i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

private theorem hermitian_form_ne_zero {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {v : Fin g → ℂ} (wed_100 : v ≠ 0) : star v ⬝ᵥ Y.map (fun t : ℝ => (t : ℂ)) *ᵥ v ≠ 0 := by
  intro h
  have twisted_real_part_cosine_bound := real_part_hermitian_form_eq_sum Y v
  rw [h, Complex.zero_re] at twisted_real_part_cosine_bound
  have hx := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).re)
  have hy := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).im)
  simp only [star_trivial] at hx hy
  by_cases hxz : (fun i => (v i).re) = 0
  · have hyz : (fun i => (v i).im) ≠ 0 := by
      intro hyz
      apply wed_100
      funext i
      apply Complex.ext
      · simpa using congrFun hxz i
      · simpa using congrFun hyz i
    have := hY.dotProduct_mulVec_pos hyz
    simp only [star_trivial] at this
    linarith
  · have := hY.dotProduct_mulVec_pos hxz
    simp only [star_trivial] at this
    linarith

private theorem sub_conj_transpose_eq_im {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    τ - τᴴ = (2 * I) • (τ.map Complex.im).map (fun t : ℝ => (t : ℂ)) := by
  ext i j
  have hij : τ j i = τ i j := by
    simpa using congrFun (congrFun hτ i) j
  simp only [Matrix.sub_apply, conjTranspose_apply, hij, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  apply Complex.ext <;> simp; ring

private theorem conj_transpose_int_cast_1 (X : Matrix (Fin g) (Fin g) ℤ) :
    (X.map (Int.cast : ℤ → ℂ))ᴴ = (X.map (Int.cast : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private theorem det_period_matrix_action_ne_zero {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    (period_matrix_action γ τ).det ≠ 0 := by
  obtain ⟨⟨hAC, hBD, hAD⟩, -⟩ := symplectic_block_identity_1 hγ
  intro h
  obtain ⟨v, wed_100, h_loc_18077⟩ := exists_mulVec_eq_zero_iff.mpr h
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have h_loc_1535 : Aᵀ * C = Cᵀ * A := by
    simpa [A, C, map_int_cast_mul, transpose_map] using map_complex_cast_congr hAC
  have h_loc_2781 : Bᵀ * D = Dᵀ * B := by
    simpa [B, D, map_int_cast_mul, transpose_map] using map_complex_cast_congr hBD
  have h_loc_24158 : Aᵀ * D - Cᵀ * B = 1 := by
    simpa [A, B, C, D, map_int_cast_mul, transpose_map, Matrix.map_sub] using map_complex_cast_congr hAD
  have hQ : period_matrix_action γ τ = C * τ + D := rfl
  have h_loc_11784 : (C * τ + D)ᴴ = τᴴ * Cᵀ + Dᵀ := by
    rw [conjTranspose_add, conjTranspose_mul, conj_transpose_int_cast_1, conj_transpose_int_cast_1]
  have h_loc_14008 : (A * τ + B)ᴴ = τᴴ * Aᵀ + Bᵀ := by
    rw [conjTranspose_add, conjTranspose_mul, conj_transpose_int_cast_1, conj_transpose_int_cast_1]
  have key := symplectic_difference_identity h_loc_1535 h_loc_2781 h_loc_24158 τᴴ τ
  rw [← h_loc_11784, ← h_loc_14008] at key
  rw [hQ] at h_loc_18077
  have h0 : star v ⬝ᵥ (τ - τᴴ) *ᵥ v = 0 := by
    rw [← key, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, h_loc_18077, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, h_loc_18077, star_zero, zero_dotProduct]
  rw [sub_conj_transpose_eq_im hτ.1, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
  have h_ne_zero_373 : (2 * I : ℂ) ≠ 0 := by simp
  exact hermitian_form_ne_zero hτ.2 wed_100 ((mul_eq_zero.mp h0).resolve_left h_ne_zero_373)

private def theta_directional_term (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (v z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * a * (v ⬝ᵥ τ *ᵥ v)) - 2 * Real.pi * I * a * (v ⬝ᵥ z)

private def period_function_condition_2 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
    f (z + (complex_of_integer_vector m₁ + τ *ᵥ complex_of_integer_vector m₂)) =
      exp (theta_directional_term a τ (complex_of_integer_vector m₂) z) * f z

private theorem theta_transformation_iff (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) : theta_transformation_law_2 a τ f ↔ Differentiable ℂ f ∧ period_function_condition_2 a τ f := by
  have h0 : complex_of_integer_vector (0 : Fin g → ℤ) = 0 := by
    ext i
    simp [complex_of_integer_vector]
  refine ⟨fun ⟨hd, hf⟩ => ⟨hd, fun m₁ m₂ z => ?_⟩, fun ⟨hd, hf⟩ => ⟨hd, fun m z => ⟨?_, ?_⟩⟩⟩
  · rw [show z + (complex_of_integer_vector m₁ + τ *ᵥ complex_of_integer_vector m₂) = z + τ *ᵥ complex_of_integer_vector m₂ + complex_of_integer_vector m₁ by
      abel, (hf m₁ _).1, (hf m₂ z).2]
    rfl
  · simpa [h0, theta_directional_term] using hf m 0 z
  · simpa [h0, theta_directional_term] using hf 0 m z

private theorem period_action_lattice_transform {a : ℕ} {τ τ' M : Matrix (Fin g) (Fin g) ℂ}
    {ε : Fin g → ℂ} {q : (Fin g → ℂ) → ℂ} (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (hM : ∀ m₁ m₂ : Fin g → ℤ, M *ᵥ (complex_of_integer_vector m₁ + τ *ᵥ complex_of_integer_vector m₂) =
      complex_of_integer_vector (A *ᵥ m₁ - B *ᵥ m₂) + τ' *ᵥ complex_of_integer_vector (-(C *ᵥ m₁) + D *ᵥ m₂))
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      exp (a * q (z + (complex_of_integer_vector m₁ + τ *ᵥ complex_of_integer_vector m₂))) *
          exp (theta_directional_term a τ' (complex_of_integer_vector (-(C *ᵥ m₁) + D *ᵥ m₂)) (M *ᵥ z + ε)) =
        exp (theta_directional_term a τ (complex_of_integer_vector m₂) z) * exp (a * q z))
    (hsurj : ∀ n₁ n₂ : Fin g → ℤ, ∃ m₁ m₂ : Fin g → ℤ,
      A *ᵥ m₁ - B *ᵥ m₂ = n₁ ∧ -(C *ᵥ m₁) + D *ᵥ m₂ = n₂)
    (hinv : ∀ w, ∃ z, M *ᵥ z + ε = w) (f : (Fin g → ℂ) → ℂ) :
    period_function_condition_2 a τ' f ↔ period_function_condition_2 a τ (fun z => exp (a * q z) * f (M *ᵥ z + ε)) := by
  have hshift : ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      M *ᵥ (z + (complex_of_integer_vector m₁ + τ *ᵥ complex_of_integer_vector m₂)) + ε = M *ᵥ z + ε +
        (complex_of_integer_vector (A *ᵥ m₁ - B *ᵥ m₂) + τ' *ᵥ complex_of_integer_vector (-(C *ᵥ m₁) + D *ᵥ m₂)) := by
    intro m₁ m₂ z
    rw [mulVec_add, hM]
    abel
  constructor
  · intro hf m₁ m₂ z
    simp only
    rw [hshift, hf, ← mul_assoc, parabolic_lie_automorphism_exp_of_nilpotent_ad, mul_assoc]
  · intro hF n₁ n₂ w
    obtain ⟨m₁, m₂, rfl, rfl⟩ := hsurj n₁ n₂
    obtain ⟨z, rfl⟩ := hinv w
    have h := hF m₁ m₂ z
    simp only at h
    rw [hshift, ← mul_assoc, ← parabolic_lie_automorphism_exp_of_nilpotent_ad, mul_assoc] at h
    exact mul_left_cancel₀ (exp_ne_zero _) h

private theorem symmetric_dot_product_comm {R : Type*} [CommRing R] (X : Matrix (Fin g) (Fin g) R)
    (x y : Fin g → R) : x ⬝ᵥ X *ᵥ y = y ⬝ᵥ Xᵀ *ᵥ x := by
  rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm]

private theorem quadratic_form_mod_two_1 {X : Matrix (Fin g) (Fin g) ℤ} (hX : Xᵀ = X)
    (m : Fin g → ℤ) : ∃ k : ℤ, m ⬝ᵥ X *ᵥ m - (fun i => X i i) ⬝ᵥ m = 2 * k := by
  set U : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => if i < j then X i j else 0
  have hsymm : ∀ i j, X j i = X i j := fun i j => by
    simpa using congrFun (congrFun hX i) j
  have h_loc_6992 : X = U + Uᵀ + diagonal (fun i => X i i) := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [U, h, not_lt_of_gt h, h.ne]
    · simp [U]
    · simp [U, h, not_lt_of_gt h, h.ne', hsymm]
  have hUT : m ⬝ᵥ Uᵀ *ᵥ m = m ⬝ᵥ U *ᵥ m := by
    rw [symmetric_dot_product_comm, transpose_transpose]
  have hXm : m ⬝ᵥ X *ᵥ m = 2 * (m ⬝ᵥ U *ᵥ m) + m ⬝ᵥ diagonal (fun i => X i i) *ᵥ m := by
    conv_lhs => rw [h_loc_6992]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hUT]
    ring
  have h_loc_7251 : ∀ i, ∃ r : ℤ, m i * (m i - 1) = r + r := fun i => Int.even_mul_pred_self (m i)
  choose r hr using h_loc_7251
  have hd : m ⬝ᵥ diagonal (fun i => X i i) *ᵥ m - (fun i => X i i) ⬝ᵥ m =
      2 * ∑ i, X i i * r i := by
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination X i i * hr i
  exact ⟨m ⬝ᵥ U *ᵥ m + ∑ i, X i i * r i, by rw [hXm]; linear_combination hd⟩

private theorem symplectic_diagonal_pairing_identity {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (m₁ m₂ : Fin g → ℤ) : ∃ k : ℤ,
      (fun i => (Aᵀ * C) i i) ⬝ᵥ m₁ - (fun i => (Bᵀ * D) i i) ⬝ᵥ m₂ - m₁ ⬝ᵥ m₂ +
        (A *ᵥ m₁ - B *ᵥ m₂) ⬝ᵥ (-(C *ᵥ m₁) + D *ᵥ m₂) = 2 * k := by
  obtain ⟨k₁, hk₁⟩ := quadratic_form_mod_two_1 (X := Aᵀ * C)
    (by rw [transpose_mul, transpose_transpose, hAC]) m₁
  obtain ⟨k₂, hk₂⟩ := quadratic_form_mod_two_1 (X := Bᵀ * D)
    (by rw [transpose_mul, transpose_transpose, hBD]) m₂
  have hswap : m₂ ⬝ᵥ (Bᵀ * C) *ᵥ m₁ = m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂ := by
    rw [symmetric_dot_product_comm, transpose_mul, transpose_transpose]
  have h_loc_18081 : m₁ ⬝ᵥ (Aᵀ * D) *ᵥ m₂ = m₁ ⬝ᵥ m₂ + m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂ := by
    rw [show Aᵀ * D = 1 + Cᵀ * B by rw [← hAD]; abel, add_mulVec, one_mulVec, dotProduct_add]
  refine ⟨-k₁ - k₂ - (fun i => (Bᵀ * D) i i) ⬝ᵥ m₂ + m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂, ?_⟩
  simp only [sub_dotProduct, dotProduct_add, dotProduct_neg, dot_product_mul_vec_transpose]
  linear_combination -hk₁ + h_loc_18081 + hswap - hk₂

private def theta_phase_3 (S : Matrix (Fin g) (Fin g) ℂ) (e d z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * ((z + e) ⬝ᵥ S *ᵥ (z + e))) + Real.pi * I * (d ⬝ᵥ z)

private theorem period_lattice_coordinate_identity {τ τ' S degree_filtration_ideal : Matrix (Fin g) (Fin g) ℂ} (a : ℕ)
    {e d₁ d₂ m₁ m₂ n₁ n₂ : Fin g → ℂ} (z : Fin g → ℂ) (hτ : τᵀ = τ) (hS : Sᵀ = S)
    (h_loc_7240 : S *ᵥ (m₁ + τ *ᵥ m₂) = m₂ - degree_filtration_ideal *ᵥ n₂)
    (h_loc_3483 : degree_filtration_idealᵀ *ᵥ (m₁ + τ *ᵥ m₂) = n₁ + τ' *ᵥ n₂)
    (he : e = (1 / 2 : ℂ) • (τ *ᵥ d₁ + d₂)) :
    a * theta_phase_3 S e d₁ (z + (m₁ + τ *ᵥ m₂)) +
        theta_directional_term a τ' n₂ (degree_filtration_idealᵀ *ᵥ (z + e)) =
      theta_directional_term a τ m₂ z + a * theta_phase_3 S e d₁ z +
        Real.pi * I * a * (d₁ ⬝ᵥ m₁ - d₂ ⬝ᵥ m₂ - m₁ ⬝ᵥ m₂ + n₁ ⬝ᵥ n₂) := by
  set lam := m₁ + τ *ᵥ m₂ with homogeneous_pred
  set u := z + e with hu
  set M := degree_filtration_idealᵀ with hM
  have hQi : ∀ x y, x ⬝ᵥ degree_filtration_ideal *ᵥ y = (M *ᵥ x) ⬝ᵥ y := by
    intro x y
    rw [dotProduct_mulVec, hM, mulVec_transpose]
  have h_mem_2445 : ∀ x y, x ⬝ᵥ S *ᵥ y = y ⬝ᵥ S *ᵥ x := by
    intro x y
    rw [symmetric_dot_product_comm, hS]
  have h2 : (z + lam + e) ⬝ᵥ S *ᵥ (z + lam + e) =
      u ⬝ᵥ S *ᵥ u + u ⬝ᵥ S *ᵥ lam + lam ⬝ᵥ S *ᵥ u + lam ⬝ᵥ S *ᵥ lam := by
    rw [show z + lam + e = u + lam by rw [hu]; abel]
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    ring
  have finite_prime_condition_of_max_valuation_diff : lam ⬝ᵥ S *ᵥ u = u ⬝ᵥ S *ᵥ lam := h_mem_2445 _ _
  have spe_100 : u ⬝ᵥ S *ᵥ lam = u ⬝ᵥ m₂ - (M *ᵥ u) ⬝ᵥ n₂ := by
    rw [h_loc_7240, dotProduct_sub, hQi]
  have integral_polynomial_hypothesis_of_aux_conditions : lam ⬝ᵥ S *ᵥ lam = lam ⬝ᵥ m₂ - (n₁ + τ' *ᵥ n₂) ⬝ᵥ n₂ := by
    rw [h_loc_7240, dotProduct_sub, hQi, h_loc_3483]
  have eval_zero_combination_eq_sq : lam ⬝ᵥ m₂ = m₁ ⬝ᵥ m₂ + (τ *ᵥ m₂) ⬝ᵥ m₂ := by
    rw [homogeneous_pred, add_dotProduct]
  have h_loc_14860 : (n₁ + τ' *ᵥ n₂) ⬝ᵥ n₂ = n₁ ⬝ᵥ n₂ + (τ' *ᵥ n₂) ⬝ᵥ n₂ := add_dotProduct _ _ _
  have differential_control_of_integrality : (τ' *ᵥ n₂) ⬝ᵥ n₂ = n₂ ⬝ᵥ τ' *ᵥ n₂ := dotProduct_comm _ _
  have field_condition_of_matrix_valuation : (τ *ᵥ m₂) ⬝ᵥ m₂ = m₂ ⬝ᵥ τ *ᵥ m₂ := dotProduct_comm _ _
  have h_loc_23571 : (M *ᵥ u) ⬝ᵥ n₂ = n₂ ⬝ᵥ M *ᵥ u := dotProduct_comm _ _
  have h_loc_12645 : d₁ ⬝ᵥ (z + lam) = d₁ ⬝ᵥ z + d₁ ⬝ᵥ m₁ + d₁ ⬝ᵥ τ *ᵥ m₂ := by
    rw [homogeneous_pred, dotProduct_add, dotProduct_add]
    ring
  have frame_sub_ne_zero : u ⬝ᵥ m₂ = z ⬝ᵥ m₂ + e ⬝ᵥ m₂ := add_dotProduct _ _ _
  have h_loc_23233 : m₂ ⬝ᵥ z = z ⬝ᵥ m₂ := dotProduct_comm _ _
  have h_loc_8636 : e ⬝ᵥ m₂ = (1 / 2 : ℂ) * ((τ *ᵥ d₁) ⬝ᵥ m₂ + d₂ ⬝ᵥ m₂) := by
    rw [he, smul_dotProduct, add_dotProduct, smul_eq_mul]
  have h_loc_20796 : (τ *ᵥ d₁) ⬝ᵥ m₂ = d₁ ⬝ᵥ τ *ᵥ m₂ := by
    rw [dotProduct_comm, symmetric_dot_product_comm, hτ]
  unfold theta_phase_3 theta_directional_term
  set c : ℂ := Real.pi * I * a with hc
  linear_combination (-c) * h2 + (-c) * finite_prime_condition_of_max_valuation_diff + (-2 * c) * spe_100 + (-c) * integral_polynomial_hypothesis_of_aux_conditions + (-c) * eval_zero_combination_eq_sq + c * h_loc_14860 +
    c * differential_control_of_integrality + (-c) * field_condition_of_matrix_valuation + (2 * c) * h_loc_23571 + c * h_loc_12645 + (-2 * c) * frame_sub_ne_zero + (2 * c) * h_loc_23233 +
    (-2 * c) * h_loc_8636 + (-c) * h_loc_20796

theorem theta_transformation_law_iff_siegel_transform : theta_transformation_law_iff_siegel_transform_1 := by
  intro g γ hγ τ hτ
  obtain ⟨⟨h_arg_5292, h_arg_11336, h_arg_10828⟩, ⟨hAB₀, h_arg_2384, h_arg_13543⟩⟩ := symplectic_block_identity_1 hγ
  set A₀ := γ.toBlocks₁₁ with hA₀
  set B₀ := γ.toBlocks₁₂ with hB₀
  set C₀ := γ.toBlocks₂₁ with hC₀
  set D₀ := γ.toBlocks₂₂ with h_loc_8654
  set A := A₀.map (Int.cast : ℤ → ℂ) with hA
  set B := B₀.map (Int.cast : ℤ → ℂ) with hB
  set C := C₀.map (Int.cast : ℤ → ℂ) with hC
  set D := D₀.map (Int.cast : ℤ → ℂ) with hD
  have hAC : Aᵀ * C = Cᵀ * A := by
    simpa [A, C, map_int_cast_mul, transpose_map] using map_complex_cast_congr h_arg_5292
  have hBD : Bᵀ * D = Dᵀ * B := by
    simpa [B, D, map_int_cast_mul, transpose_map] using map_complex_cast_congr h_arg_11336
  have hAD : Aᵀ * D - Cᵀ * B = 1 := by
    simpa [A, B, C, D, map_int_cast_mul, transpose_map, Matrix.map_sub] using map_complex_cast_congr h_arg_10828
  have hCD : C * Dᵀ = D * Cᵀ := by
    simpa [C, D, map_int_cast_mul, transpose_map] using map_complex_cast_congr h_arg_2384
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have h_mem_2368 : τᵀ = τ := hτ.1
  set Q := period_matrix_action γ τ with hQ
  have h_loc_22225 : Q = C * τ + D := rfl
  have h_loc_21966 : Qᵀ = τ * Cᵀ + Dᵀ := by rw [h_loc_22225, transpose_add, transpose_mul, h_mem_2368]
  have h_le_7061 : (siegel_matrix_transform γ τ)ᵀ = τ * Aᵀ + Bᵀ := by
    rw [show siegel_matrix_transform γ τ = A * τ + B from rfl, transpose_add, transpose_mul, h_mem_2368]
  have dif_105 : IsUnit Q.det := isUnit_iff_ne_zero.mpr (det_period_matrix_action_ne_zero hγ hτ)
  have h_loc_9154 : Q⁻¹ * Q = 1 := nonsing_inv_mul Q dif_105
  have h_loc_12743 : Q * Q⁻¹ = 1 := mul_nonsing_inv Q dif_105
  set M := (Q⁻¹)ᵀ with hM
  have h_loc_2104 : M * Qᵀ = 1 := by rw [hM, ← transpose_mul, h_loc_12743, transpose_one]
  have h_le_1633 : Qᵀ * M = 1 := by rw [hM, ← transpose_mul, h_loc_9154, transpose_one]
  set S := Q⁻¹ * C with hS
  have h_ne_zero_107 : C * Qᵀ = Q * Cᵀ := by
    rw [h_loc_21966, h_loc_22225, Matrix.mul_add, Matrix.add_mul, hCD, Matrix.mul_assoc]
  have h_mem_2445 : Sᵀ = S := by
    rw [hS, transpose_mul]
    calc Cᵀ * (Q⁻¹)ᵀ = Q⁻¹ * (Q * Cᵀ) * (Q⁻¹)ᵀ := by
          rw [← Matrix.mul_assoc Q⁻¹ Q, h_loc_9154, Matrix.one_mul]
      _ = Q⁻¹ * (C * (Qᵀ * (Q⁻¹)ᵀ)) := by rw [← h_ne_zero_107]; simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * C := by rw [← hM, h_le_1633, Matrix.mul_one]
  have hsym : Qᵀ * siegel_matrix_transform γ τ = (siegel_matrix_transform γ τ)ᵀ * Q := by
    have h := symplectic_difference_identity hAC hBD hAD τ τ
    rw [sub_self, ← h_loc_21966, ← h_le_7061, sub_eq_zero] at h
    exact h
  have h_loc_15087 : Qᵀ * siegel_transform γ τ = (siegel_matrix_transform γ τ)ᵀ := by
    rw [show siegel_transform γ τ = siegel_matrix_transform γ τ * Q⁻¹ from rfl, ← Matrix.mul_assoc,
      hsym, Matrix.mul_assoc, h_loc_12743, Matrix.mul_one]
  have hI₁ : Qᵀ * A - (siegel_matrix_transform γ τ)ᵀ * C = 1 := by
    have e : (τ * Cᵀ + Dᵀ) * A - (τ * Aᵀ + Bᵀ) * C - 1 =
        τ * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C - 1) := by noncomm_ring
    rw [hAC, hDA, sub_self, sub_self, Matrix.mul_zero, zero_add, ← h_loc_21966, ← h_le_7061] at e
    exact sub_eq_zero.mp e
  have hI₂ : (siegel_matrix_transform γ τ)ᵀ * D - Qᵀ * B = τ := by
    have e : (τ * Aᵀ + Bᵀ) * D - (τ * Cᵀ + Dᵀ) * B - τ =
        τ * (Aᵀ * D - Cᵀ * B - 1) + (Bᵀ * D - Dᵀ * B) := by noncomm_ring
    rw [hAD, hBD, sub_self, sub_self, Matrix.mul_zero, add_zero, ← h_loc_21966, ← h_le_7061] at e
    exact sub_eq_zero.mp e
  have h_loc_3002 : ∀ m₁ m₂ : Fin g → ℤ, M *ᵥ (complex_of_integer_vector m₁ + τ *ᵥ complex_of_integer_vector m₂) =
      complex_of_integer_vector (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) +
        siegel_transform γ τ *ᵥ complex_of_integer_vector (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
    intro m₁ m₂
    have key : Qᵀ *ᵥ (complex_of_integer_vector (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) +
        siegel_transform γ τ *ᵥ complex_of_integer_vector (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂)) =
        complex_of_integer_vector m₁ + τ *ᵥ complex_of_integer_vector m₂ := by
      rw [mulVec_add, mulVec_mulVec, h_loc_15087, complex_of_integer_vector_sub, complex_of_integer_vector_add, complex_of_integer_vector_neg,
        complex_of_mul_vec, complex_of_mul_vec, complex_of_mul_vec, complex_of_mul_vec]
      calc _ = ((Qᵀ * A) *ᵥ complex_of_integer_vector m₁ - ((siegel_matrix_transform γ τ)ᵀ * C) *ᵥ complex_of_integer_vector m₁) +
            (((siegel_matrix_transform γ τ)ᵀ * D) *ᵥ complex_of_integer_vector m₂ - (Qᵀ * B) *ᵥ complex_of_integer_vector m₂) := by
            simp only [mulVec_add, mulVec_sub, mulVec_neg, mulVec_mulVec]
            abel
        _ = complex_of_integer_vector m₁ + τ *ᵥ complex_of_integer_vector m₂ := by
            rw [← sub_mulVec, ← sub_mulVec, hI₁, hI₂, one_mulVec]
    rw [← key, mulVec_mulVec, h_loc_2104, one_mulVec]
  have hsurj : ∀ n₁ n₂ : Fin g → ℤ, ∃ m₁ m₂ : Fin g → ℤ,
      A₀ *ᵥ m₁ - B₀ *ᵥ m₂ = n₁ ∧ -(C₀ *ᵥ m₁) + D₀ *ᵥ m₂ = n₂ := by
    intro n₁ n₂
    have h_loc_21218 : D₀ * A₀ᵀ - C₀ * B₀ᵀ = 1 := by
      simpa [transpose_sub, transpose_mul] using congrArg transpose h_arg_13543
    refine ⟨D₀ᵀ *ᵥ n₁ + B₀ᵀ *ᵥ n₂, C₀ᵀ *ᵥ n₁ + A₀ᵀ *ᵥ n₂, ?_, ?_⟩
    · calc _ = (A₀ * D₀ᵀ - B₀ * C₀ᵀ) *ᵥ n₁ + (A₀ * B₀ᵀ - B₀ * A₀ᵀ) *ᵥ n₂ := by
            simp only [mulVec_add, sub_mulVec, mulVec_mulVec]
            abel
        _ = n₁ := by rw [h_arg_13543, hAB₀, sub_self, zero_mulVec, one_mulVec, add_zero]
    · calc _ = (D₀ * C₀ᵀ - C₀ * D₀ᵀ) *ᵥ n₁ + (D₀ * A₀ᵀ - C₀ * B₀ᵀ) *ᵥ n₂ := by
            simp only [mulVec_add, sub_mulVec, mulVec_mulVec]
            abel
        _ = n₂ := by rw [h_arg_2384, sub_self, zero_mulVec, h_loc_21218, one_mulVec, zero_add]
  set d₁ : Fin g → ℤ := fun i => (A₀ᵀ * C₀) i i with hd₁
  set d₂ : Fin g → ℤ := fun i => (B₀ᵀ * D₀) i i with hd₂
  set e : Fin g → ℂ := (1 / 2 : ℂ) • (τ *ᵥ complex_of_integer_vector d₁ + complex_of_integer_vector d₂) with he
  set q := theta_phase_3 S e (complex_of_integer_vector d₁) with hq
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ (a : ℕ) (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      exp (a * q (z + (complex_of_integer_vector m₁ + τ *ᵥ complex_of_integer_vector m₂))) *
          exp (theta_directional_term a (siegel_transform γ τ)
            (complex_of_integer_vector (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂)) (M *ᵥ z + M *ᵥ e)) =
        exp (theta_directional_term a τ (complex_of_integer_vector m₂) z) * exp (a * q z) := by
    intro a m₁ m₂ z
    have h_le_1259 : C *ᵥ (complex_of_integer_vector m₁ + τ *ᵥ complex_of_integer_vector m₂) =
        Q *ᵥ complex_of_integer_vector m₂ - complex_of_integer_vector (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
      rw [complex_of_integer_vector_add, complex_of_integer_vector_neg, complex_of_mul_vec, complex_of_mul_vec, h_loc_22225]
      simp only [mulVec_add, add_mulVec, ← mulVec_mulVec]
      abel
    have h_loc_7240 : S *ᵥ (complex_of_integer_vector m₁ + τ *ᵥ complex_of_integer_vector m₂) =
        complex_of_integer_vector m₂ - Q⁻¹ *ᵥ complex_of_integer_vector (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
      rw [hS, ← mulVec_mulVec, h_le_1259, mulVec_sub, mulVec_mulVec, h_loc_9154, one_mulVec]
    have local_valuation_transfer_of_variable_family := period_lattice_coordinate_identity a z h_mem_2368 h_mem_2445 h_loc_7240 (h_loc_3002 m₁ m₂) he
    obtain ⟨k, hk⟩ := symplectic_diagonal_pairing_identity h_arg_5292 h_arg_11336 h_arg_10828 m₁ m₂
    have h_cont_126 : complex_of_integer_vector d₁ ⬝ᵥ complex_of_integer_vector m₁ - complex_of_integer_vector d₂ ⬝ᵥ complex_of_integer_vector m₂ -
        complex_of_integer_vector m₁ ⬝ᵥ complex_of_integer_vector m₂ + complex_of_integer_vector (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) ⬝ᵥ
          complex_of_integer_vector (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) = 2 * (k : ℂ) := by
      simp only [complex_of_integer_vector_dot_product]
      exact_mod_cast hk
    rw [h_cont_126, mulVec_add] at local_valuation_transfer_of_variable_family
    rw [← Complex.exp_add, ← Complex.exp_add, local_valuation_transfer_of_variable_family, Complex.exp_add _ (Real.pi * I * a * _),
      show (Real.pi * I * a * (2 * (k : ℂ)) : ℂ) = ((a * k : ℤ) : ℂ) * (2 * Real.pi * I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hinv : ∀ w, ∃ z, M *ᵥ z + M *ᵥ e = w := fun w =>
    ⟨Qᵀ *ᵥ w - e, by rw [mulVec_sub, sub_add_cancel, mulVec_mulVec, h_loc_2104, one_mulVec]⟩
  have h_loc_3709 : Differentiable ℂ q := by
    rw [hq]
    unfold theta_phase_3
    simp only [dotProduct, mulVec]
    fun_prop
  have coefficient_linear_map_3 : ∀ X : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ (fun z : Fin g → ℂ => X *ᵥ z) :=
    fun X => (LinearMap.toContinuousLinearMap (Matrix.mulVecLin X)).differentiable
  refine ⟨M, M *ᵥ e, q, ?_, fun a _ f => ?_⟩
  · rw [hM, det_transpose]
    exact isUnit_nonsing_inv_det Q dif_105
  rw [theta_transformation_iff, theta_transformation_iff,
    period_action_lattice_transform A₀ B₀ C₀ D₀ h_loc_3002 (parabolic_lie_automorphism_exp_of_nilpotent_ad a) hsurj hinv f]
  refine and_congr_left' ⟨fun hf => ?_, fun hF => ?_⟩
  · exact ((h_loc_3709.const_mul (a : ℂ)).cexp).mul (hf.comp ((coefficient_linear_map_3 M).add_const _))
  · have hf : f = fun w => exp (-(a * q (Qᵀ *ᵥ w - e))) *
        (exp (a * q (Qᵀ *ᵥ w - e)) * f (M *ᵥ (Qᵀ *ᵥ w - e) + M *ᵥ e)) := by
      funext w
      rw [mulVec_sub, sub_add_cancel, mulVec_mulVec, h_loc_2104, one_mulVec, ← mul_assoc,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [hf]
    have hz : Differentiable ℂ (fun w : Fin g → ℂ => Qᵀ *ᵥ w - e) := (coefficient_linear_map_3 _).sub_const _
    exact ((h_loc_3709.comp hz).const_mul (a : ℂ)).neg.cexp.mul (hF.comp hz)

end w_arith.AbelianHeights_1
