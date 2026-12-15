module
public import P.PolynomialRelationCondition_M49949
public import P.ComplexOfMulVec_M65156
public import P.ResidueRepresentativeApply_M93297

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g M : ℕ}

private lemma eq_exp_neg_mul {a b X : ℂ} (h : a = exp X * b) : b = exp (-X) * a := by
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private theorem theta_phase_transformation {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hN : N.IsSymm) (d₁ d₂ : Fin g → ℂ) (s : ℂ)
    (hs : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) * theta_phase_2 τ' d₁ d₂ (P *ᵥ w) =
      s * theta_phase_2 τ 0 0 w)
    (m₁ m₂ x y z : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    theta_phase_2 τ' (x + d₁) (y + d₂) (P *ᵥ z) =
      s * exp (2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂)) *
        exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * theta_phase_2 τ m₁ m₂ z := by
  obtain ⟨v, wed_100⟩ : ∃ v, v = τ *ᵥ m₁ + m₂ := ⟨_, rfl⟩
  rw [← wed_100] at hx hy
  have hw : P *ᵥ (z + v) + τ' *ᵥ d₁ + d₂ = P *ᵥ z + τ' *ᵥ (x + d₁) + (y + d₂) := by
    rw [mulVec_add, ← hx, mulVec_add]; abel
  have bounded_specialize_integer_variables : z + τ *ᵥ m₁ + m₂ = z + v := by rw [wed_100]; abel
  have shifted_commutator_sandwich_eq_zero := theta_phase_translate hτ' (x + d₁) (y + d₂) (P *ᵥ z)
  have mul_106 := theta_phase_translate hτ' d₁ d₂ (P *ᵥ (z + v))
  have scaled_product_le_scaled_sq := theta_phase_translate hτ m₁ m₂ z
  rw [hw] at mul_106
  rw [bounded_specialize_integer_variables] at scaled_product_le_scaled_sq
  have e2 := eq_exp_neg_mul mul_106
  have finite_prime_condition_of_max_valuation_diff := eq_exp_neg_mul scaled_product_le_scaled_sq
  have spe_100 : theta_phase_2 τ' d₁ d₂ (P *ᵥ (z + v)) =
      exp (Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v))) * (s * theta_phase_2 τ 0 0 (z + v)) := by
    rw [← hs, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [shifted_commutator_sandwich_eq_zero, e2, spe_100, finite_prime_condition_of_max_valuation_diff]
  have hP : ∀ u, x ⬝ᵥ P *ᵥ u = m₁ ⬝ᵥ u - u ⬝ᵥ N *ᵥ v := by
    intro u
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ v) u]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ v - x ⬝ᵥ y := by
    have := congrArg (x ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination this
  have DominatesAckermann : d₁ ⬝ᵥ P *ᵥ v = d₁ ⬝ᵥ τ' *ᵥ x + d₁ ⬝ᵥ y := by
    have := congrArg (d₁ ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination -this
  have paired_coordinate_locus_1 : x ⬝ᵥ P *ᵥ v = m₁ ⬝ᵥ v - v ⬝ᵥ N *ᵥ v := hP v
  have TypeARootRelations : x ⬝ᵥ P *ᵥ z = m₁ ⬝ᵥ z - z ⬝ᵥ N *ᵥ v := hP z
  have binary_relation_polynomials : x ⬝ᵥ τ' *ᵥ d₁ = d₁ ⬝ᵥ τ' *ᵥ x := dot_mul_vec_comm_of_symm hτ' _ _
  have LieComparisonWitness : v ⬝ᵥ N *ᵥ z = z ⬝ᵥ N *ᵥ v := dot_mul_vec_comm_of_symm hN _ _
  have obs_100 : m₁ ⬝ᵥ v = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by rw [wed_100, dotProduct_add]
  have key : Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂))) =
      2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂) +
        Real.pi * I * (z ⬝ᵥ N *ᵥ z) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (-2 * Real.pi * I) * DominatesAckermann + (Real.pi * I) * binary_relation_polynomials + (Real.pi * I) * S1 +
      (Real.pi * I) * paired_coordinate_locus_1 + (2 * Real.pi * I) * TypeARootRelations + (Real.pi * I) * LieComparisonWitness + (Real.pi * I) * obs_100
  calc _ = s * exp (Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂)))) *
        theta_phase_2 τ m₁ m₂ z := by
          simp only [Complex.exp_add]; ring
    _ = _ := by rw [key, Complex.exp_add]; ring

private lemma cast_matrix_mul_vec_div_1 (X : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ grid_point M a =
      fun j => ((X *ᵥ fun i => ((a i : ℕ) : ℤ)) j : ℂ) / M := by
  ext j
  simp only [mulVec, dotProduct, grid_point, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem transformed_grid_point_eq (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hM : 0 < M)
    (h2 : 2 ∣ M) (c : Der_100 g M) :
    ∃ k l : Fin g → ℤ,
      grid_point M (transform_rank_conditions γ hM c).1 + complex_of_integer_vector k =
          γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) *ᵥ grid_point M c.1 -
            γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) *ᵥ grid_point M c.2 +
            (fun j => ((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j : ℂ) / 2) ∧
      grid_point M (transform_rank_conditions γ hM c).2 + complex_of_integer_vector l =
          γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) *ᵥ grid_point M c.2 -
            γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) *ᵥ grid_point M c.1 +
            (fun j => ((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j : ℂ) / 2) := by
  obtain ⟨t, rfl⟩ := h2
  have ht : 2 * t / 2 = t := by omega
  set V := integral_block_transform γ *ᵥ integral_characteristic_vector c +
    ((2 * t / 2 : ℕ) : ℤ) • matrix_characteristic γ with hV
  have hres := residue_representative_apply_1 hM V
  have h_loc_10337 : ((2 * t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun j => V (Sum.inl j) / (2 * t : ℕ), fun j => V (Sum.inr j) / (2 * t : ℕ), ?_, ?_⟩
  · ext j
    have h1 : (((transform_rank_conditions γ hM c).1 j : ℕ) : ℤ) = V (Sum.inl j) % (2 * t : ℕ) :=
      congrFun hres (Sum.inl j)
    have h2' : V (Sum.inl j) = (γ.toBlocks₂₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j -
        (γ.toBlocks₂₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j + (t : ℤ) * (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j := by
      simp only [hV, ht, integral_block_transform, integral_characteristic_vector, matrix_characteristic,
        fromBlocks_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, neg_mulVec]
      simp [Function.comp_def, sub_eq_add_neg]
    have height_ratio_le := Int.emod_add_mul_ediv (V (Sum.inl j)) (2 * t : ℕ)
    rw [← h1, h2'] at height_ratio_le
    have hc := congrArg (fun s : ℤ => (s : ℂ)) height_ratio_le
    have exc_101 : (t : ℂ) ≠ 0 := by
      have : t ≠ 0 := by omega
      exact_mod_cast this
    simp only [Pi.add_apply, Pi.sub_apply, cast_matrix_mul_vec_div_1, grid_point, complex_of_integer_vector]
    rw [h2']
    push_cast at hc ⊢
    field_simp
    linear_combination hc
  · ext j
    have h1 : (((transform_rank_conditions γ hM c).2 j : ℕ) : ℤ) = V (Sum.inr j) % (2 * t : ℕ) :=
      congrFun hres (Sum.inr j)
    have h2' : V (Sum.inr j) = (γ.toBlocks₁₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j -
        (γ.toBlocks₁₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j + (t : ℤ) * (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j := by
      simp only [hV, ht, integral_block_transform, integral_characteristic_vector, matrix_characteristic,
        fromBlocks_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inr, neg_mulVec]
      simp [Function.comp_def, sub_eq_add_neg]
      ring
    have height_ratio_le := Int.emod_add_mul_ediv (V (Sum.inr j)) (2 * t : ℕ)
    rw [← h1, h2'] at height_ratio_le
    have hc := congrArg (fun s : ℤ => (s : ℂ)) height_ratio_le
    have exc_101 : (t : ℂ) ≠ 0 := by
      have : t ≠ 0 := by omega
      exact_mod_cast this
    simp only [Pi.add_apply, Pi.sub_apply, cast_matrix_mul_vec_div_1, grid_point, complex_of_integer_vector]
    rw [h2']
    push_cast at hc ⊢
    field_simp
    linear_combination hc

private theorem theta_phase_expansion (hM : 0 < M) (X Y a b e r l : Fin g → ℤ) :
    exp (2 * Real.pi * I *
      ((fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (Y j : ℂ) / M) / 2 -
        (fun j => (a j : ℂ) / M) ⬝ᵥ (fun j => (b j : ℂ) / M) / 2 +
        (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (e j : ℂ) / 2) -
        (fun j => (r j : ℂ) / M) ⬝ᵥ complex_of_integer_vector l)) ^ (8 * M ^ 2) = 1 := by
  have h_loc_10337 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hXY : (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (Y j : ℂ) / M) =
      ((∑ j, X j * Y j : ℤ) : ℂ) / M ^ 2 := by
    simp only [dotProduct]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have hab : (fun j => (a j : ℂ) / M) ⬝ᵥ (fun j => (b j : ℂ) / M) =
      ((∑ j, a j * b j : ℤ) : ℂ) / M ^ 2 := by
    simp only [dotProduct]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have hXe : (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (e j : ℂ) / 2) =
      ((∑ j, X j * e j : ℤ) : ℂ) / (2 * M) := by
    simp only [dotProduct]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have h_loc_14562 : (fun j => (r j : ℂ) / M) ⬝ᵥ complex_of_integer_vector l = ((∑ j, r j * l j : ℤ) : ℂ) / M := by
    simp only [dotProduct, complex_of_integer_vector]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [hXY, hab, hXe, h_loc_14562, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨4 * (∑ j, X j * Y j) - 4 * (∑ j, a j * b j) + 4 * M * (∑ j, X j * e j) -
    8 * M * (∑ j, r j * l j), ?_⟩
  push_cast
  field_simp
  ring


private lemma grid_point_eq_inv_smul (a : Fin g → Fin M) :
    grid_point M a = fun j => ((((a j : ℕ) : ℤ)) : ℂ) / M := by
  ext j; simp [grid_point]

theorem matrix_polynomial_theorem : polynomial_action_condition := by
  intro hact hmem hlo_136 hnz g M hM γ hγ
  rcases Nat.eq_zero_or_pos M with rfl | h_lt_1269
  · refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_pow _, fun T hT => by simpa using hT,
      fun τ hτ => ⟨1, 1, 0, one_ne_zero, by simp, fun z c => ?_⟩⟩
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have h : siegel_transform γ τ = τ := Subsingleton.elim _ _
      simp [h]
    · exact (c.1 ⟨0, hg⟩).elim0
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) with hA
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) with hB
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) with hC
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) with hD
  set d₁ : Fin g → ℂ := fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₁
  set d₂ : Fin g → ℂ := fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₂
  choose k l exists_compatible_local_transform using fun c => transformed_grid_point_eq γ h_lt_1269 hM c
  simp only [← hA, ← hB, ← hC, ← hD, ← hd₁, ← hd₂] at exists_compatible_local_transform
  let π := symplectic_rank_equiv hγ h_lt_1269
  let K : Der_100 g M → ℂ := fun c =>
    (D *ᵥ grid_point M c.1 - C *ᵥ grid_point M c.2) ⬝ᵥ
        (A *ᵥ grid_point M c.2 - B *ᵥ grid_point M c.1) / 2 -
      grid_point M c.1 ⬝ᵥ grid_point M c.2 / 2 +
      (D *ᵥ grid_point M c.1 - C *ᵥ grid_point M c.2) ⬝ᵥ d₂
  refine ⟨π, fun c => exp (2 * Real.pi * I * (K c - grid_point M (π c).1 ⬝ᵥ complex_of_integer_vector (l c))),
    fun c => ?_, fun T hT => admissible_rank_indices_map hγ h_lt_1269 hM T hT, fun τ hτ => ?_⟩
  ·
    have hX : D *ᵥ grid_point M c.1 - C *ᵥ grid_point M c.2 = fun j =>
        (((γ.toBlocks₂₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) - γ.toBlocks₂₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j : ℂ) / M := by
      rw [hD, hC, cast_matrix_mul_vec_div_1, cast_matrix_mul_vec_div_1]
      ext j; simp only [Pi.sub_apply]; push_cast; ring
    have hY : A *ᵥ grid_point M c.2 - B *ᵥ grid_point M c.1 = fun j =>
        (((γ.toBlocks₁₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) - γ.toBlocks₁₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j : ℂ) / M := by
      rw [hA, hB, cast_matrix_mul_vec_div_1, cast_matrix_mul_vec_div_1]
      ext j; simp only [Pi.sub_apply]; push_cast; ring
    simp only [K]
    rw [hX, hY, grid_point_eq_inv_smul c.1, grid_point_eq_inv_smul c.2, grid_point_eq_inv_smul (π c).1, hd₂]
    exact theta_phase_expansion h_lt_1269 _ _ _ _ _ _ _
  obtain ⟨hT, h_loc_13682, h_loc_6093, h_loc_6642, hPQ, h_mem_1729⟩ := period_action_inverse_transpose_unit hact hγ hτ
  obtain ⟨s, hs0, hs⟩ := exists_nonzero_theta_multiplier hact hlo_136 hnz hγ hτ
  simp only [complex_of_int_matrix, ← hA, ← hB, ← hC, ← hD, ← hd₁, ← hd₂] at h_loc_6093 h_loc_6642 hPQ h_mem_1729 hs h_loc_13682
  set P := (period_matrix_action γ τ)⁻¹ᵀ with hP
  set N := Cᵀ * P with hN
  refine ⟨s, P, N, hs0, h_loc_13682, fun z c => ?_⟩
  have hx : siegel_transform γ τ *ᵥ (D *ᵥ grid_point M c.1 - C *ᵥ grid_point M c.2) + (A *ᵥ grid_point M c.2 - B *ᵥ grid_point M c.1) =
      P *ᵥ (τ *ᵥ grid_point M c.1 + grid_point M c.2) := by
    rw [mulVec_add, mulVec_mulVec, h_loc_6642, h_loc_6093, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec]
    abel
  have e2 : Pᵀ * C = N := by
    have h := h_mem_1729.eq
    simp only [hN, transpose_mul, transpose_transpose] at h
    exact h
  have e1 : Pᵀ * D + N * τ = 1 := by
    have h := congrArg Matrix.transpose hPQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e2] at h
    exact h
  have hy : Pᵀ *ᵥ (D *ᵥ grid_point M c.1 - C *ᵥ grid_point M c.2) = grid_point M c.1 - N *ᵥ (τ *ᵥ grid_point M c.1 + grid_point M c.2) := by
    have h_loc_19995 : Pᵀ * D = 1 - N * τ := eq_sub_of_add_eq e1
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, h_loc_19995, e2, sub_mulVec, one_mulVec, mulVec_add,
      ← mulVec_mulVec]
    abel
  have hs' : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) *
      theta_phase_2 (siegel_transform γ τ) d₁ d₂ (P *ᵥ w) = s * theta_phase_2 τ 0 0 w := by
    intro w; rw [mul_comm]; exact hs w
  have hgen := theta_phase_transformation hτ.1 hT.1 h_mem_1729 d₁ d₂ s hs'
    (grid_point M c.1) (grid_point M c.2) _ _ z hx hy
  obtain ⟨h1, h2⟩ := exists_compatible_local_transform c
  rw [← h1, ← h2, theta_phase_add_integer_left, theta_phase_integer_translation] at hgen
  rw [theta_value_eq_phase, theta_value_eq_phase,
    show π c = transform_rank_conditions γ h_lt_1269 c from rfl]
  apply mul_left_cancel₀ (Complex.exp_ne_zero
    (2 * Real.pi * I * (grid_point M (transform_rank_conditions γ h_lt_1269 c).1 ⬝ᵥ complex_of_integer_vector (l c))))
  rw [hgen]
  simp only [K, mul_sub, Complex.exp_sub]
  field_simp
  rfl

end w_arith.AbelianHeights_1
