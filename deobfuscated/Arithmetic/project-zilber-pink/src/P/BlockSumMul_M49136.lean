import P.ConeSwapLeftCast_M02518

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.LT.ComplexMatrices
open Matrix Complex SiegelGeometry

variable {g₁ r₁ g r : ℕ}

def sum_order_index_equiv (g₁ r₁ g r : ℕ) : power_series_order_ideal (g₁ + r₁) ⊕ power_series_order_ideal (g + r) ≃ power_series_order_ideal ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((cone_add_add_swap g₁ r₁ g r).sumCongr (cone_add_add_swap g₁ r₁ g r))

theorem block_sum_eq_reindex {R : Type} [Zero R] (A : upper_half_plane_relation (g₁ + r₁) R) (B : upper_half_plane_relation (g + r) R) :
    sum_root_multiplicity_eq_degree A B = reindex (sum_order_index_equiv g₁ r₁ g r) (sum_order_index_equiv g₁ r₁ g r) (fromBlocks A 0 0 B) := rfl

theorem reindex_block_diagonal_apply_1 {R : Type} [Zero R] (A : upper_half_plane_relation (g₁ + r₁) R) (B : upper_half_plane_relation (g + r) R) (u v) :
    sum_root_multiplicity_eq_degree A B (sum_order_index_equiv g₁ r₁ g r u) (sum_order_index_equiv g₁ r₁ g r v) = fromBlocks A 0 0 B u v := by
  simp [block_sum_eq_reindex, reindex_apply]

theorem sum_order_equiv_inl_inl (a : Fin (g₁ + r₁)) : sum_order_index_equiv g₁ r₁ g r (.inl (.inl a)) = .inl (cone_add_add_swap g₁ r₁ g r (.inl a)) := by
  simp [sum_order_index_equiv, Equiv.sumSumSumComm]
theorem sum_index_inl_inr (a : Fin (g₁ + r₁)) : sum_order_index_equiv g₁ r₁ g r (.inl (.inr a)) = .inr (cone_add_add_swap g₁ r₁ g r (.inl a)) := by
  simp [sum_order_index_equiv, Equiv.sumSumSumComm]
theorem sum_order_equiv_inr_inl (b : Fin (g + r)) : sum_order_index_equiv g₁ r₁ g r (.inr (.inl b)) = .inl (cone_add_add_swap g₁ r₁ g r (.inr b)) := by
  simp [sum_order_index_equiv, Equiv.sumSumSumComm]
theorem sum_index_inr_inr (b : Fin (g + r)) : sum_order_index_equiv g₁ r₁ g r (.inr (.inr b)) = .inr (cone_add_add_swap g₁ r₁ g r (.inr b)) := by
  simp [sum_order_index_equiv, Equiv.sumSumSumComm]

theorem block_sum_mul {R : Type} [Semiring R] (A A' : upper_half_plane_relation (g₁ + r₁) R) (B B' : upper_half_plane_relation (g + r) R) :
    sum_root_multiplicity_eq_degree A B * sum_root_multiplicity_eq_degree A' B' = sum_root_multiplicity_eq_degree (A * A') (B * B') := by
  rw [block_sum_eq_reindex, block_sum_eq_reindex, block_sum_eq_reindex, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem transpose_block_sum {R : Type} [Zero R] (A : upper_half_plane_relation (g₁ + r₁) R) (B : upper_half_plane_relation (g + r) R) :
    (sum_root_multiplicity_eq_degree A B)ᵀ = sum_root_multiplicity_eq_degree Aᵀ Bᵀ := by
  rw [block_sum_eq_reindex, block_sum_eq_reindex, transpose_reindex, fromBlocks_transpose]
  simp

theorem map_block_matrix {R S : Type} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    (A : upper_half_plane_relation (g₁ + r₁) R) (B : upper_half_plane_relation (g + r) R) : (sum_root_multiplicity_eq_degree A B).map f = sum_root_multiplicity_eq_degree (A.map f) (B.map f) := by
  ext x y
  obtain ⟨u, rfl⟩ := (sum_order_index_equiv g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (sum_order_index_equiv g₁ r₁ g r).surjective y
  simp only [map_apply, reindex_block_diagonal_apply_1]
  rcases u with u | u <;> rcases v with v | v <;> simp [hf]

theorem symplectic_form_block_sum : (J (Fin ((g₁ + g) + (r₁ + r))) ℤ) = sum_root_multiplicity_eq_degree (J (Fin (g₁ + r₁)) ℤ) (J (Fin (g + r)) ℤ) := by
  ext x y
  obtain ⟨u, rfl⟩ := (sum_order_index_equiv g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (sum_order_index_equiv g₁ r₁ g r).surjective y
  rw [reindex_block_diagonal_apply_1]
  rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
    simp [sum_order_equiv_inl_inl, sum_index_inl_inr, sum_order_equiv_inr_inl, sum_index_inr_inr, Matrix.J, one_apply, (cone_add_add_swap g₁ r₁ g r).injective.eq_iff]

theorem block_sum_mem_symplectic_group (γ₁ : GermExpressionBound (g₁ + r₁)) (γ : GermExpressionBound (g + r)) :
    sum_root_multiplicity_eq_degree γ₁.1 γ.1 ∈ symplecticGroup (Fin ((g₁ + g) + (r₁ + r))) ℤ := by
  rw [SymplecticGroup.mem_iff, symplectic_form_block_sum (g₁ := g₁) (r₁ := r₁) (g := g) (r := r), transpose_block_sum, block_sum_mul,
    block_sum_mul, SymplecticGroup.mem_iff.1 γ₁.2, SymplecticGroup.mem_iff.1 γ.2]

theorem extended_column_eq_single {g r : ℕ} (γ : upper_half_plane_relation (g + r) ℤ) (hγ : ∀ j, γ *ᵥ low ℤ g j = low ℤ g j) (j : Fin r) (y) :
    γ y (.inl (Fin.natAdd g j)) = if y = .inl (Fin.natAdd g j) then 1 else 0 := by
  have := congrFun (hγ j) y
  simpa [mulVec, dotProduct, low, Pi.single_apply] using this

theorem block_sum_fixes_lower_vector (γ₁ : GermExpressionBound (g₁ + r₁)) (γ : GermExpressionBound (g + r)) (h₁ : laurent_series_compatible γ₁) (h : laurent_series_compatible γ) (j : Fin (r₁ + r)) :
    sum_root_multiplicity_eq_degree γ₁.1 γ.1 *ᵥ low ℤ (g₁ + g) j = low ℤ (g₁ + g) j := by
  ext x
  obtain ⟨u, rfl⟩ := (sum_order_index_equiv g₁ r₁ g r).surjective x
  have hc : ∀ k, (sum_root_multiplicity_eq_degree γ₁.1 γ.1 *ᵥ Pi.single k 1) (sum_order_index_equiv g₁ r₁ g r u) = sum_root_multiplicity_eq_degree γ₁.1 γ.1 (sum_order_index_equiv g₁ r₁ g r u) k := by
    intro k; simp [mulVec, dotProduct, Pi.single_apply]
  simp only [low]
  induction j using Fin.addCases with
  | left j₁ =>
    have hk : (.inl (Fin.natAdd (g₁ + g) (Fin.castAdd r j₁)) : power_series_order_ideal ((g₁ + g) + (r₁ + r))) =
        sum_order_index_equiv g₁ r₁ g r (.inl (.inl (Fin.natAdd g₁ j₁))) := by rw [sum_order_equiv_inl_inl, cone_add_add_swap_inl_tail]
    rw [hk, hc, reindex_block_diagonal_apply_1]; simp only [Pi.single_apply, (sum_order_index_equiv g₁ r₁ g r).injective.eq_iff]
    rcases u with y | y
    · simpa using extended_column_eq_single γ₁.1 h₁ j₁ y
    · simp
  | right j₂ =>
    have hk : (.inl (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j₂)) : power_series_order_ideal ((g₁ + g) + (r₁ + r))) =
        sum_order_index_equiv g₁ r₁ g r (.inr (.inl (Fin.natAdd g j₂))) := by rw [sum_order_equiv_inr_inl, cone_add_add_swap_inr_tail]
    rw [hk, hc, reindex_block_diagonal_apply_1]; simp only [Pi.single_apply, (sum_order_index_equiv g₁ r₁ g r).injective.eq_iff]
    rcases u with y | y
    · simp
    · simpa using extended_column_eq_single γ.1 h j₂ y

theorem block_glue_components (M : upper_half_plane_relation (g₁ + r₁) ℂ) (N : upper_half_plane_relation (g + r) ℂ) :
    (sum_root_multiplicity_eq_degree M N).toBlocks₁₁ = polynomial_sum_bound M.toBlocks₁₁ N.toBlocks₁₁ ∧ (sum_root_multiplicity_eq_degree M N).toBlocks₁₂ = polynomial_sum_bound M.toBlocks₁₂ N.toBlocks₁₂ ∧
    (sum_root_multiplicity_eq_degree M N).toBlocks₂₁ = polynomial_sum_bound M.toBlocks₂₁ N.toBlocks₂₁ ∧ (sum_root_multiplicity_eq_degree M N).toBlocks₂₂ = polynomial_sum_bound M.toBlocks₂₂ N.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext x y
    obtain ⟨a, rfl⟩ := (cone_add_add_swap g₁ r₁ g r).surjective x
    obtain ⟨b, rfl⟩ := (cone_add_add_swap g₁ r₁ g r).surjective y
    rw [reindex_block_diagonal_apply]
    simp only [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, of_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [← sum_order_equiv_inl_inl, ← sum_index_inl_inr, ← sum_order_equiv_inr_inl, ← sum_index_inr_inr, reindex_block_diagonal_apply_1] <;> simp

theorem cone_sum_eq_reindex (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) :
    polynomial_sum_bound s T = reindex (cone_add_add_swap g₁ r₁ g r) (cone_add_add_swap g₁ r₁ g r) (fromBlocks s 0 0 T) := rfl

theorem matrix_product_map_mul (A A' : WittCoordinateLift (g₁ + r₁)) (B B' : WittCoordinateLift (g + r)) : polynomial_sum_bound A B * polynomial_sum_bound A' B' = polynomial_sum_bound (A * A') (B * B') := by
  rw [cone_sum_eq_reindex, cone_sum_eq_reindex, cone_sum_eq_reindex, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem polynomial_sum_add (A A' : WittCoordinateLift (g₁ + r₁)) (B B' : WittCoordinateLift (g + r)) : polynomial_sum_bound A B + polynomial_sum_bound A' B' = polynomial_sum_bound (A + A') (B + B') := by
  ext x y
  obtain ⟨a, rfl⟩ := (cone_add_add_swap g₁ r₁ g r).surjective x
  obtain ⟨b, rfl⟩ := (cone_add_add_swap g₁ r₁ g r).surjective y
  simp only [Matrix.add_apply, reindex_block_diagonal_apply]
  rcases a with a | a <;> rcases b with b | b <;> simp

theorem block_sum_one : polynomial_sum_bound (1 : WittCoordinateLift (g₁ + r₁)) (1 : WittCoordinateLift (g + r)) = 1 := by
  rw [cone_sum_eq_reindex, fromBlocks_one, reindex_apply, submatrix_one_equiv]

theorem block_sum_inv (A : WittCoordinateLift (g₁ + r₁)) (B : WittCoordinateLift (g + r)) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (polynomial_sum_bound A B)⁻¹ = polynomial_sum_bound A⁻¹ B⁻¹ := by
  apply inv_eq_left_inv
  rw [matrix_product_map_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB),
    block_sum_one]

theorem denominator_block_sum (γ₁ : upper_half_plane_relation (g₁ + r₁) ℤ) (γ : upper_half_plane_relation (g + r) ℤ) (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) :
    den (sum_root_multiplicity_eq_degree γ₁ γ) (polynomial_sum_bound s T) = polynomial_sum_bound (den γ₁ s) (den γ T) := by
  simp only [den, map_block_matrix _ Int.cast_zero, (block_glue_components _ _).2.2.1, (block_glue_components _ _).2.2.2, matrix_product_map_mul, polynomial_sum_add]

theorem arithmetic_action_block_sum_1 (γ₁ : upper_half_plane_relation (g₁ + r₁) ℤ) (γ : upper_half_plane_relation (g + r) ℤ) (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r))
    (hs : (den γ₁ s).det ≠ 0) (hT : (den γ T).det ≠ 0) :
    arithmeticAction_1 (sum_root_multiplicity_eq_degree γ₁ γ) (polynomial_sum_bound s T) = polynomial_sum_bound (arithmeticAction_1 γ₁ s) (arithmeticAction_1 γ T) := by
  have hd := denominator_block_sum γ₁ γ s T
  unfold arithmeticAction_1
  rw [hd, block_sum_inv _ _ hs hT]
  simp only [map_block_matrix _ Int.cast_zero, (block_glue_components _ _).1, (block_glue_components _ _).2.1, matrix_product_map_mul, polynomial_sum_add]

theorem den_det_ne_zero_1 (hL2 : SiegelGeometry.nondegenerate_matrix_conditions) (h2 : matrix_translation_half_bound) (h3 : exists_action_period_matrix_bound) {g r : ℕ} (γ : GermExpressionBound (g + r)) (hγ : laurent_series_compatible γ)
    (T : WittCoordinateLift (g + r)) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : (den γ.1 T).det ≠ 0 := by
  rw [(h3 g r).2.2.1 γ hγ T]
  obtain ⟨_, γ₀, b, c, h0, _⟩ := (h2 g r).2.2.1 γ hγ
  rw [← h0]
  exact (((hL2 g).2.1 γ₀).2 (local_component_lifting T) hT.2).1

theorem exists_laurent_direct_sum (hL2 : SiegelGeometry.nondegenerate_matrix_conditions) (h2 : matrix_translation_half_bound) (h3 : exists_action_period_matrix_bound) (γ₁ : GermExpressionBound (g₁ + r₁)) (γ : GermExpressionBound (g + r)) (h₁ : laurent_series_compatible γ₁) (h : laurent_series_compatible γ) :
    ∃ δ : GermExpressionBound ((g₁ + g) + (r₁ + r)), laurent_series_compatible δ ∧ δ.1 = sum_root_multiplicity_eq_degree γ₁.1 γ.1 ∧
      ∀ s ∈ theta_coordinate_value_pow_four_transform g₁ r₁, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, arithmeticAction_1 δ.1 (polynomial_sum_bound s T) = polynomial_sum_bound (arithmeticAction_1 γ₁.1 s) (arithmeticAction_1 γ.1 T) := by
  refine ⟨⟨sum_root_multiplicity_eq_degree γ₁.1 γ.1, block_sum_mem_symplectic_group γ₁ γ⟩, fun j => block_sum_fixes_lower_vector γ₁ γ h₁ h j, rfl, ?_⟩
  intro s hs T hT
  exact arithmetic_action_block_sum_1 _ _ _ _ (den_det_ne_zero_1 hL2 h2 h3 γ₁ h₁ s hs) (den_det_ne_zero_1 hL2 h2 h3 γ h T hT)

end is_admissible_matrix.LT.ComplexMatrices
