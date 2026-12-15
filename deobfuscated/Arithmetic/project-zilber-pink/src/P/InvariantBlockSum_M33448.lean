import P.ConeSwapLeftCast_M02518

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.LT.ComplexMatrices
open Matrix Complex SiegelGeometry

variable {g₁ r₁ g r : ℕ}

def block_sum_index_equiv (g₁ r₁ g r : ℕ) : power_series_order_ideal (g₁ + r₁) ⊕ power_series_order_ideal (g + r) ≃ power_series_order_ideal ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((cone_add_add_swap g₁ r₁ g r).sumCongr (cone_add_add_swap g₁ r₁ g r))

theorem reindex_block_diagonal {R : Type} [Zero R] (A : upper_half_plane_relation (g₁ + r₁) R) (B : upper_half_plane_relation (g + r) R) :
    sum_root_multiplicity_eq_degree A B = reindex (block_sum_index_equiv g₁ r₁ g r) (block_sum_index_equiv g₁ r₁ g r) (fromBlocks A 0 0 B) := rfl

@[simp] theorem reindex_inl_inl_1 (a : Fin (g₁ + r₁)) :
    block_sum_index_equiv g₁ r₁ g r (.inl (.inl a)) = .inl (cone_add_add_swap g₁ r₁ g r (.inl a)) := by
  simp [block_sum_index_equiv, Equiv.sumSumSumComm]
@[simp] theorem swap_inl_inr (a : Fin (g₁ + r₁)) :
    block_sum_index_equiv g₁ r₁ g r (.inl (.inr a)) = .inr (cone_add_add_swap g₁ r₁ g r (.inl a)) := by
  simp [block_sum_index_equiv, Equiv.sumSumSumComm]
@[simp] theorem reindex_inr_inl (b : Fin (g + r)) :
    block_sum_index_equiv g₁ r₁ g r (.inr (.inl b)) = .inl (cone_add_add_swap g₁ r₁ g r (.inr b)) := by
  simp [block_sum_index_equiv, Equiv.sumSumSumComm]
@[simp] theorem swap_inr_inr (b : Fin (g + r)) :
    block_sum_index_equiv g₁ r₁ g r (.inr (.inr b)) = .inr (cone_add_add_swap g₁ r₁ g r (.inr b)) := by
  simp [block_sum_index_equiv, Equiv.sumSumSumComm]

theorem reindex_stacked_rows_add_swap (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) :
    fromRows (polynomial_sum_bound s T) (1 : WittCoordinateLift ((g₁ + g) + (r₁ + r))) =
      reindex (block_sum_index_equiv g₁ r₁ g r) (cone_add_add_swap g₁ r₁ g r)
        (fromBlocks (fromRows s (1 : WittCoordinateLift (g₁ + r₁))) 0 0 (fromRows T (1 : WittCoordinateLift (g + r)))) := by
  ext p c
  obtain ⟨q, rfl⟩ := (block_sum_index_equiv g₁ r₁ g r).surjective p
  obtain ⟨d, rfl⟩ := (cone_add_add_swap g₁ r₁ g r).surjective c
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases q with (a | a) | (b | b) <;> rcases d with d | d <;>
    simp [reindex_block_diagonal_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, one_apply]

theorem stacked_block_product {A : upper_half_plane_relation (g₁ + r₁) ℂ} {B : upper_half_plane_relation (g + r) ℂ} {s : WittCoordinateLift (g₁ + r₁)} {T : WittCoordinateLift (g + r)}
    (hA : A * fromRows s (1 : WittCoordinateLift (g₁ + r₁)) = I • fromRows s (1 : WittCoordinateLift (g₁ + r₁)))
    (hB : B * fromRows T (1 : WittCoordinateLift (g + r)) = I • fromRows T (1 : WittCoordinateLift (g + r))) :
    sum_root_multiplicity_eq_degree A B * fromRows (polynomial_sum_bound s T) (1 : WittCoordinateLift ((g₁ + g) + (r₁ + r))) =
      I • fromRows (polynomial_sum_bound s T) (1 : WittCoordinateLift ((g₁ + g) + (r₁ + r))) := by
  rw [reindex_stacked_rows_add_swap, reindex_block_diagonal, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hA, hB]
  have hfb : (fromBlocks (I • fromRows s (1 : WittCoordinateLift (g₁ + r₁))) 0 0 (I • fromRows T (1 : WittCoordinateLift (g + r))) :
      Matrix (power_series_order_ideal (g₁ + r₁) ⊕ power_series_order_ideal (g + r)) (Fin (g₁ + r₁) ⊕ Fin (g + r)) ℂ) =
      I • fromBlocks (fromRows s (1 : WittCoordinateLift (g₁ + r₁))) 0 0 (fromRows T (1 : WittCoordinateLift (g + r))) := by
    simp only [fromBlocks_smul, smul_zero]
  rw [hfb]
  rfl

theorem reindex_eigenvector {A : upper_half_plane_relation (g₁ + r₁) ℂ} {B : upper_half_plane_relation (g + r) ℂ} {μ : ℂ} {w : power_series_order_ideal (g₁ + r₁) ⊕ power_series_order_ideal (g + r) → ℂ}
    (h : fromBlocks A 0 0 B *ᵥ w = μ • w) :
    sum_root_multiplicity_eq_degree A B *ᵥ (w ∘ (block_sum_index_equiv g₁ r₁ g r).symm) = μ • (w ∘ (block_sum_index_equiv g₁ r₁ g r).symm) := by
  rw [reindex_block_diagonal, reindex_apply, submatrix_mulVec_equiv]
  have hw : (w ∘ ⇑(block_sum_index_equiv g₁ r₁ g r).symm) ∘ ⇑(block_sum_index_equiv g₁ r₁ g r).symm.symm = w := by
    funext x; simp
  rw [hw, h]
  rfl

theorem block_diagonal_mul_vec_left {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : m → ℂ) :
    fromBlocks A 0 0 B *ᵥ Sum.elim u (0 : n → ℂ) = Sum.elim (A *ᵥ u) (0 : n → ℂ) := by
  ext x; rcases x with x | x <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
theorem block_diagonal_mul_vec_right {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : n → ℂ) :
    fromBlocks A 0 0 B *ᵥ Sum.elim (0 : m → ℂ) u = Sum.elim (0 : m → ℂ) (B *ᵥ u) := by
  ext x; rcases x with x | x <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
theorem sum_elim_smul_zero {m n : Type} (μ : ℂ) (u : m → ℂ) : Sum.elim (μ • u) (0 : n → ℂ) = μ • Sum.elim u (0 : n → ℂ) := by
  ext x; rcases x with x | x <;> simp
theorem sum_elim_zero_smul {m n : Type} (μ : ℂ) (u : n → ℂ) : Sum.elim (0 : m → ℂ) (μ • u) = μ • Sum.elim (0 : m → ℂ) u := by
  ext x; rcases x with x | x <;> simp

theorem star_block_rows_reindex (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) (d : Fin (g₁ + r₁) ⊕ Fin (g + r)) :
    (star fun a => fromRows (polynomial_sum_bound s T) (1 : WittCoordinateLift ((g₁ + g) + (r₁ + r))) a (cone_add_add_swap g₁ r₁ g r d)) =
      (star fun k => fromBlocks (fromRows s (1 : WittCoordinateLift (g₁ + r₁))) 0 0 (fromRows T (1 : WittCoordinateLift (g + r))) k d) ∘
        (block_sum_index_equiv g₁ r₁ g r).symm := by
  funext a
  simp [reindex_stacked_rows_add_swap, reindex_apply]

theorem star_block_column_inl {m n a b : Type} (X : Matrix m a ℂ) (Y : Matrix n b ℂ) (d : a) :
    (star fun k => fromBlocks X 0 0 Y k (Sum.inl d)) = Sum.elim (star fun k => X k d) (0 : n → ℂ) := by
  funext k; rcases k with k | k <;> simp
theorem star_block_column_inr {m n a b : Type} (X : Matrix m a ℂ) (Y : Matrix n b ℂ) (d : b) :
    (star fun k => fromBlocks X 0 0 Y k (Sum.inr d)) = Sum.elim (0 : m → ℂ) (star fun k => Y k d) := by
  funext k; rcases k with k | k <;> simp

theorem single_equiv_eq_comp_symm {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) (k : α) :
    (Pi.single (e k) (1 : ℂ) : β → ℂ) = (Pi.single k (1 : ℂ) : α → ℂ) ∘ e.symm := by
  funext x; simp [Pi.single_apply, Equiv.symm_apply_eq]
theorem single_inl_eq_elim {m n : Type} [DecidableEq m] [DecidableEq n] (x : m) :
    (Pi.single (Sum.inl x) (1 : ℂ) : m ⊕ n → ℂ) = Sum.elim (Pi.single x (1 : ℂ)) (0 : n → ℂ) := by
  funext k; rcases k with k | k <;> simp [Pi.single_apply]
theorem single_inr_eq_elim {m n : Type} [DecidableEq m] [DecidableEq n] (x : n) :
    (Pi.single (Sum.inr x) (1 : ℂ) : m ⊕ n → ℂ) = Sum.elim (0 : m → ℂ) (Pi.single x (1 : ℂ)) := by
  funext k; rcases k with k | k <;> simp [Pi.single_apply]

theorem polynomial_sum_multiplicity_bound {s : WittCoordinateLift (g₁ + r₁)} {T : WittCoordinateLift (g + r)} {A : upper_half_plane_relation (g₁ + r₁) ℂ} {B : upper_half_plane_relation (g + r) ℂ}
    (hA : period_relation_condition s A) (hB : period_relation_condition T B) : period_relation_condition (polynomial_sum_bound s T) (sum_root_multiplicity_eq_degree A B) := by
  refine ⟨stacked_block_product hA.1 hB.1, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left ist_101 =>
      rw [← cone_swap_left_cast (r := r), star_block_rows_reindex, star_block_column_inl]
      exact reindex_eigenvector (by rw [block_diagonal_mul_vec_left, hA.2.1 ist_101, sum_elim_smul_zero])
    | right ite_101 =>
      rw [← cone_swap_right_cast (r₁ := r₁), star_block_rows_reindex, star_block_column_inr]
      exact reindex_eigenvector (by rw [block_diagonal_mul_vec_right, hB.2.1 ite_101, sum_elim_zero_smul])
  · intro j
    induction j using Fin.addCases with
    | left derivation_coordinate_eq_sum =>
      have h3 := hA.2.2 derivation_coordinate_eq_sum
      simp only [low] at h3 ⊢
      rw [← cone_add_add_swap_inl_tail (g := g), ← reindex_inl_inl_1 (g := g) (r := r), single_equiv_eq_comp_symm, single_inl_eq_elim]
      exact reindex_eigenvector (by rw [block_diagonal_mul_vec_left, h3, sum_elim_smul_zero])
    | right deriv_eq_sub_base_value =>
      have h3 := hB.2.2 deriv_eq_sub_base_value
      simp only [low] at h3 ⊢
      rw [← cone_add_add_swap_inr_tail (g₁ := g₁), ← reindex_inr_inl (g₁ := g₁) (r₁ := r₁), single_equiv_eq_comp_symm, single_inr_eq_elim]
      exact reindex_eigenvector (by rw [block_diagonal_mul_vec_right, h3, sum_elim_zero_smul])

theorem invariant_block_sum (h4 : upper_half_plane_action_laws) {s : WittCoordinateLift (g₁ + r₁)} {T : WittCoordinateLift (g + r)} (hs : s ∈ theta_coordinate_value_pow_four_transform g₁ r₁) (hT : T ∈ theta_coordinate_value_pow_four_transform g r)
    (hX : polynomial_sum_bound s T ∈ theta_coordinate_value_pow_four_transform (g₁ + g) (r₁ + r)) : transfer_invariant_valuation_predicate (polynomial_sum_bound s T) = sum_root_multiplicity_eq_degree (transfer_invariant_valuation_predicate s) (transfer_invariant_valuation_predicate T) := by
  have hA : period_relation_condition s (transfer_invariant_valuation_predicate s) := ((h4 g₁ r₁ s hs).2.1 _).2 rfl
  have hB : period_relation_condition T (transfer_invariant_valuation_predicate T) := ((h4 g r T hT).2.1 _).2 rfl
  exact (((h4 (g₁ + g) (r₁ + r) (polynomial_sum_bound s T) hX).2.1 _).1 (polynomial_sum_multiplicity_bound hA hB)).symm

end is_admissible_matrix.LT.ComplexMatrices
