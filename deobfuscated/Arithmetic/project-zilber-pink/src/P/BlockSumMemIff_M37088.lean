import P.MatrixExtBlocks_M32302

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.LT.ComplexMatrices
open Matrix Complex SiegelGeometry

variable {g₁ r₁ g r : ℕ}

theorem reindexed_block_diagonal_entry (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) (x y) :
    polynomial_sum_bound s T x y = fromBlocks s 0 0 T ((cone_add_add_swap g₁ r₁ g r).symm x) ((cone_add_add_swap g₁ r₁ g r).symm y) := by
  simp [polynomial_sum_bound, reindex_apply]
@[simp] theorem swap_symm_left_left (i : Fin g₁) : (cone_add_add_swap g₁ r₁ g r).symm (Fin.castAdd (r₁ + r) (Fin.castAdd g i)) = .inl (Fin.castAdd r₁ i) := by
  rw [Equiv.symm_apply_eq, cone_swap_left_cast]
@[simp] theorem swap_symm_left_right (j : Fin r₁) : (cone_add_add_swap g₁ r₁ g r).symm (Fin.natAdd (g₁ + g) (Fin.castAdd r j)) = .inl (Fin.natAdd g₁ j) := by
  rw [Equiv.symm_apply_eq, cone_add_add_swap_inl_tail]
@[simp] theorem swap_symm_right_left (i : Fin g) : (cone_add_add_swap g₁ r₁ g r).symm (Fin.castAdd (r₁ + r) (Fin.natAdd g₁ i)) = .inr (Fin.castAdd r i) := by
  rw [Equiv.symm_apply_eq, cone_swap_right_cast]
@[simp] theorem swap_symm_right_right (j : Fin r) : (cone_add_add_swap g₁ r₁ g r).symm (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j)) = .inr (Fin.natAdd g j) := by
  rw [Equiv.symm_apply_eq, cone_add_add_swap_inr_tail]

theorem local_lift_preserves_composition (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) : local_component_lifting (polynomial_sum_bound s T) = block_diagonal_sum (local_component_lifting s) (local_component_lifting T) := by
  apply matrix_ext_blocks <;> intro i j <;> simp [local_component_lifting, reindexed_block_diagonal_entry]
theorem adjoint_direct_sum_eq_block_diagonal (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) : adjoint_conjugate_bracket_coordinates (polynomial_sum_bound s T) = block_diagonal_sum (adjoint_conjugate_bracket_coordinates s) (adjoint_conjugate_bracket_coordinates T) := by
  apply matrix_ext_blocks <;> intro i j <;> simp [adjoint_conjugate_bracket_coordinates, reindexed_block_diagonal_entry]
theorem trailing_block_sum (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) :
    (polynomial_sum_bound s T).submatrix (Fin.natAdd (g₁ + g)) (Fin.natAdd (g₁ + g)) =
      block_diagonal_sum (s.submatrix (Fin.natAdd g₁) (Fin.natAdd g₁)) (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) := by
  apply matrix_ext_blocks <;> intro i j <;> simp [reindexed_block_diagonal_entry]
theorem transpose_polynomial_sum_bound (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) : (polynomial_sum_bound s T)ᵀ = polynomial_sum_bound sᵀ Tᵀ := by
  ext x y; simp only [transpose_apply, reindexed_block_diagonal_entry]
  rcases (cone_add_add_swap g₁ r₁ g r).symm x with a | a <;> rcases (cone_add_add_swap g₁ r₁ g r).symm y with b | b <;> simp
theorem polynomial_sum_injective {s s' : WittCoordinateLift (g₁ + r₁)} {T T' : WittCoordinateLift (g + r)} (h : polynomial_sum_bound s T = polynomial_sum_bound s' T') : s = s' ∧ T = T' := by
  constructor
  · ext a b; have := congrFun (congrFun h (cone_add_add_swap g₁ r₁ g r (.inl a))) (cone_add_add_swap g₁ r₁ g r (.inl b))
    simpa [reindexed_block_diagonal_entry] using this
  · ext a b; have := congrFun (congrFun h (cone_add_add_swap g₁ r₁ g r (.inr a))) (cone_add_add_swap g₁ r₁ g r (.inr b))
    simpa [reindexed_block_diagonal_entry] using this


section PD
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem quadratic_form_nonneg_of_pos_def {k : Type} [Fintype k] {M : Matrix k k ℝ} (hM : M.PosDef) (v : k → ℝ) : 0 ≤ star v ⬝ᵥ M *ᵥ v := by
  by_cases wed_100 : v = 0
  · simp [wed_100]
  · exact le_of_lt (hM.dotProduct_mulVec_pos wed_100)
theorem pos_def_from_blocks_1 {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (fromBlocks A 0 0 B).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hA.isHermitian.fromBlocks (by simp) hB.isHermitian) ?_
  intro x hx
  have e : star x ⬝ᵥ fromBlocks A 0 0 B *ᵥ x =
      star (fun a => x (Sum.inl a)) ⬝ᵥ A *ᵥ (fun a => x (Sum.inl a)) + star (fun a => x (Sum.inr a)) ⬝ᵥ B *ᵥ (fun a => x (Sum.inr a)) := by
    simp [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, mulVec]
  rw [e]
  by_cases hu : (fun a => x (Sum.inl a)) = 0
  · have wed_100 : (fun a => x (Sum.inr a)) ≠ 0 := by
      intro wed_100; apply hx; funext c; rcases c with a | a
      · exact congrFun hu a
      · exact congrFun wed_100 a
    have := hB.dotProduct_mulVec_pos wed_100; have := quadratic_form_nonneg_of_pos_def hA (fun a => x (Sum.inl a)); linarith
  · have := hA.dotProduct_mulVec_pos hu; have := quadratic_form_nonneg_of_pos_def hB (fun a => x (Sum.inr a)); linarith
end PD

section h_arg_5755
variable {m₁ m₂ : ℕ}
theorem block_diagonal_sum_injective {R : Type} [Zero R] {n₁ n₂ : ℕ} {A A' : Matrix (Fin m₁) (Fin n₁) R} {B B' : Matrix (Fin m₂) (Fin n₂) R}
    (h : block_diagonal_sum A B = block_diagonal_sum A' B') : A = A' ∧ B = B' := by
  constructor
  · ext i j; have := congrFun (congrFun h (Fin.castAdd m₂ i)) (Fin.castAdd n₂ j); simpa using this
  · ext i j; have := congrFun (congrFun h (Fin.natAdd m₁ i)) (Fin.natAdd n₁ j); simpa using this
theorem pos_def_block_sum_iff (A : Matrix (Fin m₁) (Fin m₁) ℝ) (B : Matrix (Fin m₂) (Fin m₂) ℝ) :
    (block_diagonal_sum A B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  constructor
  · intro h
    have e1 : (block_diagonal_sum A B).submatrix (Fin.castAdd m₂) (Fin.castAdd m₂) = A := by ext i j; simp
    have e2 : (block_diagonal_sum A B).submatrix (Fin.natAdd m₁) (Fin.natAdd m₁) = B := by ext i j; simp
    exact ⟨e1 ▸ h.submatrix (Fin.castAdd_injective _ _), e2 ▸ h.submatrix (Fin.natAdd_injective _ _)⟩
  · rintro ⟨hA, hB⟩
    have : block_diagonal_sum A B = (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      simp [block_diagonal_sum, reindex_apply]
    rw [this]; exact (pos_def_from_blocks_1 hA hB).submatrix finSumFinEquiv.symm.injective
theorem symmetric_block_sum_iff {R : Type} [CommRing R] (A : Matrix (Fin m₁) (Fin m₁) R) (B : Matrix (Fin m₂) (Fin m₂) R) :
    (block_diagonal_sum A B).IsSymm ↔ A.IsSymm ∧ B.IsSymm := by
  constructor
  · intro h
    have : block_diagonal_sum Aᵀ Bᵀ = block_diagonal_sum A B := by
      rw [← h.eq]; apply matrix_ext_blocks <;> intro i j <;> simp
    exact ⟨(block_diagonal_sum_injective this).1, (block_diagonal_sum_injective this).2⟩
  · rintro ⟨hA, hB⟩
    show (block_diagonal_sum A B)ᵀ = block_diagonal_sum A B
    apply matrix_ext_blocks <;> intro i j <;> simp [hA.apply, hB.apply]
end h_arg_5755

variable {g₁ r₁ g r : ℕ}
theorem symmetric_polynomial_sum_iff (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) : (polynomial_sum_bound s T).IsSymm ↔ s.IsSymm ∧ T.IsSymm := by
  constructor
  · intro h
    have := polynomial_sum_injective (h.eq.symm.trans (transpose_polynomial_sum_bound s T)).symm
    exact ⟨this.1, this.2⟩
  · rintro ⟨h1, h2⟩
    show (polynomial_sum_bound s T)ᵀ = polynomial_sum_bound s T
    rw [transpose_polynomial_sum_bound, h1.eq, h2.eq]

theorem block_sum_mem_iff (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) :
    polynomial_sum_bound s T ∈ theta_coordinate_value_pow_four_transform (g₁ + g) (r₁ + r) ↔ s ∈ theta_coordinate_value_pow_four_transform g₁ r₁ ∧ T ∈ theta_coordinate_value_pow_four_transform g r := by
  have e : (polynomial_sum_bound s T).submatrix (Fin.castAdd (r₁ + r)) (Fin.castAdd (r₁ + r)) = block_diagonal_sum (local_component_lifting s) (local_component_lifting T) := local_lift_preserves_composition s T
  simp only [theta_coordinate_value_pow_four_transform, Set.mem_setOf_eq, exi_130]
  rw [e, map_block_diagonal_sum _ (by simp), pos_def_block_sum_iff, symmetric_block_sum_iff, symmetric_polynomial_sum_iff]
  simp only [local_component_lifting]
  tauto


section conjugate_orbit_condition
variable {g₁ r₁ g r : ℕ}
theorem quadratic_form_block_sum {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) ℝ) (B : Matrix (Fin m₂) (Fin m₂) ℝ) (x : Fin (m₁ + m₂) → ℝ) :
    x ⬝ᵥ block_diagonal_sum A B *ᵥ x = (fun i => x (Fin.castAdd m₂ i)) ⬝ᵥ A *ᵥ (fun i => x (Fin.castAdd m₂ i)) +
      (fun i => x (Fin.natAdd m₁ i)) ⬝ᵥ B *ᵥ (fun i => x (Fin.natAdd m₁ i)) := by
  simp [dotProduct, mulVec, Fin.sum_univ_add]

theorem is_unit_det_imaginary_part {k : ℕ} {τ : WittCoordinateLift k} (h : τ ∈ exi_130 k) : IsUnit (τ.map im).det :=
  isUnit_iff_ne_zero.2 (ne_of_gt h.2.det_pos)

theorem period_rows_block_diagonal {s : WittCoordinateLift (g₁ + r₁)} {T : WittCoordinateLift (g + r)} (hs : s ∈ theta_coordinate_value_pow_four_transform g₁ r₁) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    elliptic_quotient_parameter (polynomial_sum_bound s T) = fromRows (block_diagonal_sum (elliptic_quotient_parameter s).toRows₁ (elliptic_quotient_parameter T).toRows₁) (block_diagonal_sum (elliptic_quotient_parameter s).toRows₂ (elliptic_quotient_parameter T).toRows₂) := by
  have h1 : IsUnit ((local_component_lifting s).map im).det := is_unit_det_imaginary_part hs.2
  have h2 : IsUnit ((local_component_lifting T).map im).det := is_unit_det_imaginary_part hT.2
  simp only [elliptic_quotient_parameter, local_lift_preserves_composition, adjoint_direct_sum_eq_block_diagonal, map_block_diagonal_sum _ Complex.zero_re, map_block_diagonal_sum _ Complex.zero_im, inv_block_diagonal_sum _ _ h1 h2, block_diagonal_mul,
    block_diagonal_sum_sub, neg_block_diagonal_sum, toRows₁_fromRows, toRows₂_fromRows]

theorem adjoint_of_block_diagonal_sum {s : WittCoordinateLift (g₁ + r₁)} {T : WittCoordinateLift (g + r)} (hs : s ∈ theta_coordinate_value_pow_four_transform g₁ r₁) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    is_semisimple_ad_of_commuting (polynomial_sum_bound s T) = block_diagonal_sum (is_semisimple_ad_of_commuting s) (is_semisimple_ad_of_commuting T) := by
  have e : (elliptic_quotient_parameter (polynomial_sum_bound s T)).toRows₂ = block_diagonal_sum (elliptic_quotient_parameter s).toRows₂ (elliptic_quotient_parameter T).toRows₂ := by rw [period_rows_block_diagonal hs hT, toRows₂_fromRows]
  simp only [is_semisimple_ad_of_commuting, e, exists_nonzero_twisted_power_sum, map_block_diagonal_sum _ Complex.ofReal_zero, transpose_block_diagonal_sum, adjoint_direct_sum_eq_block_diagonal, block_diagonal_mul, block_diagonal_sum_add, smul_block_diagonal_sum, trailing_block_sum]

theorem reduced_period_block_sum {m₁ m₂ : ℕ} {c : ℝ} {τ₁ : WittCoordinateLift m₁} {τ₂ : WittCoordinateLift m₂} (h1 : Med_100 c τ₁) (h2 : Med_100 c τ₂)
    (h : block_diagonal_sum τ₁ τ₂ ∈ exi_130 (m₁ + m₂)) : Med_100 c (block_diagonal_sum τ₁ τ₂) := by
  have p1 : ∀ i, 0 < (τ₁ i i).im := fun i => by simpa using h1.1.2.diag_pos (i := i)
  have p2 : ∀ i, 0 < (τ₂ i i).im := fun i => by simpa using h2.1.2.diag_pos (i := i)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using h1.2.1 i
    · simpa using h2.2.1 i
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using h1.2.2.1 i j
    · simpa using (p1 i).le
    · simpa using (p2 i).le
    · simpa using h2.2.2.1 i j
  · intro x
    rw [map_block_diagonal_sum _ Complex.zero_im, quadratic_form_block_sum, Fin.sum_univ_add]
    have a1 := h1.2.2.2.1 (fun i => x (Fin.castAdd m₂ i))
    have a2 := h2.2.2.2.1 (fun i => x (Fin.natAdd m₁ i))
    simp only [block_diagonal_sum_cast_add, block_diagonal_sum_nat_add]
    linarith [mul_add c (∑ i, (τ₁ i i).im * x (Fin.castAdd m₂ i) ^ 2) (∑ i, (τ₂ i i).im * x (Fin.natAdd m₁ i) ^ 2)]
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using h1.2.2.2.2 i j
    · norm_num
    · norm_num
    · simpa using h2.2.2.2.2 i j

theorem period_matrix_combine (c : ℝ) (s : WittCoordinateLift (g₁ + r₁)) (T : WittCoordinateLift (g + r)) (hs : period_matrix_bound_3 c s) (hT : period_matrix_bound_3 c T) :
    period_matrix_bound_3 c (polynomial_sum_bound s T) := by
  have hm : polynomial_sum_bound s T ∈ theta_coordinate_value_pow_four_transform (g₁ + g) (r₁ + r) := (block_sum_mem_iff s T).2 ⟨hs.1, hT.1⟩
  refine ⟨hm, ?_, ?_, ?_⟩
  · rw [local_lift_preserves_composition]; exact reduced_period_block_sum hs.2.1 hT.2.1 (local_lift_preserves_composition s T ▸ hm.2)
  · rw [period_rows_block_diagonal hs.1 hT.1]
    intro i j
    rcases i with i | i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [toRows₁] using hs.2.2.1 (.inl i) j
    · simp
    · simp
    · simpa [toRows₁] using hT.2.2.1 (.inl i) j
    · simpa [toRows₂] using hs.2.2.1 (.inr i) j
    · simp
    · simp
    · simpa [toRows₂] using hT.2.2.1 (.inr i) j
  · rw [adjoint_of_block_diagonal_sum hs.1 hT.1]
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hs.2.2.2 i j
    · simp
    · simp
    · simpa using hT.2.2.2 i j
end conjugate_orbit_condition

end is_admissible_matrix.LT.ComplexMatrices
