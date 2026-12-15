import P.PositiveIntegralTrace_M21994
import P.FlatGradedFrame_M65233

namespace NumberFieldEmbeddings_1

open Matrix MatrixSubmodules_4

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {N : ℕ}

section
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]

private def exists_arithmetic_threshold (M : Matrix ι ι (Matrix κ κ S)) : Matrix (κ × ι) (κ × ι) S := of fun p q => M p.2 q.2 p.1 q.1

omit [DecidableEq κ] [DecidableEq ι] in
private theorem threshold_mul (M M' : Matrix ι ι (Matrix κ κ S)) : exists_arithmetic_threshold (M * M') = exists_arithmetic_threshold M * exists_arithmetic_threshold M' := by
  ext p q
  simp [exists_arithmetic_threshold, mul_apply, Fintype.sum_prod_type_right, Matrix.sum_apply]

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [CommRing S] in
private theorem block_flatten_bijective : Function.Bijective (exists_arithmetic_threshold : Matrix ι ι (Matrix κ κ S) → _) :=
  ⟨fun _ _ e => by ext i k a b; exact congrFun₂ e (a, i) (b, k),
    fun T => ⟨of fun i k => of fun a b => T (a, i) (b, k), rfl⟩⟩

omit [Fintype κ] [DecidableEq κ] [Fintype ι] in
private theorem flatten_diagonal_eq_block_diagonal (A : Matrix κ κ S) :
    exists_arithmetic_threshold (diagonal fun _ : ι => A) = blockDiagonal fun _ => A := by
  ext p q
  simp only [exists_arithmetic_threshold, of_apply, diagonal_apply, blockDiagonal_apply]
  split_ifs <;> rfl

private theorem mem_integral_subring_of_intertwining {T : Matrix κ κ ℤ} :
    T ∈ integral_matrix_subring j ↔ j * T.map ((↑) : ℤ → ℝ) = T.map ((↑) : ℤ → ℝ) * j := by
  simp only [integral_matrix_subring, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  rfl

private theorem block_mem_integral_subring_iff {M : Matrix ι ι (Matrix κ κ ℤ)} :
    exists_arithmetic_threshold M ∈ integral_matrix_subring (blockDiagonal fun _ : ι => j) ↔ ∀ i k, M i k ∈ integral_matrix_subring j := by
  have e : (exists_arithmetic_threshold M).map ((↑) : ℤ → ℝ) = exists_arithmetic_threshold (M.map fun A => A.map (↑)) := rfl
  rw [mem_integral_subring_of_intertwining, e, ← flatten_diagonal_eq_block_diagonal, ← threshold_mul, ← threshold_mul, block_flatten_bijective.1.eq_iff, ← ext_iff]
  simp only [diagonal_mul, mul_diagonal, map_apply, mem_integral_subring_of_intertwining]

omit [DecidableEq κ] in
private theorem pos_def_block_diagonal_const {P : Matrix κ κ ℝ} (h : P.PosDef) : (blockDiagonal fun _ : ι => P).PosDef := by
  refine .of_dotProduct_mulVec_pos (isHermitian_blockDiagonal_iff.2 fun _ => h.1) fun x hx => ?_
  have e : star x ⬝ᵥ (blockDiagonal fun _ : ι => P) *ᵥ x =
      ∑ i, star (fun a => x (a, i)) ⬝ᵥ P *ᵥ fun a => x (a, i) := by
    simp [dotProduct, mulVec, Fintype.sum_prod_type_right, blockDiagonal_apply]
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hx
  rw [e]
  exact Finset.sum_pos' (fun _ _ => h.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨p.2, Finset.mem_univ _, h.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, hp⟩)⟩

private theorem IsInvariantCoveringOn.exists_joint_modular_model (h : IsInvariantCoveringOn j E) :
    IsInvariantCoveringOn (blockDiagonal fun _ : ι => j) (blockDiagonal fun _ : ι => E) where
  square := by
    rw [← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
    simp only [h.square]
    rfl
  alternating := by
    rw [blockDiagonal_transpose, ← blockDiagonal_neg]
    simp only [h.alternating]
    rfl
  positive := by
    rw [blockDiagonal_transpose, blockDiagonal_map _ _ Int.cast_zero, ← blockDiagonal_mul]
    exact pos_def_block_diagonal_const h.positive
  matrix_sum_identity := by
    rw [det_blockDiagonal]
    exact IsUnit.prod_univ_iff.2 fun _ => h.matrix_sum_identity

end

private theorem IsInvariantCoveringOn.saturated_cancel_polynomial_smul (h : IsInvariantCoveringOn j E) {F Γ : Matrix κ κ ℤ} {d : ℕ} (hd : d ≠ 0)
    (hΓ : Γ ∈ integral_matrix_subring j) (hF : IsUnit F.det) (alt : Fᵀ = -F) (e : d • F = Γᵀ * E * Γ) : IsInvariantCoveringOn j F := by
  refine ⟨h.square, alt, ?_, hF⟩
  have dif_105 : Γ.det ≠ 0 := fun h0 => by
    have := congrArg det e
    rw [det_mul, h0, mul_zero, ← Nat.cast_smul_eq_nsmul ℤ, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hd)) hF.ne_zero this
  have hinj : Function.Injective (Γ.map ((↑) : ℤ → ℝ)).mulVec := by
    refine mulVec_injective_of_det_ne_zero ?_
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.2 dif_105
  have e' : (d : ℝ) • F.map ((↑) : ℤ → ℝ) = (Γ.map (↑))ᵀ * E.map (↑) * Γ.map (↑) := by
    ext a b
    have := congrArg (Int.cast : ℤ → ℝ) (congrFun₂ e a b)
    simpa [mul_apply] using this
  have hpos := (h.positive.conjTranspose_mul_mul_same hinj).smul (inv_pos.2 (Nat.cast_pos.2 hd.bot_lt : (0 : ℝ) < d))
  rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, mem_integral_subring_of_intertwining.1 hΓ, transpose_mul,
    mul_assoc jᵀ, mul_assoc jᵀ, ← e', Matrix.mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 hd)] at hpos

theorem real_matrix_bound_condition.uniform_integral_matrix_bound_1 {ι : Type} [Fintype ι] [DecidableEq ι] (h : IsInvariantCoveringOn j E) [StarRing (integral_matrix_subring j)]
    (hs : ∀ x : integral_matrix_subring j, E * (star x).1 = x.1ᵀ * E) (hN : real_matrix_bound_condition (blockDiagonal fun _ : ι => j) N) :
    uniform_field_bound (integral_matrix_subring j) ι N := by
  intro q hq
  let Ψ : Matrix ι ι (integral_matrix_subring j) → Matrix (κ × ι) (κ × ι) ℤ := fun x => exists_arithmetic_threshold (x.map (integral_matrix_subring j).subtype)
  have hP : IsInvariantCoveringOn (blockDiagonal fun _ : ι => j) (blockDiagonal fun _ : ι => E) := h.exists_joint_modular_model
  set D : Matrix (κ × ι) (κ × ι) ℤ := blockDiagonal fun _ : ι => E with hD
  have hmul : ∀ x y, Ψ (x * y) = Ψ x * Ψ y := fun x y => by simp only [Ψ, Matrix.map_mul, threshold_mul]
  have bounded_field_representation_one : Ψ 1 = 1 := by
    simp only [Ψ, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (flatten_diagonal_eq_block_diagonal 1).trans blockDiagonal_one
  have hmem : ∀ x, Ψ x ∈ integral_matrix_subring (blockDiagonal fun _ : ι => j) := fun x => block_mem_integral_subring_iff.2 fun i k => (x i k).2
  have h_loc_6437 : ∀ x, D * Ψ xᴴ = (Ψ x)ᵀ * D := fun x => by
    have e : (Ψ x)ᵀ = exists_arithmetic_threshold (of fun i k => (x k i).1ᵀ) := rfl
    rw [e, hD, ← flatten_diagonal_eq_block_diagonal, ← threshold_mul, ← threshold_mul]
    congr 1
    ext1 i k
    rw [diagonal_mul, mul_diagonal]
    exact hs (x k i)
  obtain ⟨a, b, hab, U, hU, e⟩ := hN (fun k => D * Ψ (q k)) fun k => by
    obtain ⟨hu, hh, d, γ, hd, e⟩ := hq k
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    refine hP.saturated_cancel_polynomial_smul hd (hmem γ) ?_ ?_ ?_
    · rw [det_mul]
      refine hP.matrix_sum_identity.mul (IsUnit.of_mul_eq_one (Ψ y).det ?_)
      rw [← det_mul, ← hmul, hy, bounded_field_representation_one, det_one]
    · rw [transpose_mul, hP.alternating, Matrix.mul_neg, ← h_loc_6437, hh]
    · rw [← h_loc_6437, mul_assoc, ← hmul, ← e, ← mul_smul_comm]
      rfl
  obtain ⟨M, rfl⟩ := block_flatten_bijective.2 U
  let u : Matrix ι ι (integral_matrix_subring j) := of fun i k => ⟨M i k, block_mem_integral_subring_iff.1 hU i k⟩
  refine ⟨a, b, hab, u, ?_⟩
  rw [show exists_arithmetic_threshold M = Ψ u from rfl, ← mul_assoc, ← h_loc_6437, mul_assoc, mul_assoc, ← hmul, ← hmul,
    ((isUnit_iff_isUnit_det D).2 hP.matrix_sum_identity).mul_right_inj, ← mul_assoc] at e
  exact map_injective Subtype.val_injective (block_flatten_bijective.1 e)

end NumberFieldEmbeddings_1
