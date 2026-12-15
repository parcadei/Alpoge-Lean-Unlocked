import Mathlib
import P.ResidueMatrixCondition_M90018

set_option autoImplicit false

namespace TorsionPoints_1.P.lie_compatibility_transfer
open TorsionPoints_1 Matrix
open scoped Kronecker

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem homogeneous_eval_iff_sum_products_1 {L : DerivationEmbeddingInvariance Γ ι} {L' : DerivationEmbeddingInvariance Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ (local_parameter ℝ a * L.j = L'.j * local_parameter ℝ a ∧ ∀ s ∈ Δ, local_parameter compatible_residues a * L.ρ s = L'.ρ s * local_parameter compatible_residues a) := Iff.rfl

theorem orthogonality_via_intertwining {L : DerivationEmbeddingInvariance Γ ι} {L' : DerivationEmbeddingInvariance Γ κ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' ⊥ ↔ local_parameter ℝ a * L.j = L'.j * local_parameter ℝ a := by
  rw [homogeneous_eval_iff_sum_products_1]
  refine ⟨And.left, fun h => ⟨h, fun s hs => ?_⟩⟩
  rw [Subgroup.mem_bot.1 hs, map_one, map_one, Matrix.mul_one, Matrix.one_mul]

theorem local_parameter_nsmul {R : Type} [Ring R] (n : ℕ) (a : Matrix κ ι ℤ) : local_parameter R (n • a) = n • local_parameter R a := by
  ext; simp

theorem local_parameter_one_1 {R : Type} [Ring R] : local_parameter R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrix_reduction_mul_inv (L : DerivationEmbeddingInvariance Γ ι) (s : Γ) : L.ρ s * L.ρ s⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem matrix_nsmul_cancel {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n ℝ) (h : d • X = d • Y) : X = Y := by
  ext i j
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hd.ne') this

theorem residue_matrix_nsmul_cancel (int_matrix_to_rat : multivariate_polynomial_condition_3) {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n compatible_residues) (h : d • X = d • Y) :
    X = Y := by
  refine Matrix.ext fun i j => ?_
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply] at this
  refine sub_eq_zero.1 (int_matrix_to_rat.2.1 (d : ℤ) (X i j - Y i j) (by exact_mod_cast hd.ne') ?_)
  rw [smul_sub, Nat.cast_smul_eq_nsmul ℤ, Nat.cast_smul_eq_nsmul ℤ, this, sub_self]

theorem exists_integer_matrix_divisor (int_matrix_to_rat : multivariate_polynomial_condition_3) {m n : Type} (d : ℕ) (a : Matrix m n ℤ) (M : Matrix m n compatible_residues) (h : local_parameter compatible_residues a = d • M) :
    ∃ c : Matrix m n ℤ, a = d • c := by
  have hd : ∀ i j, (d : ℤ) ∣ a i j := fun i j => int_matrix_to_rat.2.2.2.1 d (a i j) (M i j) (by
    have := congr_fun (congr_fun h i) j
    simp only [local_parameter, Matrix.map_apply, Matrix.smul_apply] at this
    rw [Nat.cast_smul_eq_nsmul ℤ, ← this])
  choose c hc using hd
  exact ⟨of c, by ext i j; simp [hc i j]⟩

theorem lie_compatibility_of_inclusion (int_matrix_to_rat : multivariate_polynomial_condition_3) (L : DerivationEmbeddingInvariance Γ ι) (L' : DerivationEmbeddingInvariance Γ κ) (hI : bounded_trace_orthogonal_approximation L L') (hN : lie_subspace_compatible L' L') : lie_subspace_compatible L L := by
  obtain ⟨hcard, T, hT, δ, hδ, T', hT'⟩ := hI
  have hTT' : T * T' = δ • 1 := by
    have prime_bound_le : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
    have h1 : ((δ : ℚ)⁻¹ • local_parameter ℚ T') * local_parameter ℚ T = 1 := by
      rw [Matrix.smul_mul, ← local_parameter_mul, hT', local_parameter_nsmul, local_parameter_one_1, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ prime_bound_le, one_smul]
    have h2 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).1 h1
    rw [Matrix.mul_smul, ← local_parameter_mul] at h2
    have h3 : local_parameter ℚ (T * T') = local_parameter ℚ (δ • (1 : Matrix κ κ ℤ)) := by
      rw [local_parameter_nsmul, local_parameter_one_1, ← Nat.cast_smul_eq_nsmul ℚ, ← h2, smul_smul, mul_inv_cancel₀ prime_bound_le, one_smul]
    ext i j
    have := congr_fun (congr_fun h3 i) j
    exact Int.cast_injective (α := ℚ) (by simpa only [local_parameter, Matrix.map_apply] using this)
  have e1 : ∀ (R : Type) [Ring R], local_parameter R T' * local_parameter R T = δ • (1 : Matrix ι ι R) := fun R _ => by
    rw [← local_parameter_mul, hT', local_parameter_nsmul, local_parameter_one_1]
  have e2 : ∀ (R : Type) [Ring R], local_parameter R T * local_parameter R T' = δ • (1 : Matrix κ κ R) := fun R _ => by
    rw [← local_parameter_mul, hTT', local_parameter_nsmul, local_parameter_one_1]
  have pol_110 : local_parameter ℝ T * L.j = L'.j * local_parameter ℝ T := (homogeneous_eval_iff_sum_products_1.1 hT).1
  have polynomial_relation_iff : ∀ s, local_parameter compatible_residues T * L.ρ s = L'.ρ s * local_parameter compatible_residues T := fun s => (homogeneous_eval_iff_sum_products_1.1 hT).2 s (Subgroup.mem_top s)
  have h_le_8034 : local_parameter ℝ T' * L'.j = L.j * local_parameter ℝ T' := by
    apply matrix_nsmul_cancel δ hδ
    calc δ • (local_parameter ℝ T' * L'.j) = local_parameter ℝ T' * L'.j * (local_parameter ℝ T * local_parameter ℝ T') := by
          rw [e2, Matrix.mul_smul, Matrix.mul_one]
      _ = local_parameter ℝ T' * (local_parameter ℝ T * L.j) * local_parameter ℝ T' := by rw [pol_110]; simp only [Matrix.mul_assoc]
      _ = (local_parameter ℝ T' * local_parameter ℝ T) * L.j * local_parameter ℝ T' := by simp only [Matrix.mul_assoc]
      _ = δ • (L.j * local_parameter ℝ T') := by rw [e1, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  intro s a ha
  rw [orthogonality_via_intertwining] at ha
  have hb : T * a * T' ∈ Hom L' L' ⊥ := by
    rw [orthogonality_via_intertwining, local_parameter_mul, local_parameter_mul]
    simp only [Matrix.mul_assoc]
    rw [h_le_8034, ← Matrix.mul_assoc (local_parameter ℝ a), ha]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (local_parameter ℝ T) L.j, pol_110]
    simp only [Matrix.mul_assoc]
  obtain ⟨b', hb', hbs⟩ := hN s _ hb
  have h_loc_23758 := orthogonality_via_intertwining.1 hb'
  have key : local_parameter compatible_residues (T' * b' * T) * L.ρ s = (δ * δ) • (L.ρ s * local_parameter compatible_residues a) := by
    rw [local_parameter_mul, local_parameter_mul]
    calc local_parameter compatible_residues T' * local_parameter compatible_residues b' * local_parameter compatible_residues T * L.ρ s = local_parameter compatible_residues T' * (local_parameter compatible_residues b' * L'.ρ s) * local_parameter compatible_residues T := by
          simp only [Matrix.mul_assoc, polynomial_relation_iff]
      _ = local_parameter compatible_residues T' * (L'.ρ s * local_parameter compatible_residues (T * a * T')) * local_parameter compatible_residues T := by rw [hbs]
      _ = (local_parameter compatible_residues T' * (L'.ρ s * local_parameter compatible_residues T)) * local_parameter compatible_residues a * (local_parameter compatible_residues T' * local_parameter compatible_residues T) := by
          rw [local_parameter_mul, local_parameter_mul]; simp only [Matrix.mul_assoc]
      _ = (δ * δ) • (L.ρ s * local_parameter compatible_residues a) := by
          rw [← polynomial_relation_iff, ← Matrix.mul_assoc (local_parameter compatible_residues T'), e1 compatible_residues]
          simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have grading_compatibility_of_conjugation : local_parameter compatible_residues (T' * b' * T) = (δ * δ) • (L.ρ s * local_parameter compatible_residues a * L.ρ s⁻¹) := by
    calc local_parameter compatible_residues (T' * b' * T) = local_parameter compatible_residues (T' * b' * T) * (L.ρ s * L.ρ s⁻¹) := by rw [matrix_reduction_mul_inv, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, key, Matrix.smul_mul]
  obtain ⟨c, hc⟩ := exists_integer_matrix_divisor int_matrix_to_rat (δ * δ) _ _ grading_compatibility_of_conjugation
  have hc0 : local_parameter ℝ (T' * b' * T) * L.j = L.j * local_parameter ℝ (T' * b' * T) := by
    rw [local_parameter_mul, local_parameter_mul]
    simp only [Matrix.mul_assoc]
    rw [pol_110, ← Matrix.mul_assoc (local_parameter ℝ b'), h_loc_23758, Matrix.mul_assoc, ← Matrix.mul_assoc (local_parameter ℝ T'), h_le_8034]
    simp only [Matrix.mul_assoc]
  refine ⟨c, orthogonality_via_intertwining.2 ?_, ?_⟩
  · apply matrix_nsmul_cancel (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← local_parameter_nsmul, ← hc]
    exact hc0
  · apply residue_matrix_nsmul_cancel int_matrix_to_rat (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← key, hc, local_parameter_nsmul, Matrix.smul_mul]

theorem lie_compatibility_filtration_sum (L : DerivationEmbeddingInvariance Γ ι) (L' : DerivationEmbeddingInvariance Γ κ) (h1 : lie_subspace_compatible L L) (h2 : lie_subspace_compatible L L') (h3 : lie_subspace_compatible L' L) (h4 : lie_subspace_compatible L' L') :
    lie_subspace_compatible (L.pol_100 L') (L.pol_100 L') := by
  intro s a ha
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, a = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks a).symm⟩
  have hj : (L.pol_100 L').j = fromBlocks L.j 0 0 L'.j := rfl
  have hr : (L.pol_100 L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl
  rw [orthogonality_via_intertwining, hj] at ha
  simp only [local_parameter, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add] at ha
  rw [fromBlocks_inj] at ha
  obtain ⟨hA, hB, hC, hD⟩ := ha
  obtain ⟨A', hA', eA⟩ := h1 s A (orthogonality_via_intertwining.2 hA)
  obtain ⟨B', hB', eB⟩ := h3 s B (orthogonality_via_intertwining.2 hB)
  obtain ⟨C', hC', assemble_modular_levels⟩ := h2 s C (orthogonality_via_intertwining.2 hC)
  obtain ⟨D', hD', lie_derivation_defects⟩ := h4 s D (orthogonality_via_intertwining.2 hD)
  refine ⟨fromBlocks A' B' C' D', orthogonality_via_intertwining.2 ?_, ?_⟩
  · rw [hj]
    simp only [local_parameter, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨orthogonality_via_intertwining.1 hA', orthogonality_via_intertwining.1 hB', orthogonality_via_intertwining.1 hC', orthogonality_via_intertwining.1 hD'⟩
  · rw [hr]
    simp only [local_parameter, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨eA, eB, assemble_modular_levels, lie_derivation_defects⟩

section pow
variable {μ : Type} [Fintype μ] [DecidableEq μ]

def eval_sum_elim_eq_algebra_map_mul {R : Type} (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) : Matrix ι ι R := of fun k k' => X (k, p) (k', q)

theorem eq_of_projections_and_complement {R : Type} {X Y : Matrix (ι × μ) (ι × μ) R} (h : ∀ p q, eval_sum_elim_eq_algebra_map_mul X p q = eval_sum_elim_eq_algebra_map_mul Y p q) : X = Y := by
  ext ⟨i, p⟩ ⟨i', q⟩
  exact congr_fun (congr_fun (h p q) i) i'

theorem block_diagonal_mul_block {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    eval_sum_elim_eq_algebra_map_mul (blockDiagonal B * X) p q = B p * eval_sum_elim_eq_algebra_map_mul X p q := by
  ext i i'
  simp only [eval_sum_elim_eq_algebra_map_mul, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ite_mul]

theorem block_mul_block_diagonal {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    eval_sum_elim_eq_algebra_map_mul (X * blockDiagonal B) p q = eval_sum_elim_eq_algebra_map_mul X p q * B q := by
  ext i i'
  simp only [eval_sum_elim_eq_algebra_map_mul, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_ite]

theorem local_parameter_commutes {R : Type} [Ring R] (X : Matrix (ι × μ) (ι × μ) ℤ) (p q : μ) :
    eval_sum_elim_eq_algebra_map_mul (local_parameter R X) p q = local_parameter R (eval_sum_elim_eq_algebra_map_mul X p q) := by
  ext; rfl

theorem theta_power_block_diagonal (L : DerivationEmbeddingInvariance Γ ι) : (L.pow μ).j = blockDiagonal fun _ => L.j := rfl
theorem pow_representation_eq_block_diagonal (L : DerivationEmbeddingInvariance Γ ι) (s : Γ) : (L.pow μ).ρ s = blockDiagonal fun _ => L.ρ s := rfl

theorem lie_compatibility_pow (L : DerivationEmbeddingInvariance Γ ι) (h : lie_subspace_compatible L L) : lie_subspace_compatible (L.pow μ) (L.pow μ) := by
  intro s a ha
  rw [orthogonality_via_intertwining, theta_power_block_diagonal] at ha
  have hb : ∀ p q, ∃ b ∈ Hom L L ⊥, L.ρ s * local_parameter compatible_residues (eval_sum_elim_eq_algebra_map_mul a p q) = local_parameter compatible_residues b * L.ρ s := by
    intro p q
    refine h s _ (orthogonality_via_intertwining.2 ?_)
    have := congrArg (fun X => eval_sum_elim_eq_algebra_map_mul X p q) ha
    simpa only [block_mul_block_diagonal, block_diagonal_mul_block, local_parameter_commutes] using this
  choose b hb hbs using hb
  let a' : Matrix (ι × μ) (ι × μ) ℤ := fun x y => b x.2 y.2 x.1 y.1
  have h_loc_11788 : ∀ p q, eval_sum_elim_eq_algebra_map_mul a' p q = b p q := fun p q => by ext; rfl
  refine ⟨a', orthogonality_via_intertwining.2 ?_, ?_⟩
  · rw [theta_power_block_diagonal]
    refine eq_of_projections_and_complement fun p q => ?_
    rw [block_mul_block_diagonal, block_diagonal_mul_block, local_parameter_commutes, h_loc_11788]
    exact orthogonality_via_intertwining.1 (hb p q)
  · rw [pow_representation_eq_block_diagonal]
    refine eq_of_projections_and_complement fun p q => ?_
    rw [block_mul_block_diagonal, block_diagonal_mul_block, local_parameter_commutes, local_parameter_commutes, h_loc_11788]
    exact hbs p q

theorem generated_degree_bound_pow (χ : Γ → compatible_residues) (L : DerivationEmbeddingInvariance Γ ι) (h : GeneratedDegreeBound χ L) : GeneratedDegreeBound χ (L.pow μ) := by
  obtain ⟨E, hj, ⟨hE, hpos⟩, hs⟩ := h
  refine ⟨blockDiagonal fun _ => E, ?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [theta_power_block_diagonal, ← blockDiagonal_mul, hj]
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q <;> by_cases hi : i = i' <;> simp [blockDiagonal_apply, Matrix.one_apply, hp, hi]
  · have hle_121 : ∀ i i', E i' i = -E i i' := fun i i' => by
      simpa using congr_fun (congr_fun hE i) i'
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q
    · subst hp; simpa [blockDiagonal_apply] using hle_121 i i'
    · simp [blockDiagonal_apply, hp, Ne.symm hp]
  · have e : (L.pow μ).jᵀ * (blockDiagonal fun _ : μ => E).map (Int.cast : ℤ → ℝ) =
        (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) ⊗ₖ (1 : Matrix μ μ ℝ) := by
      rw [theta_power_block_diagonal, blockDiagonal_transpose, blockDiagonal_map _ _ Int.cast_zero, ← blockDiagonal_mul]
      ext ⟨i, p⟩ ⟨i', q⟩
      by_cases hp : p = q <;> simp [blockDiagonal_apply, kroneckerMap_apply, Matrix.one_apply, hp]
    rw [e]
    exact hpos.kronecker PosDef.one
  · have hm : local_parameter compatible_residues (blockDiagonal fun _ : μ => E) = blockDiagonal fun _ => local_parameter compatible_residues E :=
      blockDiagonal_map _ _ Int.cast_zero
    rw [hm, pow_representation_eq_block_diagonal, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_smul]
    congr 1
    funext p
    exact hs s

end pow
end
end TorsionPoints_1.P.lie_compatibility_transfer

theorem TorsionPoints_1.P.lie_compatibility_of_polynomial_and_modular (int_matrix_to_rat : TorsionPoints_1.multivariate_polynomial_condition_3) (h_arg_11982 : TorsionPoints_1.residue_matrix_condition_6) : TorsionPoints_1.lie_compatibility_transfer := by
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨TorsionPoints_1.P.lie_compatibility_transfer.lie_compatibility_of_inclusion int_matrix_to_rat L L', TorsionPoints_1.P.lie_compatibility_transfer.lie_compatibility_filtration_sum L L',
    fun μ _ _ => ⟨TorsionPoints_1.P.lie_compatibility_transfer.lie_compatibility_pow L, fun χ => TorsionPoints_1.P.lie_compatibility_transfer.generated_degree_bound_pow χ L⟩⟩
