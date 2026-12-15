import P.PresentationSupportRestriction_M31103
import P.CoefficientNormEstimate_M19542
import P.EvalProductCoeffRelation_M08029

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.ModularMatrix_1
open Matrix
open scoped Kronecker
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem block_diagonal_const_eq_kronecker_one {R : Type} [CommRing R] {m n : Type} (A : Matrix m n R) :
    blockDiagonal (fun _ : κ => A) = A ⊗ₖ (1 : Matrix κ κ R) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [blockDiagonal_apply, one_apply, mul_ite]

theorem embedding_eq_block_diagonal_submatrix {R : Type} [CommRing R] {μ m : Type} [Fintype μ] [DecidableEq μ] [Fintype m] [DecidableEq m]
    (e : μ ≃ m × κ) (A : Matrix m m R) : finite_scale_index.ClosedProjectiveEmbedding.det_linear_evaluations_eq_det_mul_det e R A = (blockDiagonal fun _ : κ => A).submatrix e e := by
  rw [finite_scale_index.ClosedProjectiveEmbedding.det_transform_identity, block_diagonal_const_eq_kronecker_one]

theorem mul_submatrix_cols {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (c : o → n) : X * Y.submatrix id c = (X * Y).submatrix id c := submatrix_mul_equiv X Y id (Equiv.refl m) c

theorem submatrix_rows_mul_1 {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) : X.submatrix r id * Y = (X * Y).submatrix r id := submatrix_mul_equiv X Y r (Equiv.refl m) id

theorem submatrix_mul_submatrix {R : Type} [Semiring R] {l m n o p : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) (c : p → n) : X.submatrix r id * Y.submatrix id c = (X * Y).submatrix r c :=
  submatrix_mul_equiv X Y r (Equiv.refl m) c

theorem local_parameter_block_diagonal {R : Type} [Ring R] {n o : Type} (a : Matrix ι n ℤ) (c : o → n × κ) :
    local_parameter R ((blockDiagonal fun _ : κ => a).submatrix id c) = (blockDiagonal fun _ : κ => local_parameter R a).submatrix id c := by
  ext; simp only [local_parameter, map_apply, submatrix_apply, blockDiagonal_apply, id]; split_ifs <;> simp

theorem pow (k : Equ_100) (L : DerivationEmbeddingInvariance (ThetaLevelHypotheses k) ι) (hm : CompatibleLevelCorrespondences k L) : CompatibleLevelCorrespondences k (L.pow κ) := by
  obtain ⟨h, τ, E, φ, hh, hs, hE, blo_104, hj, hρ⟩ := hm
  let ε : Fin (4 * card (ι × κ)) ≃ Fin h × κ :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, hh, mul_assoc])
  obtain ⟨hs', hcx⟩ := finite_scale_index.ClosedProjectiveEmbedding.derivative_equivariant ε hs
  refine ⟨_, finite_scale_index.ClosedProjectiveEmbedding.det_linear_evaluations_eq_det_mul_det ε ℂ τ, blockDiagonal fun _ : κ => E,
    fun i => (blockDiagonal fun _ : κ => φ i).submatrix id (finite_scale_index.ClosedProjectiveEmbedding.eval_product_coeff_relation ε), rfl, hs', ?_, ?_, ?_, ?_⟩
  · rw [blockDiagonal_transpose]; simp only [hE]; exact blockDiagonal_neg _
  · rw [← finite_scale_index.ClosedProjectiveEmbedding.reindex_symplectic_form ε ℚ, ← blo_104, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [embedding_eq_block_diagonal_submatrix, local_parameter_block_diagonal, transpose_submatrix, blockDiagonal_transpose, submatrix_rows_mul_1, submatrix_mul_submatrix]
    simp only [blockDiagonal_mul]
  · intro i
    have hp : (L.pow κ).j = blockDiagonal fun _ : κ => L.j := rfl
    dsimp only; rw [hp]
    rw [hcx, embedding_eq_block_diagonal_submatrix, local_parameter_block_diagonal, Matrix.mul_neg, submatrix_mul_equiv, mul_submatrix_cols]
    simp only [← blockDiagonal_mul]
    have hk : (fun _ : κ => L.j * local_parameter ℝ (φ i)) = -(fun _ : κ => local_parameter ℝ (φ i) * SiegelGeometry.complex_of_rooted_direction_system τ) :=
      funext fun _ => by rw [← hj i, Matrix.mul_neg]; rfl
    rw [hk, blockDiagonal_neg]; rfl
  · intro σ
    obtain ⟨u, ⟨u', hM, hr⟩, hu⟩ := hρ σ
    refine ⟨finite_scale_index.ClosedProjectiveEmbedding.det_linear_evaluations_eq_det_mul_det (finite_scale_index.ClosedProjectiveEmbedding.eval_product_coeff_relation ε) compatible_residues u, ⟨fun N => finite_scale_index.ClosedProjectiveEmbedding.det_linear_evaluations_eq_det_mul_det (finite_scale_index.ClosedProjectiveEmbedding.eval_product_coeff_relation ε) ℤ (u' N),
      finite_scale_index.ClosedProjectiveEmbedding.coordinate_derivative_equivariance ε SiegelGeometry.coefficient_norm_estimate hM, fun N => ?_⟩, fun i => ?_⟩
    · show (finite_scale_index.ClosedProjectiveEmbedding.det_linear_evaluations_eq_det_mul_det _ compatible_residues u).map (fun x : compatible_residues => x.1 N) = (finite_scale_index.ClosedProjectiveEmbedding.det_linear_evaluations_eq_det_mul_det _ ℤ (u' N)).map (Int.cast : ℤ → ZMod (N : ℕ))
      rw [finite_scale_index.ClosedProjectiveEmbedding.map_coordinate_derivative_equivariant (finite_scale_index.ClosedProjectiveEmbedding.eval_product_coeff_relation ε) (fun x : compatible_residues => x.1 N) rfl u, finite_scale_index.ClosedProjectiveEmbedding.map_coordinate_derivative_equivariant (finite_scale_index.ClosedProjectiveEmbedding.eval_product_coeff_relation ε) _ Int.cast_zero (u' N)]
      exact congrArg (finite_scale_index.ClosedProjectiveEmbedding.det_linear_evaluations_eq_det_mul_det (finite_scale_index.ClosedProjectiveEmbedding.eval_product_coeff_relation ε) (ZMod (N : ℕ))) (hr N)
    · have hp : (L.pow κ).ρ σ = blockDiagonal fun _ : κ => L.ρ σ := rfl
      dsimp only; rw [hp]
      rw [embedding_eq_block_diagonal_submatrix, local_parameter_block_diagonal, submatrix_mul_equiv, mul_submatrix_cols]
      simp only [← blockDiagonal_mul, hu i]

end TorsionPoints_1.P.ModularMatrix_1

theorem TorsionPoints_1.P.residue_matrix_of_polynomial_condition (int_matrix_to_rat : TorsionPoints_1.multivariate_polynomial_condition_3) : TorsionPoints_1.residue_matrix_hypothesis := fun k _ _ _ _ _ _ L =>
  ⟨fun L' hi hm => TorsionPoints_1.P.ModularMatrix_1.compatible_level_correspondences_transfer int_matrix_to_rat k L L' hi hm, TorsionPoints_1.P.ModularMatrix_1.pow k L⟩
