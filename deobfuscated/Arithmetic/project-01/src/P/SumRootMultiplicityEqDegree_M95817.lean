import P.ResidueMatrixCondition_M90018
import P.EvalProductCoeffRelation_M42935
set_option autoImplicit false

namespace TorsionPoints_1.P
open Matrix SiegelGeometry ResidueMatrix
theorem sum_root_multiplicity_eq_degree : residue_matrix_condition := by
  rintro k ι κ _ _ _ _ L L' ⟨g, τ, E, φ, d, s, a, j, c, m⟩ ⟨g', τ', E', φ', d', s', a', j', c', m'⟩
  have z : ∀ (R : Type) [CommRing R] i, local_parameter R (block_diagonal_adjoint (.refl _) (eval_product_coeff_relation finSumFinEquiv) (φ i) (φ' i)) = block_diagonal_adjoint _ _ (local_parameter R (φ i)) (local_parameter R (φ' i)) :=
    fun R _ i => map_block_diagonal_adjoint _ _ _ _ Int.cast_zero
  refine ⟨g + g', block_diagonal_adjoint finSumFinEquiv finSumFinEquiv τ τ', block_diagonal_adjoint (.refl _) (.refl _) E E', fun i => block_diagonal_adjoint (.refl _) (eval_product_coeff_relation finSumFinEquiv) (φ i) (φ' i),
    by rw [Fintype.card_sum, mul_add, d, d'], exists_combined_theta_data _ s s', by rw [transpose_block_diagonal_adjoint, a, a', neg_block_diagonal_adjoint], ?_, fun i => ?_, fun σ => ?_⟩
  · simp only [block_adjoint_symplectic_form (finSumFinEquiv (m := g) (n := g')), ← j, ← j', z, transpose_block_diagonal_adjoint, block_diagonal_adjoint_mul, Fin.sum_univ_eight, block_adjoint_add]
  · rw [z, exists_linear_matrix_bound _ s s', neg_block_diagonal_adjoint, block_diagonal_adjoint_mul, c, c', ← block_diagonal_adjoint_mul _ (.refl _)]; rfl
  obtain ⟨⟨u, ⟨w, p, q⟩, r⟩, u', ⟨w', p', q'⟩, r'⟩ := And.intro (m σ) (m' σ)
  exact ⟨block_diagonal_adjoint (eval_product_coeff_relation finSumFinEquiv) (eval_product_coeff_relation finSumFinEquiv) u u', ⟨_, sum_abs_log_finite_places_le _ p p', fun N => (map_block_diagonal_adjoint _ _ _ _ rfl).trans
    ((congrArg₂ _ (q N) (q' N)).trans (map_block_diagonal_adjoint _ _ _ _ Int.cast_zero).symm)⟩, fun i => by rw [z, block_diagonal_adjoint_mul, r, r', ← block_diagonal_adjoint_mul _ (.refl _)]; rfl⟩
end TorsionPoints_1.P
