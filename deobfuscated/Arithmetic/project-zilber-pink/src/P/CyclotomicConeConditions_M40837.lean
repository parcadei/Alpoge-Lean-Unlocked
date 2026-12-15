module
public import P.FramedConeData_M42305

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

structure FramedConeData.CyclotomicConeConditions {g M : ℕ} (T : FramedConeData g M) : Prop where
  phi_eq_cyclotomic : T.Φ = Polynomial.cyclotomic (8 * M ^ 2) ℤ
  inv_sqrt_one_add_sq_mem : ∀ σ : Der_100 g 2 → Der_100 g M, derivation_index_compatibility σ → rank_reindex_matrix M σ ≠ 0 →
    ∃ k, T.ρ (T.ch k) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ).1
  exists_int_mul_mem : ∀ f : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, T.ch T.k₂ * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁} →
    ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁}

end w_arith.AbelianHeights_1
