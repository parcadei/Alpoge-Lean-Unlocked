import P.EncodingSizeBounds_M89925

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ)
  [Fact p.Prime] (N : ℝ)

variable (n) in
def extend_relation_term (i : Fin s) (v : RelationTerm (fun _ : ι => n)) : RelationTerm (summand_degree ι κ φ n s) :=
  ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def summand_algebra_map (i : Fin s) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (summand_degree ι κ φ n s) :=
  rename (extend_relation_term (κ := κ) (φ := φ) n i)
def summand_level_hypotheses : WittCoordinateLift p (CompatibleLevelOperators ι κ φ s) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s)) :=
  exists_universal_support_polynomial p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
def exists_uniform_relation_bounds (i : Fin s) : WittCoordinateLift p ι (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s)) :=
  fun l => summand_level_hypotheses (κ := κ) (φ := φ) (n := n) p (.inl l) - summand_level_hypotheses (κ := κ) (φ := φ) (n := n) p
      (.inr (.inr (.inr (.inl (i, l)))))
end

end w_arith.ConstantTuple_1
