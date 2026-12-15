import P.ExistsUniformRelationBounds_M72764
import P.WeightSingle_M81211
import P.HermitianPairingEqTwiceNormSq_M04901
import P.DisjointAverageNormDistBounds_M58801

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section h_arg_2421
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem initial_term_embedding_domain :
    exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n =
      rename (MultivariatePolynomials_1.map_val_1 (h_loc_2562 := fun _ : ι => n) (dep := summand_degree ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl

theorem initial_term_mem_weight_filtration {γ : ℝ} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n)} (hQ : Q ∈ weight_filtration_1 p _ _ 1 γ) :
    exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p n Q ∈ weight_filtration_1 p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ := by
  rw [initial_term_embedding_domain]
  exact MultivariatePolynomials_1.rename_mem_weight_filtration _ hQ

theorem mem_weight_filtration_of_total_degree_le (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (hP : P.totalDegree ≤ k) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) P ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := homogeneous_transform_mem (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [mem_weighted_polynomial_subspace_iff.1 h a ha]
  have h_le_3772 : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast h_le_3772

end h_arg_2421

end w_arith.ConstantTuple_1
