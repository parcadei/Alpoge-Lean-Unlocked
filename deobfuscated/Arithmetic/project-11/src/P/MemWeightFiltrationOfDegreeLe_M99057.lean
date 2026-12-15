import P.NumberFieldPolynomialProperty_M87160
import P.WeightSingle_M81211
import P.HermitianPairingEqTwiceNormSq_M04901
import P.DisjointAverageNormDistBounds_M58801

section

noncomputable section
namespace ExplicitBounds_1.ArithmeticGrowth
open scoped NNReal BigOperators
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {ι κ φ : Type} {n s : ℕ} {p : ℕ} [Fact p.Prime]

private theorem padic_atlas_map_filtered {γ : ℝ} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n}
    (hQ : Q ∈ weight_filtration_1 p _ _ 1 γ) :
    padic_atlas_map (κ := κ) (φ := φ) (s := s) p n Q ∈ weight_filtration_1 p (finite_ball_iteration_bound ι κ φ n s) _ 1 γ :=
  MultivariatePolynomials_1.rename_mem_weight_filtration (dep := finite_ball_iteration_bound ι κ φ n s) (φ := Sum.inl) (fun _ => rfl) hQ

private theorem mem_weight_filtration_of_degree_le [Finite ι] (hn : 0 < n) {k : ℕ} {P : MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p)}
    (hP : P.totalDegree ≤ k) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) P ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
  classical
  cases nonempty_fintype ι
  rw [← sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => mem_iff_support_weight_le.2 fun a ha => ?_
  rw [mem_weighted_polynomial_subspace_iff.1 (homogeneous_transform_mem (fun _ => hn) (homogeneousComponent_isHomogeneous δ P)) a ha]
  exact_mod_cast (Finset.mem_range_succ_iff.1 hδ).trans hP

private theorem eval_monomial_mem [Finite ι] [Finite κ] (ρ : κ → MvPolynomial ι ℤ) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n) (B : Mat_100 fun _ : κ => n) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n)
        (fun c => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c)) (monomial B 1) ∈
      weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k * finrank_adjoin_le_card_of_galois_labels p 1 B) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu (l : ι) : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) Finset.univ)
      1 m (exists_universal_support_polynomial p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) l) := by
    simpa using witt_coeff_universal_support (p := p) (dep := fun _ : ι => m + 1) (K := PrimeLocalAnalysis.padic_matrix_set_transform p)
      (n := m + 1) Finset.univ l m
  have hz (c : κ) : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) Finset.univ)
      (k : ℤ) m (aeval (exists_universal_support_polynomial p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c)) := by
    simpa using number_field_polynomial_property.witt_coefficient_condition_aeval (MultivariatePolynomials_1.polynomial_filtration_monotone_2 (p := p)) zero_le_one hu (hρ c)
  refine MultivariatePolynomials_1.witt_coefficient_weight_bound (fun _ => le_rfl) hz (mem_iff_support_weight_le.2 fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

theorem polynomial_relation_criterion_2 : polynomial_weight_condition := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  refine ⟨fun j hj f => padic_atlas_map_filtered (mem_weight_filtration_of_degree_le hn ?_),
    fun B => padic_atlas_map_filtered (eval_monomial_mem ρ hρ hn B)⟩
  exact (Finset.sup_mono (support_map_subset _ _)).trans (hu j hj f)

end ExplicitBounds_1.ArithmeticGrowth
