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

theorem mem_weight_filtration_of_total_degree_le (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p)) (hP : P.totalDegree ≤ k) :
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

theorem padic_transform_support_bound (ρ : κ → MvPolynomial ι ℤ) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n)
    (B : Mat_100 (fun _ : κ => n)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (fun c => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c))
      (monomial B 1) ∈ weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k * finrank_adjoin_le_card_of_galois_labels p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) Finset.univ) 1 m
      (exists_universal_support_polynomial p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) l) := fun l => by
    have h := witt_coeff_universal_support (p := p) (dep := fun _ : ι => m + 1) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (aeval (exists_universal_support_polynomial p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c)) := fun c => by
    have h := number_field_polynomial_property.witt_coefficient_condition_aeval (MultivariatePolynomials_1.polynomial_filtration_monotone_2 (p := p)) zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : PrimeLocalAnalysis.padic_matrix_set_transform p)) ∈ weight_filtration_1 p (fun _ : κ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (finrank_adjoin_le_card_of_galois_labels p 1 B) := by
    refine mem_iff_support_weight_le.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact MultivariatePolynomials_1.witt_coefficient_weight_bound (fun _ => le_rfl) hz hA

end h_arg_2421

theorem mixed_polynomial_estimate : uniform_polynomial_relation_condition := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  constructor
  · intro j hj f
    have h0 : (MvPolynomial.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) (u j f)).support ⊆ (u j f).support :=
      support_map_subset _ _
    have h1 : (MvPolynomial.map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) (u j f)).totalDegree ≤ k := by
      refine le_trans ?_ (hu j hj f)
      unfold totalDegree
      exact Finset.sup_mono h0
    exact initial_term_mem_weight_filtration (mem_weight_filtration_of_total_degree_le hn _ h1)
  · intro B
    exact initial_term_mem_weight_filtration (padic_transform_support_bound ρ hρ hn B)

end w_arith.ConstantTuple_1
