module

public import P.EffectiveCosetBound_M43313

@[expose] public section

noncomputable section

namespace w_arith.AmpleCotangent_1.PolynomialHeights

open MvPolynomial Finset

abbrev bounded_finsupp_multiindices (n N : ℕ) : Finset (Fin n →₀ ℕ) := finsuppAntidiag univ N

lemma coe_degree_indices (n N : ℕ) :
    (bounded_finsupp_multiindices n N : Set (Fin n →₀ ℕ)) = {μ | μ.degree = N} := by
  ext μ
  simp [Finsupp.degree_eq_sum]

def homogeneous_monomial_basis (K : Type) [Field K] (n N : ℕ) :
    Module.Basis (bounded_finsupp_multiindices n N : Set (Fin n →₀ ℕ)) K (homogeneousSubmodule (Fin n) K N) :=
  Finsupp.basisSingleOne.map
    ((AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) _).symm ≪≫ₗ
      LinearEquiv.ofEq _ _ (by rw [homogeneousSubmodule_eq_finsupp_supported, coe_degree_indices]))

lemma coe_homogeneous_monomial (K : Type) [Field K] (n N : ℕ) (μ : (bounded_finsupp_multiindices n N : Set (Fin n →₀ ℕ))) :
    (homogeneous_monomial_basis K n N μ : MvPolynomial (Fin n) K) = monomial (μ : Fin n →₀ ℕ) 1 := by
  ext m
  simp only [homogeneous_monomial_basis, coeff_monomial, AddMonoidAlgebra.supportedEquivFinsupp]
  simp
  rw [Finsupp.supportedEquivFinsupp_symm_single, Finsupp.single_apply]

lemma subst_diagonal_monomial {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (μ : Fin n →₀ ℕ) :
    subst (Matrix.diagonal d) (monomial μ (1 : K)) = C (∏ i, d i ^ μ i) * monomial μ 1 := by
  have h : (fun i => ∑ j, C (Matrix.diagonal d i j) * X j) = fun i => C (d i) * (X i : MvPolynomial (Fin n) K) := by
    funext i
    simp [Matrix.diagonal_apply, apply_ite C, ite_mul]
  simp [subst, h, monomial_eq, Finsupp.prod_fintype, mul_pow, Finset.prod_mul_distrib]

lemma homogeneous_action_diagonal_monomial {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (N : ℕ)
    (μ : (bounded_finsupp_multiindices n N : Set (Fin n →₀ ℕ))) :
    homogeneous_matrix_action (Matrix.diagonal d) N (homogeneous_monomial_basis K n N μ) =
      (∏ i, d i ^ (μ : Fin n →₀ ℕ) i) • homogeneous_monomial_basis K n N μ := by
  apply Subtype.ext
  change subst (Matrix.diagonal d) (homogeneous_monomial_basis K n N μ : MvPolynomial (Fin n) K) = _
  rw [Submodule.coe_smul, coe_homogeneous_monomial, subst_diagonal_monomial, smul_eq_C_mul]

lemma det_homogeneous_action_diagonal {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (N : ℕ) :
    LinearMap.det (homogeneous_matrix_action (Matrix.diagonal d) N) = ∏ i, d i ^ ∑ μ ∈ bounded_finsupp_multiindices n N, μ i := by
  classical
  have hM : LinearMap.toMatrix (homogeneous_monomial_basis K n N) (homogeneous_monomial_basis K n N) (homogeneous_matrix_action (Matrix.diagonal d) N) =
      Matrix.diagonal fun μ : (bounded_finsupp_multiindices n N : Set (Fin n →₀ ℕ)) => ∏ i, d i ^ (μ : Fin n →₀ ℕ) i := by
    ext μ ν
    rw [LinearMap.toMatrix_apply, homogeneous_action_diagonal_monomial, map_smul, Module.Basis.repr_self,
      Matrix.diagonal_apply, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases h : μ = ν
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← LinearMap.det_toMatrix (homogeneous_monomial_basis K n N), hM, Matrix.det_diagonal, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_coe_sort (bounded_finsupp_multiindices n N) fun μ => μ i

lemma sum_exponents_eq (n N : ℕ) (i j : Fin n) :
    ∑ μ ∈ bounded_finsupp_multiindices n N, μ i = ∑ μ ∈ bounded_finsupp_multiindices n N, μ j := by
  have hmem : ∀ μ ∈ bounded_finsupp_multiindices n N, Finsupp.equivMapDomain (Equiv.swap i j) μ ∈ bounded_finsupp_multiindices n N := by
    intro μ hμ
    simp only [mem_finsuppAntidiag, subset_univ, and_true] at hμ ⊢
    rw [← hμ]
    exact Equiv.sum_comp (Equiv.swap i j).symm μ
  refine Finset.sum_nbij' (fun μ => Finsupp.equivMapDomain (Equiv.swap i j) μ)
    (fun μ => Finsupp.equivMapDomain (Equiv.swap i j) μ) hmem hmem ?_ ?_ ?_
  · intro μ _
    ext k
    simp [Finsupp.equivMapDomain_apply]
  · intro μ _
    ext k
    simp [Finsupp.equivMapDomain_apply]
  · intro μ _
    simp [Finsupp.equivMapDomain_apply]

lemma mul_sum_exponents_eq (n N : ℕ) (i : Fin n) :
    n * ∑ μ ∈ bounded_finsupp_multiindices n N, μ i = N * #(bounded_finsupp_multiindices n N) := by
  calc n * ∑ μ ∈ bounded_finsupp_multiindices n N, μ i = ∑ j, ∑ μ ∈ bounded_finsupp_multiindices n N, μ j := by
        simp [sum_exponents_eq n N _ i]
    _ = ∑ μ ∈ bounded_finsupp_multiindices n N, ∑ j, μ j := Finset.sum_comm
    _ = ∑ μ ∈ bounded_finsupp_multiindices n N, N :=
        Finset.sum_congr rfl fun μ hμ => (mem_finsuppAntidiag.1 hμ).1
    _ = N * #(bounded_finsupp_multiindices n N) := by simp [mul_comm]

theorem homogeneous_action_det_formula : multivariate_polynomial_condition_81 := by
  intro K _ n N d
  have hD : Module.finrank K (homogeneousSubmodule (Fin n) K N) = #(bounded_finsupp_multiindices n N) := by
    rw [Module.finrank_eq_card_basis (homogeneous_monomial_basis K n N)]
    simp
  rw [det_homogeneous_action_diagonal, hD, ← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm, mul_sum_exponents_eq]

end w_arith.AmpleCotangent_1.PolynomialHeights
