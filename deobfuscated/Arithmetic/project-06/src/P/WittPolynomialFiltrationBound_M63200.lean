import P.WittMonomialEvaluationCondition_M04642
import P.InitialTermMemWeightFiltration_M31552

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ConstantTuple_1

namespace monomial_evaluation_membership
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
theorem witt_polynomial_filtration_bound [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type} {u : σ → WittVector p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) n T) γ m (u i))
    {P : MvPolynomial σ (witt_vector_ring p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) n T) (e * γ) m (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun a ha => ?_
  have height_bound_prod : ∀ s : Finset σ, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ideal_morphism_transport (by push_cast; ring)
  have hc : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) n T) 0 m (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _
  refine (hc.mul (height_bound_prod a.support)).mono (MultivariatePolynomials_1.polynomial_filtration_monotone_2 (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem transformed_monomial_mem_filtration {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (witt_vector_ring p)) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : Mat_100 (fun _ : κ => n)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (witt_polynomial_lift p n ρ) (monomial B 1) ∈
      weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k * finrank_adjoin_le_card_of_galois_labels p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) Finset.univ) 1 m
      (exists_universal_support_polynomial p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) l) := fun l => by
    have h := witt_coeff_universal_support (p := p) (dep := fun _ : ι => m + 1) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (witt_polynomial_lift p (m + 1) ρ c) := fun c => by
    have h := witt_polynomial_filtration_bound zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : PrimeLocalAnalysis.padic_matrix_set_transform p)) ∈ weight_filtration_1 p (fun _ : κ => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (finrank_adjoin_le_card_of_galois_labels p 1 B) := by
    refine mem_iff_support_weight_le.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact MultivariatePolynomials_1.witt_coefficient_weight_bound (fun _ => le_rfl) hz hA

end monomial_evaluation_membership

theorem monomial_eval_mem : monomial_evaluation_membership := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact initial_term_mem_weight_filtration (mem_weight_filtration_of_total_degree_le hn _ h1)
  · intro B
    exact initial_term_mem_weight_filtration (monomial_evaluation_membership.transformed_monomial_mem_filtration ρ hρ hn B)

end w_arith.AllDegreesForm_1.DifferentialHypotheses
