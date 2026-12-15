import P.RelationTermWeight_M43982

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace polynomial_expansion_condition

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem meb_100 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) : Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans hγ

theorem weight_single_galois_label (m : ℕ) (v : RelationTerm (exponent_vector 2 (m + 1))) (k : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, exists_monic_division_degree_bound]
  congr 1
  simp only [exponent_vector, pow_succ]
  field_simp

theorem eval_monomial_mem_weight_filtration (m : ℕ) (x : WittCoordinateLift p (Fin 2) (Pol_101 K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_filtration_1 p dep K ω (Λ * p ^ j / p ^ m)) (a : Mat_100 (exponent_vector 2 (m + 1))) :
    ev K (exponent_vector 2 (m + 1)) x (monomial a 1) ∈ weight_filtration_1 p dep K ω (Λ * finrank_adjoin_le_card_of_galois_labels p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, finrank_adjoin_le_card_of_galois_labels, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have wed_100 : ev K (exponent_vector 2 (m + 1)) x (X v) ∈ weight_filtration_1 p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 wed_100 k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [support_partial_degree_add, weight_single_galois_label]
    refine meb_100 (le_of_eq ?_) h
    ring

theorem eval_mem_weight_filtration (m : ℕ) (x : WittCoordinateLift p (Fin 2) (Pol_101 K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_filtration_1 p dep K ω (Λ * p ^ j / p ^ m)) (Q : Pol_101 K (exponent_vector 2 (m + 1)))
    (hQ : Q ∈ weight_filtration_1 p _ K 1 δ) : ev K (exponent_vector 2 (m + 1)) x Q ∈ weight_filtration_1 p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (meb_100 (mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hQ a ha) hΛ) (eval_monomial_mem_weight_filtration m x Λ hx a))

end polynomial_expansion_condition

open polynomial_expansion_condition in
theorem polynomial_expansion_condition_holds_1 : polynomial_expansion_condition := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := mul_mem_weight_filtration_add_2
    (eval_mem_weight_filtration m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (derivative_mem_weight_filtration_2 I hP))
    (eval_mem_weight_filtration m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (mem_iff_support_weight_le.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
