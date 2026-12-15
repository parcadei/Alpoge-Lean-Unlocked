module
public import P.RelationTermWeight_M43982

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace polynomial_substitution_condition

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem mem_binary_padic_weight_filtration_of_le {γ γ' : ℝ} (h : γ ≤ γ') {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) :
    Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem prod_pow_mem_weight_filtration_1 {σ : Type} (s : Finset σ) (f : σ → Pol_101 K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ weight_filtration_1 p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ weight_filtration_1 p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_filtration_4 (p := p) (ω := ω) (γ := 0) (Q := (0 : Pol_101 K dep)) (zero_mem _) 0
  | insert v s wed_100 ih =>
    rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
    exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

theorem relation_term_weight_eq {n m : ℕ} (v : RelationTerm (exponent_vector n (m + 1))) : exists_monic_division_degree_bound p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [exists_monic_division_degree_bound]
  simp only [exponent_vector]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem exponent_weight_eq_support_sum {n m : ℕ} (a : Mat_100 (exponent_vector n (m + 1))) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, relation_term_weight_eq]

end polynomial_substitution_condition

open polynomial_substitution_condition in
theorem polynomial_substitution_law : polynomial_substitution_condition := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (mem_binary_padic_weight_filtration_of_le ?_ (prod_pow_mem_weight_filtration_1 a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * finrank_adjoin_le_card_of_galois_labels p 1 a := by
        rw [exponent_weight_eq_support_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hQ a ha) hΛ

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
