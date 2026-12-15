module
public import P.PairedMonomialIndex_M74252

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private theorem coeff_bihomogeneous_component (d e : ℕ)
    (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ)
    (n : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) :
    (paired_polynomial_transform d e P).coeff n =
      if left_multi_degree n = d ∧ right_multi_degree n = e then P.coeff n else 0 := by
  classical
  unfold paired_polynomial_transform
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : P.coeff n = 0
  · simp [h]
  · simp [Finset.mem_filter, mem_support_iff, h]

private theorem paired_polynomial_transform_add (d e : ℕ)
    (P Q : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) :
    paired_polynomial_transform d e (P + Q) = paired_polynomial_transform d e P + paired_polynomial_transform d e Q := by
  ext n
  by_cases hc : left_multi_degree n = d ∧ right_multi_degree n = e <;>
    simp [coeff_bihomogeneous_component, hc]

private theorem bihomogeneous_component_monomial (d e : ℕ)
    (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) (a : ℂ) :
    paired_polynomial_transform d e (monomial m a) =
      if left_multi_degree m = d ∧ right_multi_degree m = e then monomial m a else 0 := by
  ext n
  rw [coeff_bihomogeneous_component, coeff_monomial]
  by_cases hmn : m = n
  · subst hmn
    by_cases hc : left_multi_degree m = d ∧ right_multi_degree m = e <;> simp [hc]
  · by_cases hc : left_multi_degree m = d ∧ right_multi_degree m = e <;> simp [hc, coeff_monomial, hmn]

private theorem signed_rename_monomial (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) (a : ℂ) :
    theta_polynomial_hom σ ε (monomial m a) =
      monomial (m.mapDomain (Sum.map σ σ)) (a * m.prod fun x k => Sum.elim ε ε x ^ k) := by
  have key : ∀ x : Der_100 g M ⊕ Der_100 g M,
      Sum.elim (fun c => C (ε c) * X (Sum.inl (σ c)))
        (fun c => C (ε c) * X (Sum.inr (σ c))) x =
        (C (Sum.elim ε ε x) * X (Sum.map σ σ x) :
          MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) := by
    rintro (c | c) <;> rfl
  rw [theta_polynomial_hom, aeval_monomial, monomial_eq, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp only [key, mul_pow, Finsupp.prod_mul, algebraMap_eq, C_mul, map_finsuppProd, map_pow]
  ring

private theorem left_degree_map_domain (σ : Der_100 g M ≃ Der_100 g M)
    (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) :
    left_multi_degree (m.mapDomain (Sum.map σ σ)) = left_multi_degree m := by
  unfold left_multi_degree
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inl c)

private theorem right_degree_map_domain (σ : Der_100 g M ≃ Der_100 g M)
    (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) :
    right_multi_degree (m.mapDomain (Sum.map σ σ)) = right_multi_degree m := by
  unfold right_multi_degree
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inr c)

theorem level_polynomial_criterion (g M : ℕ) : polynomial_dimension_condition_5 g M := by
  intro φ σ ε P d e
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [map_monomial, signed_rename_monomial, bihomogeneous_component_monomial, bihomogeneous_component_monomial,
      left_degree_map_domain, right_degree_map_domain]
    split_ifs
    · rw [map_monomial, signed_rename_monomial]
    · simp
  | add p q hp hq =>
    simp only [map_add, paired_polynomial_transform_add, hp, hq]

end w_arith.AbelianHeights_1
