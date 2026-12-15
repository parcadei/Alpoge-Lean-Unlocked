module

public import P.PairedMonomialIndex_M74252

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private lemma sum_elim_scaled_variables (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (x : Der_100 g M ⊕ Der_100 g M) :
    Sum.elim (fun c => C (ε c) * X (Sum.inl (σ c)))
        (fun c => C (ε c) * X (Sum.inr (σ c))) x =
      (C (Sum.elim ε ε x) * X (Sum.map σ σ x) :
        MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) := by
  cases x <;> rfl

private lemma signed_rename_monomial (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (m : (Der_100 g M ⊕ Der_100 g M) →₀ ℕ) (a : ℂ) :
    theta_polynomial_hom σ ε (monomial m a) =
      monomial (m.mapDomain (Sum.map σ σ)) (a * ∏ x ∈ m.support, Sum.elim ε ε x ^ m x) := by
  rw [theta_polynomial_hom, aeval_monomial]
  simp only [sum_elim_scaled_variables, mul_pow, ← C_pow]
  rw [Finsupp.prod, Finset.prod_mul_distrib, ← map_prod, monomial_eq,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod, C_mul, algebraMap_eq]
  ring

private lemma coeff_sum_mapped_monomials {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (S : Finset (α →₀ ℕ)) (c : (α →₀ ℕ) → ℂ) {m : α →₀ ℕ}
    (hm : m ∈ S) : (∑ n ∈ S, monomial (n.mapDomain f) (c n)).coeff (m.mapDomain f) = c m := by
  rw [coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial, ite_eq_left_iff]
    exact fun h => absurd rfl h
  · intro n _ hn
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (Finsupp.mapDomain_injective hf h) hn
  · exact fun h => absurd hm h

private lemma coeff_eq_zero_of_not_mem_image {α β : Type*} [DecidableEq β] {f : α → β}
    (S : Finset (α →₀ ℕ)) (c : (α →₀ ℕ) → ℂ) {m : β →₀ ℕ}
    (hm : m ∉ S.image (Finsupp.mapDomain f)) :
    (∑ n ∈ S, monomial (n.mapDomain f) (c n)).coeff m = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd (Finset.mem_image.2 ⟨n, hn, h⟩) hm

public theorem uniform_level_condition_holds : uniform_level_condition_1 := by
  intro g M hM hfin hlo_166 φ k hk hφ σ hσ P A v
  classical
  have hf : Function.Injective (Sum.map σ σ) :=
    Sum.map_injective.2 ⟨σ.injective, σ.injective⟩
  have hQ : theta_polynomial_hom σ (rank_condition_coefficient M k) (P.map (φ : ℂ →+* ℂ)) =
      ∑ m ∈ P.support, monomial (m.mapDomain (Sum.map σ σ))
        (φ (P.coeff m) *
          ∏ x ∈ m.support, Sum.elim (rank_condition_coefficient M k) (rank_condition_coefficient M k) x ^ m x) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, map_monomial, signed_rename_monomial]
    rfl
  unfold period_matrix_value_1
  rw [hQ, map_sum]
  rw [Finset.sum_subset (s₂ := P.support.image (Finsupp.mapDomain (Sum.map σ σ)))]
  · rw [Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeff_sum_mapped_monomials hf _ _ hm, map_mul,
      hlo_166 hfin φ k hk hφ σ hσ m A v, mul_assoc]
  · intro m hm
    by_contra h
    exact (mem_support_iff.1 hm) (coeff_eq_zero_of_not_mem_image _ _ h)
  · intro m _ hm
    rw [notMem_support_iff.1 hm, zero_mul]

end w_arith.AbelianHeights_1
