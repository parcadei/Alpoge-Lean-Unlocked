module
public import P.Sized_M75717

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem sum_nat_abs_coeff_add_le {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  have e : ∀ r : MvPolynomial σ ℤ, r.support ⊆ p.support ∪ q.support →
      ∑ a ∈ r.support, (r.coeff a).natAbs = ∑ a ∈ p.support ∪ q.support, (r.coeff a).natAbs := by
    intro r hr
    refine Finset.sum_subset hr fun a _ ha => ?_
    rw [notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [e _ support_add, e p Finset.subset_union_left, e q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (p.coeff a) (q.coeff a)

private theorem coeff_norm_sum_le_1 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ s, f i).support, ((∑ i ∈ s, f i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sum_nat_abs_coeff_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem variable_product_eq_monomial {η : Type} (σ : Der_100 g 2 → Der_100 g M) :
    (characteristic_variable_polynomial σ : MvPolynomial (Der_100 g M ⊕ η) ℤ) =
      monomial (∑ s, Finsupp.single (Sum.inl (σ s)) 1) 1 := by
  rw [monomial_sum_one]
  rfl

private theorem card_binary_rank_conditions : card (Der_100 g 2) = 4 ^ g := by
  simp only [Der_100, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

private theorem coordinate_polynomial_product_identity {η : Type} {b : ℕ} (n : (Der_100 g 2 → Der_100 g M) → ℤ)
    (hn : ∀ σ, (n σ).natAbs ≤ b) :
    Bounded_1 (4 ^ g + card (Der_100 g 2 → Der_100 g M) * b) (derivation_exponent_polynomial (η := η) n) := by
  classical
  unfold derivation_exponent_polynomial
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, characteristic_variable_polynomial]
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X, Finset.sum_const, Finset.card_univ, card_binary_rank_conditions, smul_eq_mul, mul_one]
    omega
  · refine (coeff_norm_sum_le_1 _ _).trans ?_
    have h1 : ∀ σ, ∑ a ∈ (C (n σ) * characteristic_variable_polynomial (η := η) σ).support,
        ((C (n σ) * characteristic_variable_polynomial (η := η) σ).coeff a).natAbs ≤ b := by
      intro σ
      rw [variable_product_eq_monomial, C_mul_monomial, mul_one]
      exact (Finset.sum_le_sum_of_subset support_monomial_subset).trans (by simpa using hn σ)
    refine (Finset.sum_le_sum fun σ _ => h1 σ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
theorem frame_relation_of_rank_conditions (P : WeightedGenerators g M) {B : ℕ} (n₂ : (Der_100 g 2 → Der_100 g M) → ℤ)
    (hn₂ : ∀ σ, n₂ σ ≠ 0 → derivation_index_compatibility σ) (h₂ : polynomial_index_of_multiplicities M n₂ ≠ 0) (hB : ∀ σ, (n₂ σ).natAbs ≤ B)
    (σ₀ : Der_100 g 2 → Der_100 g M) (h_ne_zero_819 : derivation_index_compatibility σ₀)
    (h₀ : (rank_reindex_matrix M σ₀).1 ≠ 0) :
    ∃ (r : ℕ) (ch : Fin r → MvPolynomial P.sta_100 ℤ), r ≤ card (Der_100 g 2 → Der_100 g M) + 1 ∧
      (∀ k, Bounded_1 (4 ^ g + card (Der_100 g 2 → Der_100 g M) * (B + 1)) (ch k)) ∧
      (∀ k, (ch k).IsWeightedHomogeneous P.weighted_norm_mul_le (4 ^ g)) ∧
      (∀ k, ∃ n : (Der_100 g 2 → Der_100 g M) → ℤ, (∀ σ, n σ ≠ 0 → derivation_index_compatibility σ) ∧
        aeval P.standard_monomial (ch k) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n)) ∧
      (∀ k, aeval P.standard_monomial (ch k) ≠ 0) ∧
      (∀ σ, derivation_index_compatibility σ → (rank_reindex_matrix M σ).1 ≠ 0 → ∃ k,
        aeval P.standard_monomial (ch k) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ).1) ∧
      ∃ k₁ k₂, aeval P.standard_monomial (ch k₁) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ₀).1 ∧
        aeval P.standard_monomial (ch k₂) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n₂) := by
  classical
  let h_loc_16589 : Option {σ : Der_100 g 2 → Der_100 g M //
      derivation_index_compatibility σ ∧ (rank_reindex_matrix M σ).1 ≠ 0} → (Der_100 g 2 → Der_100 g M) → ℤ :=
    fun o => o.elim n₂ fun σ τ => if τ = σ.1 then 1 else 0
  have h_ne_zero_1268 : ∀ o σ, h_loc_16589 o σ ≠ 0 → derivation_index_compatibility σ := by
    rintro (_ | ⟨σ', hσ', _⟩) σ h
    · exact hn₂ σ h
    · by_cases hs : σ = σ'
      · exact hs ▸ hσ'
      · simp [h_loc_16589, hs] at h
  have hnB : ∀ o σ, (h_loc_16589 o σ).natAbs ≤ B + 1 := by
    rintro (_ | σ') σ
    · exact (hB σ).trans (Nat.le_succ B)
    · dsimp only [h_loc_16589, Option.elim]
      split_ifs <;> simp
  have hte : ∀ σ', polynomial_index_of_multiplicities M (h_loc_16589 (some σ')) = (rank_reindex_matrix M σ'.1).1 := by
    intro σ'
    simp [h_loc_16589, polynomial_index_of_multiplicities]
  have hnz : ∀ o, polynomial_index_of_multiplicities M (h_loc_16589 o) ≠ 0 := by
    rintro (_ | σ')
    · exact h₂
    · rw [hte]
      exact σ'.2.2
  let e := Fintype.equivFin (Option {σ : Der_100 g 2 → Der_100 g M //
    derivation_index_compatibility σ ∧ (rank_reindex_matrix M σ).1 ≠ 0})
  refine ⟨_, fun k => derivation_exponent_polynomial (h_loc_16589 (e.symm k)), ?_, fun k => coordinate_polynomial_product_identity _ (hnB _),
    fun k => P.relative_polynomial_linear_combination _,
    fun k => ⟨_, h_ne_zero_1268 _, P.aeval_standard_monomial_transform _⟩, fun k => ?_, fun σ hσ h_le_6533 => ⟨e (some ⟨σ, hσ, h_le_6533⟩), ?_⟩,
    e (some ⟨σ₀, h_ne_zero_819, h₀⟩), e none, ?_, ?_⟩
  · rw [Fintype.card_option]
    exact Nat.add_le_add_right (Fintype.card_subtype_le _) 1
  · rw [P.aeval_standard_monomial_transform]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g))).2 (hnz _)
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_standard_monomial_transform, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_standard_monomial_transform, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_standard_monomial_transform]
    rfl

end w_arith.AbelianHeights_1.PolynomialRelations_11
