import P.ExistsNonzeroIntegerSpecialization_M38878

open scoped BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace PolynomialSubstitution_22

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

def augmented_relation_term_weight (v : RelationTerm (fun _ : augmented_variable_index ι φ s => n)) : ℤ := ((augmented_exponent n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)

def augmented_atlas_filtration : MultivariatePolynomial_2.Mri_100 (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K (augmented_relation_term_weight (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : Pol_101 K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb

theorem relation_weight_eq_monomial_index (a : Mat_100 (fun _ : augmented_variable_index ι φ s => n)) :
    Finsupp.weight (augmented_relation_term_weight p n k τ) a = (weighted_monomial_index p n k τ a : ℤ) := by
  rw [weighted_monomial_index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [augmented_relation_term_weight]

theorem weighted_membership_of_augmented_filtration {F : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)} {N : ℕ}
    (h : F ∈ (augmented_atlas_filtration p K n k τ).F N) : F ∈ weighted_polynomial_submodule p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [weighted_polynomial_submodule, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [relation_weight_eq_monomial_index] at h'
  exact_mod_cast h'

theorem witt_condition_of_prime_power_weights (l : augmented_variable_index ι φ s) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (augmented_atlas_filtration p K n k τ) (augmented_exponent n k τ l) m (exists_universal_support_polynomial p (fun _ : augmented_variable_index ι φ s => n) K l) := by
  intro j _
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (augmented_relation_term_weight p n k τ) (⟨(l, j), h⟩ : RelationTerm (fun _ : augmented_variable_index ι φ s => n)) using 1
    simp [augmented_relation_term_weight]
  · exact zero_mem _

theorem augmented_weight_bound (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ E) :
    Finsupp.weight (augmented_exponent (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (aeval_sum_eq_zero_iff : augmented_variable_index ι φ s) (E - Finsupp.weight (exists_integral_lift_of_integer n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]), Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • exists_integral_lift_of_integer n k τ l) + (E - Finsupp.weight (exists_integral_lift_of_integer n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega

theorem augmented_exponent_sum_eq_weight (S : augmented_variable_index ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (augmented_exponent n k τ v : ℤ) = (Finsupp.weight (augmented_exponent n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ}

theorem witt_coefficient_int_cast (c : ℤ) : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (c : WittVector p S) := by
  refine Int.induction_on c ?_ ?_ ?_
  · rw [Int.cast_zero]; exact MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
  · intro i ih
    rw [Int.cast_add, Int.cast_one]
    exact (ih.add MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer)
  · intro i ih
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer.exi_106

theorem witt_coefficient_condition_prod_pow {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, MultivariatePolynomial_2.witt_coefficient_condition Φ (γ v) m (f v)) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
  | insert v t wed_100 ih =>
    rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end

end PolynomialSubstitution_22

open PolynomialSubstitution_22 in
theorem polynomial_elimination_condition_holds_13 : augmented_witt_lift_coeff_mem_weighted_submodule := by
  intro ι κ φ _ _ _ n s k τ ρ u p _ i j _
  apply weighted_membership_of_augmented_filtration
  have key : MultivariatePolynomial_2.witt_coefficient_condition (augmented_atlas_filtration (ι := ι) (φ := φ) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ)
      (weighted_degree (exists_integral_lift_of_integer n k τ) (ρ i) : ℤ) j (augmented_witt_lift (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [augmented_witt_lift, augmented_polynomial_family, hom]
    rw [map_sum]
    refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun a ha => ?_
    have hwt : Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ weighted_degree (exists_integral_lift_of_integer n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (exists_integral_lift_of_integer n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine (witt_coefficient_int_cast _ |>.mul (witt_coefficient_condition_prod_pow _ _ _ (fun v => (augmented_exponent n k τ v : ℤ))
      fun v _ => witt_condition_of_prime_power_weights p _ n k τ v j)).ideal_morphism_transport ?_
    rw [zero_add, augmented_exponent_sum_eq_weight, augmented_weight_bound (φ := φ) (s := s) n k τ _ a hwt]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end w_arith.E.finsupp_integer_weight_compatibility
