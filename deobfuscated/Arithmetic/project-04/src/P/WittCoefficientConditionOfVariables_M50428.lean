module
public import P.PolynomialCoordinateEndomorphism_M93498

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith
namespace PolynomialComposition_5
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {σ : Type} {dep : σ → ℕ}

theorem one_mem_weighted_polynomial_subspace (ω : σ → ℝ) : (1 : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω 0 := by
  have h := pow_mem_weighted_polynomial_subspace (zero_mem (weighted_polynomial_subspace p dep K ω 0)) 0
  simpa using h

theorem prod_mem_weighted_subspace {ω : σ → ℝ} {α : Type} (s : Finset α) (g : α → Pol_101 K dep) (e : α → ℝ)
    (h : ∀ i ∈ s, g i ∈ weighted_polynomial_subspace p dep K ω (e i)) : ∏ i ∈ s, g i ∈ weighted_polynomial_subspace p dep K ω (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weighted_polynomial_subspace (p := p) (K := K) (dep := dep) ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_filtration_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem weighted_coordinate_mem_subspace (ω : σ → ℝ) (v : RelationTerm dep) : (X v : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  rw [mem_weighted_polynomial_subspace_iff]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, one_smul]

theorem const_mem_weight_zero (ω : σ → ℝ) (x : K) : (C x : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K ω 0 := by
  rw [mem_weighted_polynomial_subspace_iff]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finrank_adjoin_le_card_of_galois_labels, map_zero]

variable (p K dep) in
def real_weight_polynomial_complexity_filtration (ω : σ → ℝ) (c : ℝ) : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep) where
  F γ := (weighted_polynomial_subspace p dep K ω (c * γ)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup]
    simpa using one_mem_weighted_polynomial_subspace (p := p) (K := K) (dep := dep) ω
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup] at ha hb ⊢
    have h := mul_mem_filtration_add ha hb
    rw [Int.cast_add, mul_add]
    exact h

theorem mem_scaled_weight_filtration_iff {ω : σ → ℝ} {c : ℝ} {γ : ℤ} {x : Pol_101 K dep} :
    x ∈ (real_weight_polynomial_complexity_filtration p K dep ω c).F γ ↔ x ∈ weighted_polynomial_subspace p dep K ω (c * γ) := Iff.rfl
end gen

section lin
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {d n : ℕ}

abbrev weighted_coordinate_filtration (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (ω : ι → ℝ) (l : ι) :
    MultivariatePolynomial_2.Mri_100 (Pol_101 K (fun _ : ι × Fin d => n)) :=
  real_weight_polynomial_complexity_filtration p K (fun _ : ι × Fin d => n) (fun q => ω q.1) (ω l * ((p : ℝ) / (p : ℝ) ^ n))

omit [Fact p.Prime] in
theorem map_ne_zero_and_degree_eq (ω : ι → ℝ) (l : ι) (j : ℕ) :
    ω l * ((p : ℝ) / (p : ℝ) ^ n) * (((1 * (p : ℤ) ^ j : ℤ)) : ℝ) = ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  push_cast
  rw [pow_succ]
  ring

theorem witt_coefficient_condition_of_variables (ω : ι → ℝ) (l : ι) (a : Fin d) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (weighted_coordinate_filtration p K ι d n ω l) 1 m (exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K (l, a)) := by
  intro j _
  rw [mem_scaled_weight_filtration_iff]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h
  · have hx := weighted_coordinate_mem_subspace (p := p) (K := K) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (⟨((l, a), j), h⟩ : RelationTerm (fun _ : ι × Fin d => n))
    rw [map_ne_zero_and_degree_eq]
    exact hx
  · exact zero_mem _

theorem witt_constant_coefficient_bound (ω : ι → ℝ) (l : ι) (m : ℕ) (c : WittVector p K) :
    MultivariatePolynomial_2.witt_coefficient_condition (weighted_coordinate_filtration p K ι d n ω l) 0 m (WittVector.map (C : K →+* Pol_101 K (fun _ : ι × Fin d => n)) c) := by
  intro j _
  rw [mem_scaled_weight_filtration_iff, WittVector.map_coeff]
  simpa using const_mem_weight_zero (p := p) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (c.coeff j)

theorem witt_linear_combination_bound (ω : ι → ℝ) (l : ι) (m : ℕ) (c : Fin d → WittVector p K) :
    MultivariatePolynomial_2.witt_coefficient_condition (weighted_coordinate_filtration p K ι d n ω l) 1 m
      (∑ a : Fin d, WittVector.map (C : K →+* Pol_101 K (fun _ : ι × Fin d => n)) (c a) *
        exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K (l, a)) :=
  MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun a _ => ((witt_constant_coefficient_bound ω l m (c a)).mul (witt_coefficient_condition_of_variables ω l a m)).ideal_morphism_transport (zero_add 1)

theorem witt_relation_term_bound (ω : ι → ℝ) (c : Fin d → Fin d → WittVector p K) (v : RelationTerm (fun _ : ι × Fin d => n)) :
    (∑ a : Fin d, WittVector.map (C : K →+* Pol_101 K (fun _ : ι × Fin d => n)) (c v.1.1.2 a) *
        exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K (v.1.1.1, a)).coeff v.1.2 ∈
      weighted_polynomial_subspace p (fun _ : ι × Fin d => n) K (fun q => ω q.1) ((fun q : ι × Fin d => ω q.1) v.1.1 * exists_monic_division_degree_bound p v) := by
  have h := witt_linear_combination_bound (n := n) ω v.1.1.1 v.1.2 (c v.1.1.2) v.1.2 le_rfl
  rw [mem_scaled_weight_filtration_iff, map_ne_zero_and_degree_eq] at h
  exact h
end lin
end PolynomialComposition_5

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial PolynomialComposition_5 in
theorem arithmetic_polynomial_condition_holds_9 : coordinate_endomorphism_monomial_mem_weight_space := by
  intro p _ K _ ι d n c ω a
  simp only [polynomial_coordinate_endomorphism, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  have e : finrank_adjoin_le_card_of_galois_labels p (fun q : ι × Fin d => ω q.1) a =
      ∑ v ∈ a.support, (a v : ℝ) * ((fun q : ι × Fin d => ω q.1) v.1.1 * exists_monic_division_degree_bound p v) := by
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [e]
  exact prod_mem_weighted_subspace _ _ _ fun v _ => pow_mem_weighted_polynomial_subspace (witt_relation_term_bound ω c v) (a v)

end w_arith
