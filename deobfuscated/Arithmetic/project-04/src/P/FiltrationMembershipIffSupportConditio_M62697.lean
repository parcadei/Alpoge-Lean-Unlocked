import P.ExistsNonzeroIntegerSpecialization_M38878

noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial MultivariatePolynomial_2

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

def weighted_exponent_set_1 (N : ℤ) : Set (Mat_100 (fun _ : augmented_variable_index ι φ s => n)) :=
  {a | (weighted_monomial_index p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = aeval_sum_eq_zero_iff ∧ 0 < v.1.2}

def augmented_polynomial_filtration : Mri_100 (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) where
  F N := (restrictSupport K (weighted_exponent_set_1 (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst h0
    refine ⟨by simp [weighted_monomial_index], fun v wed_100 => absurd rfl wed_100⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := exists_add_of_mem_mul_support hc
    obtain ⟨exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩ := ha hd
    obtain ⟨he1, intertwine_transformed_operator⟩ := hb he
    refine ⟨?_, fun v wed_100 => ?_⟩
    · have : weighted_monomial_index p n k τ (d + e) = weighted_monomial_index p n k τ d + weighted_monomial_index p n k τ e := by
        unfold weighted_monomial_index; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add exists_normalized_moment_derivative he1
    · rw [Finsupp.add_apply] at wed_100
      by_cases h : d v = 0
      · exact intertwine_transformed_operator v (by rw [h, zero_add] at wed_100; exact wed_100)
      · exact has_deriv_at_linear_mul_difference v h

variable {p K n k τ}

theorem filtration_membership_iff_support_condition {N : ℤ} {x : Pol_101 K (fun _ : augmented_variable_index ι φ s => n)} :
    x ∈ (augmented_polynomial_filtration p K n k τ).F N ↔ ∀ a ∈ x.support, a ∈ weighted_exponent_set_1 (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩

theorem monotone_witt_filtration : Monotone (augmented_polynomial_filtration (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [filtration_membership_iff_support_condition] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩

theorem witt_coefficient_condition_int (m : ℕ) (c : ℤ) :
    witt_coefficient_condition (augmented_polynomial_filtration (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m (c : WittVector p (Pol_101 K (fun _ : augmented_variable_index ι φ s => n))) := by
  have e : (c : WittVector p (Pol_101 K (fun _ : augmented_variable_index ι φ s => n))) = algebraic_relation_of_cofinite_specializations p ℤ _ (c : WittVector p ℤ) := by
    rw [MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations, map_intCast]
  classical
  rw [e]
  refine witt_coefficient_condition.algebraic_relation_of_cofinite_specializations (fun d => ?_) _
  rw [filtration_membership_iff_support_condition]
  intro a ha
  have hC : algebraMap ℤ (Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* Pol_101 K (fun _ : augmented_variable_index ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  exact ⟨by simp [weighted_monomial_index], fun v wed_100 => absurd rfl wed_100⟩

theorem witt_coefficient_condition_nat (m : ℕ) : witt_coefficient_condition (augmented_polynomial_filtration (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (augmented_witt_vector p K n) := by
  classical
  intro j _
  rw [augmented_witt_vector, WittVector.coeff_mk]
  split_ifs with h
  · rw [filtration_membership_iff_support_condition]
    intro a ha
    have ha' : Finsupp.single (⟨(aeval_sum_eq_zero_iff, j), h.2⟩ : RelationTerm (fun _ : augmented_variable_index ι φ s => n)) 1 = a := by
      by_contra eva_108
      exact (mem_support_iff.1 ha) (by erw [coeff_X', if_neg eva_108])
    subst ha'
    refine ⟨?_, fun v wed_100 => ?_⟩
    · unfold weighted_monomial_index
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [augmented_exponent, aeval_sum_eq_zero_iff]
    · erw [Finsupp.single_apply] at wed_100
      split_ifs at wed_100 with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl wed_100
  · exact zero_mem _

theorem witt_coefficient_condition_of_independence (m transfer_of_algebraic_independent_images : ℕ) :
    witt_coefficient_condition (augmented_polynomial_filtration (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) m (augmented_witt_coordinate p K n transfer_of_algebraic_independent_images) := by
  unfold augmented_witt_coordinate
  refine witt_coefficient_condition.pol_100 fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have ten_101 := ((witt_coefficient_condition_nat (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) m).pow i).mono
    monotone_witt_filtration (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((witt_coefficient_condition_int m _).mul ten_101).ideal_morphism_transport (zero_add _)

end

theorem polynomial_conversion_condition_holds_1 : integer_specialization_conversion_condition := by
  intro ι φ _ _ n s k τ p _ K _ transfer_of_algebraic_independent_images j hj
  have h := witt_coefficient_condition_of_independence (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) j transfer_of_algebraic_independent_images j le_rfl
  rw [filtration_membership_iff_support_condition] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold augmented_weight_submodule
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show weighted_monomial_index p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2

end w_arith.E.finsupp_integer_weight_compatibility
