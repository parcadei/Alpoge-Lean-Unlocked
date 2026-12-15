import P.AtlasEndomorphism_M69338

open scoped BigOperators Pointwise
noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]

section WittVector

variable {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ}

private theorem witt_coefficient_int_cast (c : ℤ) : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
  | succ i ih => simpa using ih.add MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
  | pred i ih => simpa [sub_eq_add_neg] using ih.add MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer.exi_106

private theorem witt_coefficient_condition_prod_pow {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ)
    (γ : σ → ℤ) (h : ∀ v ∈ t, MultivariatePolynomial_2.witt_coefficient_condition Φ (γ v) m (f v)) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
  | insert v t wed_100 ih =>
    rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

end WittVector

section number_field_abs_bound_condition

variable (p) (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

private def tower_degree_slice (N : ℤ) : Set (Mat_100 (fun _ : tower_index ι φ s => n)) :=
  {a | (weighted_degree_1 p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = distinguished_tower_index ∧ 0 < v.1.2}

private def tower_polynomial_filtration : MultivariatePolynomial_2.Mri_100 (Pol_101 K (fun _ : tower_index ι φ s => n)) where
  F N := (restrictSupport K (tower_degree_slice (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    have h : (1 : Pol_101 K (fun _ : tower_index ι φ s => n)) ∈ restrictSupport K 0 := by
      rw [restrictSupport_zero]
      exact Submodule.one_le.1 le_rfl
    refine restrictSupport_mono (R := K) ?_ h
    rintro _ rfl
    simp [tower_degree_slice, weighted_degree_1]
  mul {x y f g} hf hg := by
    have hfg : f * g ∈ restrictSupport K (tower_degree_slice (ι := ι) (φ := φ) (s := s) p n k τ x +
        tower_degree_slice p n k τ y) := by
      rw [restrictSupport_add]
      exact Submodule.mul_mem_mul hf hg
    refine restrictSupport_mono (R := K) ?_ hfg
    rintro _ ⟨a, ⟨ha₁, ha₂⟩, b, ⟨hb₁, hb₂⟩, rfl⟩
    refine ⟨by simpa [weighted_degree_1] using add_le_add ha₁ hb₁, fun v wed_100 => ?_⟩
    by_cases h : a v = 0
    · exact hb₂ v (by simpa [h] using wed_100)
    · exact ha₂ v h

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem mem_tower_filtration_iff {N : ℤ} {F : Pol_101 K (fun _ : tower_index ι φ s => n)} :
    F ∈ (tower_polynomial_filtration p K n k τ).F N ↔
      ∀ a ∈ F.support, a ∈ tower_degree_slice (ι := ι) (φ := φ) (s := s) p n k τ N :=
  (mem_restrictSupport_iff _).trans ⟨fun h _ ha => h ha, fun h a ha => h a ha⟩

omit [Fact p.Prime] in
private theorem weighted_submodule_monotone :
    Monotone (tower_polynomial_filtration (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy F hF
  rw [mem_tower_filtration_iff] at hF ⊢
  exact fun a ha => ⟨(hF a ha).1.trans hxy, (hF a ha).2⟩

omit [Fact p.Prime] in
private theorem weighted_submodule_witt_condition (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (tower_polynomial_filtration (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (tower_witt_vector p K n) := by
  classical
  intro j _
  rw [tower_witt_vector, WittVector.coeff_mk]
  split_ifs with h
  · rw [mem_tower_filtration_iff]
    intro a ha
    obtain rfl : a =
        Finsupp.single (⟨(distinguished_tower_index, j), h.2⟩ : RelationTerm (fun _ : tower_index ι φ s => n)) 1 :=
      Finset.mem_singleton.1 (support_monomial_subset ha)
    refine ⟨?_, fun v wed_100 => ?_⟩
    · change (weighted_degree_1 p n k τ (Finsupp.single _ 1) : ℤ) ≤ 1 * (p : ℤ) ^ j
      rw [weighted_degree_1]
      erw [Finsupp.weight_single]
      simp [extended_weight_3, distinguished_tower_index]
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 wed_100
    exact ⟨rfl, h.1⟩
  · exact zero_mem _

theorem level_indices_of_lt (K : Type) [Field K] (n k : ℕ)
    (τ : ι → ℝ) (m : ℕ) {j : ℕ} (hj : j < n) :
    (tower_witt_polynomial (ι := ι) (φ := φ) (s := s) p K n m).coeff j ∈
      weighted_polynomial_atlas_submodule p K n k τ ((n - 1) * p ^ j) ⊓
        restrictSupport K {a : Mat_100 (fun _ : tower_index ι φ s => n) |
          ∀ v, a v ≠ 0 → v.1.1 = distinguished_tower_index ∧ 0 < v.1.2} := by
  have hb : MultivariatePolynomial_2.witt_coefficient_condition (tower_polynomial_filtration (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) j
      (tower_witt_polynomial p K n m) := by
    refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun i hi => ?_
    have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
      have := Finset.mem_range.1 hi
      omega
    exact ((witt_coefficient_int_cast _).mul (((weighted_submodule_witt_condition j).pow i).mono weighted_submodule_monotone
      (by simpa using hi'))).ideal_morphism_transport (zero_add _)
  have h := mem_tower_filtration_iff.1 (hb j le_rfl)
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff _).2 fun a ha => ?_,
    (mem_restrictSupport_iff _).2 fun a ha => (h a ha).2⟩
  exact_mod_cast (h a ha).1

end number_field_abs_bound_condition

section Relation

variable (p) (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

private def augmented_relation_term_weight (v : RelationTerm (fun _ : tower_index ι φ s => n)) : ℤ :=
  (extended_weight_3 n k τ v.1.1 * p ^ v.1.2 : ℕ)

private def tower_filtration : MultivariatePolynomial_2.Mri_100 (Pol_101 K (fun _ : tower_index ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
    (augmented_relation_term_weight (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := isWeightedHomogeneous_one _ _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem mem_weighted_submodule_of_filtration {F : Pol_101 K (fun _ : tower_index ι φ s => n)}
    {N : ℕ} (h : F ∈ (tower_filtration p K n k τ).F N) : F ∈ tower_polynomial_subspace p K n k τ N :=
  (mem_restrictSupport_iff _).2 fun a ha => by
    have h' := h (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, augmented_relation_term_weight, nsmul_eq_mul] at h'
    change Finsupp.weight _ a = N
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact_mod_cast h'

omit [Fact p.Prime] in
private theorem witt_coefficient_condition_of_variables (l : tower_index ι φ s) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (tower_filtration p K n k τ) (extended_weight_3 n k τ l) m
      (exists_universal_support_polynomial p (fun _ : tower_index ι φ s => n) K l) := by
  intro j _
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs with h
  · change IsWeightedHomogeneous (augmented_relation_term_weight p n k τ) _ _
    convert isWeightedHomogeneous_X K (augmented_relation_term_weight p n k τ)
      (⟨(l, j), h⟩ : RelationTerm (fun _ : tower_index ι φ s => n)) using 1
    simp [augmented_relation_term_weight]
  · exact zero_mem _

end Relation

theorem witt_coordinate_of_lt (n k : ℕ)
    (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ) {j : ℕ}
    (hj : j < n) :
    (tower_witt_lift (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈
      tower_polynomial_subspace p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (weighted_degree_2 (weighted_coordinate_degree n k τ) (ρ i) * p ^ j) := by
  classical
  refine mem_weighted_submodule_of_filtration ?_
  have key : MultivariatePolynomial_2.witt_coefficient_condition (tower_filtration p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ)
      (weighted_degree_2 (weighted_coordinate_degree n k τ) (ρ i) : ℤ) j
      (tower_witt_lift (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [tower_witt_lift, weighted_coordinate_polynomial, exists_homogeneous_extension, map_sum]
    refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun a ha => ?_
    have hwt : Finsupp.weight (weighted_coordinate_degree n k τ) a ≤ weighted_degree_2 (weighted_coordinate_degree n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (weighted_coordinate_degree n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine ((witt_coefficient_int_cast _).mul (witt_coefficient_condition_prod_pow _ _ _ (fun v => (extended_weight_3 n k τ v : ℤ))
      fun v _ => witt_coefficient_condition_of_variables v j)).ideal_morphism_transport ?_
    have hw : Finsupp.weight (extended_weight_3 (φ := φ) (s := s) n k τ)
        (Finsupp.mapDomain Sum.inl a + Finsupp.single distinguished_tower_index
          (weighted_degree_2 (weighted_coordinate_degree n k τ) (ρ i) - Finsupp.weight (weighted_coordinate_degree n k τ) a)) =
        weighted_degree_2 (weighted_coordinate_degree n k τ) (ρ i) := by
      rw [map_add, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]),
        Finsupp.weight_single]
      change Finsupp.weight (weighted_coordinate_degree n k τ) a + (_ - _) • 1 = _
      rw [smul_eq_mul, mul_one]
      omega
    have hsum (S : tower_index ι φ s →₀ ℕ) :
        ∑ v ∈ S.support, (S v : ℤ) * (extended_weight_3 n k τ v : ℤ) =
          (Finsupp.weight (extended_weight_3 n k τ) S : ℤ) := by
      rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, Nat.cast_mul]
    rw [zero_add, hsum, hw]
  simpa using key j le_rfl

end ExplicitBounds_1.polynomial_lifting_property
