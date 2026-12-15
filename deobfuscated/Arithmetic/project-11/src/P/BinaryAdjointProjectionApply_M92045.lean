import P.FinitePrimeHeight_M41134
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Split
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

private def transform_multi_index (α : Mat_100 fun _ : Fin N => m + 1) : Mat_100 fun _ : Fin N => m + 1 :=
  α.filter fun v => ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)

private def binary_adjoint_projection (α : Mat_100 fun _ : Fin N => m + 1) : Mat_100 fun _ : Fin 2 => m + 1 :=
  Finsupp.equivFunOnFinite.symm fun w => α (extend_binary_relation_term m j₁ j₂ w)

variable {m j₁ j₂}

private theorem binary_adjoint_projection_apply (α : Mat_100 fun _ : Fin N => m + 1) (w : RelationTerm fun _ : Fin 2 => m + 1) :
    binary_adjoint_projection m j₁ j₂ α w = α (extend_binary_relation_term m j₁ j₂ w) := rfl

private theorem binary_adjoint_projection_add (α β : Mat_100 fun _ : Fin N => m + 1) :
    binary_adjoint_projection m j₁ j₂ (α + β) = binary_adjoint_projection m j₁ j₂ α + binary_adjoint_projection m j₁ j₂ β := by
  ext w
  simp only [binary_adjoint_projection_apply, Finsupp.coe_add, Pi.add_apply]

private theorem binary_adjoint_projection_zero : binary_adjoint_projection m j₁ j₂ (0 : Mat_100 fun _ : Fin N => m + 1) = 0 := by
  ext w
  simp only [binary_adjoint_projection_apply, Finsupp.coe_zero, Pi.zero_apply]

private theorem transform_multi_index_add (α β : Mat_100 fun _ : Fin N => m + 1) :
    transform_multi_index m j₁ j₂ (α + β) = transform_multi_index m j₁ j₂ α + transform_multi_index m j₁ j₂ β := by
  unfold transform_multi_index
  exact Finsupp.filter_add

private theorem transform_multi_index_zero : transform_multi_index m j₁ j₂ (0 : Mat_100 fun _ : Fin N => m + 1) = 0 := by
  unfold transform_multi_index
  exact Finsupp.filter_zero _

private theorem extend_binary_term_left (v : RelationTerm fun _ : Fin N => m + 1) (h : v.1.1 = j₁) :
    extend_binary_relation_term m j₁ j₂ ⟨(0, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [extend_binary_relation_term, h]) rfl)

private theorem extend_binary_term_right (v : RelationTerm fun _ : Fin N => m + 1) (h : v.1.1 = j₂) :
    extend_binary_relation_term m j₁ j₂ ⟨(1, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [extend_binary_relation_term, h]) rfl)

private theorem extend_binary_term_index (w : RelationTerm fun _ : Fin 2 => m + 1) :
    (extend_binary_relation_term m j₁ j₂ w).1.1 = j₁ ∨ (extend_binary_relation_term m j₁ j₂ w).1.1 = j₂ := by
  obtain ⟨⟨i, l⟩, hl⟩ := w
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  · left; simp [extend_binary_relation_term]
  · right; simp [extend_binary_relation_term]

private theorem binary_relation_substitution (h12 : j₁ ≠ j₂) : Function.Injective (extend_binary_relation_term m j₁
    j₂) := by
  rintro ⟨⟨i, l⟩, hl⟩ ⟨⟨i', l'⟩, hl'⟩ h
  have h1 : ![j₁, j₂] i = ![j₁, j₂] i' := congrArg (fun v => v.1.1) h
  have h2 : l = l' := congrArg (fun v => v.1.2) h
  subst h2
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i <;>
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i' <;>
  first
  | rfl
  | exact absurd (by simpa using h1) h12
  | exact absurd (by simpa using h1.symm) h12

private theorem binary_projection_single_left (h12 : j₁ ≠ j₂) (v : RelationTerm fun _ : Fin N => m + 1) (h : v.1.1
    = j₁) (k : ℕ) :
    binary_adjoint_projection m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(0, v.1.2), v.2⟩ k := by
  ext w
  rw [binary_adjoint_projection_apply]
  by_cases hw : w = ⟨(0, v.1.2), v.2⟩
  · subst hw
    rw [extend_binary_term_left v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have eva_108 : extend_binary_relation_term m j₁ j₂ w ≠ v := fun e =>
      hw (binary_relation_substitution h12 (e.trans (extend_binary_term_left v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm eva_108)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem binary_projection_single_right (h12 : j₁ ≠ j₂) (v : RelationTerm fun _ : Fin N => m + 1) (h : v.1.1
    = j₂) (k : ℕ) :
    binary_adjoint_projection m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(1, v.1.2), v.2⟩ k := by
  ext w
  rw [binary_adjoint_projection_apply]
  by_cases hw : w = ⟨(1, v.1.2), v.2⟩
  · subst hw
    rw [extend_binary_term_right v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have eva_108 : extend_binary_relation_term m j₁ j₂ w ≠ v := fun e =>
      hw (binary_relation_substitution h12 (e.trans (extend_binary_term_right v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm eva_108)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem binary_projection_single_other (v : RelationTerm fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    binary_adjoint_projection m j₁ j₂ (Finsupp.single v k) = 0 := by
  ext w
  have eva_108 : extend_binary_relation_term m j₁ j₂ w ≠ v := fun e => h (by rw [← e]; exact extend_binary_term_index w)
  simp [binary_adjoint_projection_apply, Finsupp.single_apply, eva_108, Ne.symm eva_108]

private theorem transform_single_eq_zero (v : RelationTerm fun _ : Fin N => m + 1) (h : v.1.1 = j₁ ∨ v.1.1 =
    j₂) (k : ℕ) :
    transform_multi_index m j₁ j₂ (Finsupp.single v k) = 0 := by
  unfold transform_multi_index
  exact Finsupp.filter_single_of_neg _ (not_not.mpr h)

private theorem transform_single_other (v : RelationTerm fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    transform_multi_index m j₁ j₂ (Finsupp.single v k) = Finsupp.single v k := by
  unfold transform_multi_index
  exact Finsupp.filter_single_of_pos _ h

private theorem transform_multi_index_injective (h12 : j₁ ≠ j₂) {α β : Mat_100 fun _ : Fin N => m +
    1}
    (hi : binary_adjoint_projection m j₁ j₂ α = binary_adjoint_projection m j₁ j₂ β) (ho : transform_multi_index m j₁ j₂ α = transform_multi_index m j₁ j₂
        β) :
    α = β := by
  ext v
  by_cases h1 : v.1.1 = j₁
  · have e : α (extend_binary_relation_term m j₁ j₂ ⟨(0, v.1.2), v.2⟩) = β (extend_binary_relation_term m j₁ j₂ ⟨(0, v.1.2),
      v.2⟩) :=
      DFunLike.congr_fun hi ⟨(0, v.1.2), v.2⟩
    rwa [extend_binary_term_left v h1] at e
  · by_cases h2 : v.1.1 = j₂
    · have e : α (extend_binary_relation_term m j₁ j₂ ⟨(1, v.1.2), v.2⟩) = β (extend_binary_relation_term m j₁ j₂ ⟨(1, v.1.2),
        v.2⟩) :=
        DFunLike.congr_fun hi ⟨(1, v.1.2), v.2⟩
      rwa [extend_binary_term_right v h2] at e
    · have e := DFunLike.congr_fun ho v
      simpa [transform_multi_index, Finsupp.filter_apply, h1, h2] using e
end Split

private theorem monomial_zero_one_1 {σ R : Type*} [CommSemiring R] : (monomial (0 : σ →₀ ℕ)
    (1 : R)) = 1 := by
  rw [← C_apply, C_1]

private theorem monomial_add_one {σ R : Type*} [CommSemiring R] (s s' : σ →₀ ℕ) :
    (monomial (s + s') (1 : R)) = monomial s 1 * monomial s' 1 := by
  rw [monomial_mul, mul_one]

section filtration_extension_condition
variable {N m : ℕ} {j₁ j₂ : Fin N} {K : Type} [Field K]

private theorem relation_map_var (v : RelationTerm fun _ : Fin N => m + 1) :
    relation_polynomial_map m j₁ j₂ K (X v) = if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩)
      else if v.1.1 = j₂ then C (X ⟨(1, v.1.2), v.2⟩) else X v := by
  simp only [relation_polynomial_map, aeval_X]

private theorem relation_map_single_monomial (h12 : j₁ ≠ j₂) (v : RelationTerm fun _ : Fin N => m + 1) (k : ℕ) :
    relation_polynomial_map m j₁ j₂ K (monomial (Finsupp.single v k) 1) =
      C (monomial (binary_adjoint_projection m j₁ j₂ (Finsupp.single v k)) 1) *
        monomial (transform_multi_index m j₁ j₂ (Finsupp.single v k)) 1 := by
  rw [← X_pow_eq_monomial, map_pow, relation_map_var]
  by_cases h1 : v.1.1 = j₁
  · rw [if_pos h1, binary_projection_single_left h12 v h1, transform_single_eq_zero v (Or.inl h1),
      monomial_zero_one_1, mul_one, ← map_pow]
    exact congrArg C X_pow_eq_monomial
  · rw [if_neg h1]
    by_cases h2 : v.1.1 = j₂
    · rw [if_pos h2, binary_projection_single_right h12 v h2, transform_single_eq_zero v (Or.inr h2),
        monomial_zero_one_1, mul_one, ← map_pow]
      exact congrArg C X_pow_eq_monomial
    · rw [if_neg h2, binary_projection_single_other v (not_or.mpr ⟨h1, h2⟩), transform_single_other v
        (not_or.mpr ⟨h1, h2⟩),
        monomial_zero_one_1, map_one, one_mul, X_pow_eq_monomial]

private theorem relation_map_unit_monomial (h12 : j₁ ≠ j₂) (α : Mat_100 fun _ : Fin N => m + 1) :
    relation_polynomial_map m j₁ j₂ K (monomial α 1) =
      C (monomial (binary_adjoint_projection m j₁ j₂ α) 1) * monomial (transform_multi_index m j₁ j₂ α) 1 := by
  induction α using Finsupp.induction_linear with
  | zero => simp only [binary_adjoint_projection_zero, transform_multi_index_zero, monomial_zero_one_1, map_one, mul_one]
  | add α β hα hβ =>
    simp only [binary_adjoint_projection_add, transform_multi_index_add, monomial_add_one, map_mul, hα, hβ]
    ring
  | single v k => exact relation_map_single_monomial h12 v k

private theorem relation_map_monomial (h12 : j₁ ≠ j₂) (α : Mat_100 fun _ : Fin N => m + 1) (c : K) :
    relation_polynomial_map m j₁ j₂ K (monomial α c) =
      C (monomial (binary_adjoint_projection m j₁ j₂ α) c) * monomial (transform_multi_index m j₁ j₂ α) 1 := by
  have e : (monomial α c : Pol_101 K fun _ : Fin N => m + 1) = C c * monomial α 1 := by
    rw [C_mul_monomial, mul_one]
  have hC : relation_polynomial_map m j₁ j₂ K (C c) = C (C c) := by
    simp only [relation_polynomial_map, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [e, map_mul, hC, relation_map_unit_monomial h12, ← mul_assoc, ← C_mul]
  congr 2
  rw [C_mul_monomial, mul_one]

private theorem binary_component_eq_sum (h12 : j₁ ≠ j₂) (b : Mat_100 fun _ : Fin N => m + 1) (P : Pol_101 K fun _ :
    Fin N => m + 1) :
    binary_polynomial_atlas m j₁ j₂ K b P = ∑ α ∈ P.support,
      if transform_multi_index m j₁ j₂ α = b then monomial (binary_adjoint_projection m j₁ j₂ α) (P.coeff α) else 0 := by
  unfold binary_polynomial_atlas
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [relation_map_monomial h12, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp_all
end filtration_extension_condition

section Weights
variable {N m : ℕ} {j₁ j₂ : Fin N} {p : ℕ}

private theorem binary_weight_single (w : RelationTerm fun _ : Fin 2 => m + 1) (k : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p (1 : Fin 2 → ℝ) (Finsupp.single w k) = k * ((p : ℝ) ^ (w.1.2 + 1) / (p : ℝ) ^ (m +
            1)) := by
  simp [finrank_adjoin_le_card_of_galois_labels, exists_monic_division_degree_bound, Finsupp.weight_single]

private theorem weight_projection_formula (h12 : j₁ ≠ j₂) (α : Mat_100 fun _ : Fin N => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p (1 : Fin N → ℝ) α = finrank_adjoin_le_card_of_galois_labels p (1 : Fin 2 → ℝ) (binary_adjoint_projection m j₁ j₂ α) +
      (finite_prime_height_1 m j₁ j₂ p α : ℝ) * p / (p : ℝ) ^ (m + 1) := by
  induction α using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels, finite_prime_height_1, binary_adjoint_projection_zero]
  | add α β hα hβ =>
    simp only [finrank_adjoin_le_card_of_galois_labels, finite_prime_height_1, binary_adjoint_projection_add, map_add, Nat.cast_add] at hα hβ ⊢
    rw [hα, hβ]
    ring
  | single v k =>
    by_cases h1 : v.1.1 = j₁
    · have hi : finrank_adjoin_le_card_of_galois_labels p (1 : Fin 2 → ℝ) (binary_adjoint_projection m j₁ j₂ (Finsupp.single v k)) =
          k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
        rw [binary_projection_single_left h12 v h1]
        exact binary_weight_single _ k
      rw [hi]
      simp [finrank_adjoin_le_card_of_galois_labels, finite_prime_height_1, relation_term_degree_2, exists_monic_division_degree_bound, Finsupp.weight_single, h1] <;> ring
    · by_cases h2 : v.1.1 = j₂
      · have hi : finrank_adjoin_le_card_of_galois_labels p (1 : Fin 2 → ℝ) (binary_adjoint_projection m j₁ j₂ (Finsupp.single v k)) =
            k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
          rw [binary_projection_single_right h12 v h2]
          exact binary_weight_single _ k
        rw [hi]
        simp [finrank_adjoin_le_card_of_galois_labels, finite_prime_height_1, relation_term_degree_2, exists_monic_division_degree_bound, Finsupp.weight_single, h2] <;> ring
      · rw [binary_projection_single_other v (not_or.mpr ⟨h1, h2⟩)]
        simp [finrank_adjoin_le_card_of_galois_labels, finite_prime_height_1, relation_term_degree_2, exists_monic_division_degree_bound, Finsupp.weight_single, h1, h2] <;> ring

private theorem finite_prime_height_transform (α : Mat_100 fun _ : Fin N => m + 1) :
    finite_prime_height_1 m j₁ j₂ p (transform_multi_index m j₁ j₂ α) = finite_prime_height_1 m j₁ j₂ p α := by
  induction α using Finsupp.induction_linear with
  | zero => rw [transform_multi_index_zero]
  | add α β hα hβ =>
    simp only [finite_prime_height_1, transform_multi_index_add, map_add] at hα hβ ⊢
    rw [hα, hβ]
  | single v k =>
    by_cases h : v.1.1 = j₁ ∨ v.1.1 = j₂
    · rw [transform_single_eq_zero v h]
      simp [finite_prime_height_1, relation_term_degree_2, Finsupp.weight_single, h]
    · rw [transform_single_other v h]
end Weights

theorem prime_field_polynomial_condition_3 : polynomial_degree_condition_105 := by
  intro p _ K _ N m j₁ j₂ h12 P
  refine ⟨fun b γ _ hP => ?_, fun hP0 => ?_⟩
  · rw [binary_component_eq_sum h12]
    refine sum_mem fun α hα => ?_
    split_ifs with hb
    · unfold weighted_polynomial_subspace
      rw [monomial_mem_restrictSupport]
      left
      have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p (1 : Fin N → ℝ) α = γ := by
        unfold weighted_polynomial_subspace at hP
        rw [mem_restrictSupport_iff] at hP
        exact hP hα
      rw [weight_projection_formula h12 α, ← finite_prime_height_transform, hb] at exists_weighted_homogeneous_monic_relation
      show finrank_adjoin_le_card_of_galois_labels p (1 : Fin 2 → ℝ) (binary_adjoint_projection m j₁ j₂ α) = _
      linarith
    · exact zero_mem _
  · obtain ⟨d, hd⟩ := ne_zero_iff.mp hP0
    obtain ⟨α₀, hα₀, stable_subspace_of_commuting_span⟩ := P.support.exists_min_image (finite_prime_height_1 m j₁ j₂ p) ⟨d,
        mem_support_iff.mpr hd⟩
    refine ⟨transform_multi_index m j₁ j₂ α₀, fun v wed_100 => ?_, fun a ha => ?_, fun h0 => ?_⟩
    · unfold transform_multi_index at wed_100
      rw [Finsupp.support_filter, Finset.mem_filter] at wed_100
      exact not_or.mp wed_100.2
    · rw [finite_prime_height_transform]
      exact stable_subspace_of_commuting_span a ha
    · have e := congrArg (fun q : Pol_101 K fun _ : Fin 2 => m + 1 => q.coeff (binary_adjoint_projection m j₁ j₂ α₀)) h0
      rw [binary_component_eq_sum h12, coeff_sum, Finset.sum_eq_single α₀, if_pos rfl, coeff_monomial,
          if_pos rfl] at e
      · exact mem_support_iff.mp hα₀ e
      · intro α _ eva_108
        split_ifs with hb
        · rw [coeff_monomial, if_neg]
          intro hi
          exact eva_108 (transform_multi_index_injective h12 hi hb)
        · rfl
      · intro h
        exact absurd hα₀ h

end ExplicitBounds_1.EffectiveSubspace_1
