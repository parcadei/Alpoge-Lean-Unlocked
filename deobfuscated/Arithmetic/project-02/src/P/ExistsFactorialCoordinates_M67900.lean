import P.PolynomialSystemAtPoint_M38215

namespace AbelianSetting_1

namespace intermediate_number_field_bound_1

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries_1.LogCotangent_1

variable {K : Ground_1} {A : AbelianVariety_1 K} {r n : ℕ} {c : A.AffineRatioCover (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : HomogeneousCoefficientSystem ρ} {G : ω.CompleteProjectiveAdditionLaws}
  {f : Additive (A.FieldValuedPoint (algebraMap K Algebraic_1)) ≃+ G.FieldValuedPoint Algebraic_1}

theorem exists_point_iff_polynomial_system (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).BaseChangeCompatibility x ↔ c.affine_ratio_cover_point_coordinates P x) (y : Fin (r + 1) → Algebraic_1) :
    (∃ P, c.affine_ratio_cover_point_coordinates P y) ↔ polynomial_system_at_point ρ y := by
  constructor
  · rintro ⟨P, hP⟩
    have h := (hf P y).2 hP
    exact ⟨HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.local_factor_congruence h, HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate hρ h⟩
  · rintro ⟨hy, h_lt_1033⟩
    obtain ⟨o, ho⟩ := Function.ne_iff.1 hy
    obtain ⟨Q, hQ⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ h_lt_1033 ⟨o, hΛ o, ho⟩
    refine ⟨(f.symm Q).toMul, (hf _ y).1 ?_⟩
    have e : f (.ofMul (f.symm Q).toMul) = Q := f.apply_symm_apply Q
    rw [e]
    exact hQ

theorem exists_factorial_coordinates (hf : ∀ P x, (f (.ofMul P)).BaseChangeCompatibility x ↔ c.affine_ratio_cover_point_coordinates P x)
    (P : A.FieldValuedPoint (algebraMap K Algebraic_1)) : ∃ y, c.affine_ratio_cover_point_coordinates P y :=
  ⟨_, (hf P _).1 (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep (f (.ofMul P)))⟩

theorem geometric_criterion_of_analytic_criterion (geometric_polynomial_criterion : analytic_derivative_bound) (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).BaseChangeCompatibility x ↔ c.affine_ratio_cover_point_coordinates P x) {Y : Set A.X.left} (hY : IsClosed Y)
    (h_le_3682 : IsIrreducible Y) (S : Set (MvPolynomial (Fin (r + 1)) K))
    (h_mem_152 : ∀ P y, c.affine_ratio_cover_point_coordinates P y → (Set.range P.left ⊆ Y ↔ ∀ p ∈ S, aeval y p = 0)) :
    polynomial_system_realizability ρ S Algebraic_1 := by
  obtain ⟨house_zero_2, h_loc_17519⟩ := geometric_polynomial_criterion K A r c
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ y : Fin (r + 1) → Algebraic_1, poly_point_condition ρ S y → ∃ P, c.affine_ratio_cover_point_coordinates P y ∧ Set.range P.left ⊆ Y := by
    intro y hy
    obtain ⟨P, hP⟩ := (exists_point_iff_polynomial_system hρ hΛ hf y).2 hy.1
    exact ⟨P, hP, (h_mem_152 P y hP).2 hy.2⟩
  refine ⟨?_, fun p q a b hp hq hpq => ?_⟩
  · by_contra hno
    push_neg at hno
    obtain ⟨x, hx⟩ := h_le_3682.nonempty
    have := h_loc_17519 Y ∅ hY isClosed_empty fun P hP => by
      obtain ⟨y, hy⟩ := exists_factorial_coordinates hf P
      exact absurd ⟨(exists_point_iff_polynomial_system hρ hΛ hf y).1 ⟨P, hy⟩, (h_mem_152 P y hy).1 hP⟩ (hno y)
    exact this hx
  · obtain ⟨complex_polynomial_condition_2, h_mem_666, hp'⟩ := house_zero_2 p a hp
    obtain ⟨pairing_eq_zero_of_dot_eq_zero, h_loc_23255, hq'⟩ := house_zero_2 q b hq
    have hsub : Y ⊆ complex_polynomial_condition_2 ∪ pairing_eq_zero_of_dot_eq_zero := h_loc_17519 Y _ hY (h_mem_666.union h_loc_23255) fun P hP => by
      obtain ⟨y, hy⟩ := exists_factorial_coordinates hf P
      have h0 := hpq y ⟨(exists_point_iff_polynomial_system hρ hΛ hf y).1 ⟨P, hy⟩, (h_mem_152 P y hy).1 hP⟩
      rw [map_mul] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact ((hp' P y hy).2 h).trans Set.subset_union_left
      · exact ((hq' P y hy).2 h).trans Set.subset_union_right
    rcases isPreirreducible_iff_isClosed_union_isClosed.1 h_le_3682.isPreirreducible complex_polynomial_condition_2 pairing_eq_zero_of_dot_eq_zero h_mem_666 h_loc_23255 hsub with h | h
    · refine .inl fun y hy => ?_
      obtain ⟨P, hP, h_loc_19448⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings y hy
      exact (hp' P y hP).1 (h_loc_19448.trans h)
    · refine .inr fun y hy => ?_
      obtain ⟨P, hP, h_loc_19448⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings y hy
      exact (hq' P y hP).1 (h_loc_19448.trans h)

theorem irreducible_univ_abelian_variety (A : AbelianVariety_1 K) : IsIrreducible (Set.univ : Set A.X.left) := by
  haveI := A.integral
  haveI := GeometricallyIrreducible.irreducibleSpace_of_subsingleton A.X.hom
  exact IrreducibleSpace.isIrreducible_univ _

theorem coordinate_criterion_of_compatibility (geometric_polynomial_criterion : analytic_derivative_bound) (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).BaseChangeCompatibility x ↔ c.affine_ratio_cover_point_coordinates P x) : polynomial_system_realizability ρ ∅ Algebraic_1 :=
  geometric_criterion_of_analytic_criterion geometric_polynomial_criterion hρ hΛ hf isClosed_univ (irreducible_univ_abelian_variety A) ∅ fun _ _ _ => by simp

end intermediate_number_field_bound_1

end AbelianSetting_1
