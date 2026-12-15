import P.MatrixSplittingConditions_M91512
import P.LocalNumberFieldEstimate_M88697

set_option autoImplicit false

theorem ProjectiveVarieties_1.F.prime_ideal_condition_of_reduction : ProjectiveVarieties_1.F.ProperReductionHypotheses → ProjectiveVarieties_1.F.prime_map_of_prime_over_alg_closed := by
  intro o N k k₀ k₁ _ _ _ _ φ₀ φ₁ I h
  obtain ⟨L, _, h_loc_16503, ψ₁, e⟩ := local_section_continuity_condition.exists_common_field_of_same_relations φ₀ φ₁
  have p := local_section_continuity_condition.up h_loc_16503 h
  rw [local_section_continuity_condition.local_number_field_estimate, e, ← local_section_continuity_condition.local_number_field_estimate] at p
  let _ := ψ₁.toAlgebra
  rw [← (o.field N k₁ L (I.map (MvPolynomial.map φ₁))).1]
  exact @Ideal.comap_isPrime _ _ _ _ _ _ _ _ _ p
