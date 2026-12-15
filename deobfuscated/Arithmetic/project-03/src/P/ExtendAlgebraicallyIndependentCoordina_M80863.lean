import P.ExistsPolynomialRelationOnCone_M77659
import P.ExistsRootReflectionMatrix_M51034
import P.ReductionNeZeroOfEven_M89814

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem exists_phased_congruence (T : IntegralSymplecticAffineMap ν) {f : Matrix ν ν ℂ → Matrix ν ν ℂ} (h₁ : ∀ Z, Adj_101 Z → Adj_101 (f Z))
    (h₂ : ∀ Z, Adj_101 Z → ∃ Y, Adj_101 Y ∧ f Y = Z) (h₃ : ∀ Z, Adj_101 Z → ∃ κ, T.symplectic_period_relation Z (f Z) κ) (h : Adj_101 Ω) :
    ∃ γ : PhasedCongruenceEquiv ν, γ.torsion_phase_transformation ∧ γ.PrescribedLocalFactors Ω (f Ω) := by
  obtain ⟨γ, hγ⟩ := T.extend_algebraically_independent_coordinates
  have k : ∀ Z, Adj_101 Z → γ.PrescribedLocalFactors Z (f Z) := fun Z int_109 => (h₃ Z int_109).elim fun κ => hγ _ _ κ int_109 (h₁ Z int_109)
  refine ⟨γ, ⟨fun Z int_109 => ⟨_, h₁ Z int_109, k Z int_109⟩, fun Z int_109 => ?_⟩, k Ω h⟩
  obtain ⟨Y, hY, rfl⟩ := h₂ Z int_109
  exact ⟨Y, hY, k Y hY⟩

theorem SiegelGeneratorStep.extend_algebraically_independent_coordinates (s : SiegelGeneratorStep Ω W) (h : Adj_101 Ω) : ∃ γ : PhasedCongruenceEquiv ν, γ.torsion_phase_transformation ∧ γ.PrescribedLocalFactors Ω W := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := symplectic_period_relation_translation hS
    have := exists_phased_congruence T (f := fun Z => Z + S.map (Int.cast : ℤ → ℂ)) (fun _ k => orbit_approximation_add_symmetric_integral k hS)
      (fun _ k => exists_symmetric_translation_preimage k hS) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | rotate U hU =>
    obtain ⟨T, hT⟩ := symplectic_period_relation_congruence hU
    have := exists_phased_congruence T (f := fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ))
      (fun _ k => orbit_approximation_unimodular_congruence k hU) (fun _ k => exists_congruence_preimage k hU) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | invert i =>
    exact exists_phased_congruence _ (fun _ k => siegel_period_transform k i)
      (fun _ k => period_matrix_transform_surjective k i) (fun Z k => ⟨_, symplectic_period_transform_1 k i⟩) h

theorem adjoint_approximation_of_generator_chain (c : Relation.ReflTransGen SiegelGeneratorStep Ω W) (h : Adj_101 Ω) : Adj_101 W := by
  induction c with
  | refl => exact h
  | tail _ s ih => exact s.exi_130 ih

theorem finite_matrix_principle_1 : prescribed_local_factors_of_siegel_steps := by
  intro g Ω W h c
  induction c with
  | refl =>
    obtain ⟨γ, hγ⟩ := PhasedCongruenceEquiv.gram_form_eq_divergence_pow (ν := Fin g)
    exact ⟨γ, ⟨fun Z k => ⟨Z, k, hγ Z⟩, fun Z k => ⟨Z, k, hγ Z⟩⟩, hγ Ω⟩
  | tail c s ih =>
    obtain ⟨γ, γ₁, γ₂⟩ := ih
    obtain ⟨δ, δ₁, δ₂⟩ := s.extend_algebraically_independent_coordinates (adjoint_approximation_of_generator_chain c h)
    obtain ⟨ε, hε⟩ := γ.exists_phase_composition δ
    refine ⟨ε, ⟨fun X hX => ?_, fun Z int_109 => ?_⟩, hε _ _ _ γ₂ δ₂⟩
    · obtain ⟨Y, hY, k⟩ := γ₁.1 X hX
      obtain ⟨Z, int_109, k'⟩ := δ₁.1 Y hY
      exact ⟨Z, int_109, hε _ _ _ k k'⟩
    · obtain ⟨Y, hY, k'⟩ := δ₁.2 Z int_109
      obtain ⟨X, hX, k⟩ := γ₁.2 Y hY
      exact ⟨X, hX, hε _ _ _ k k'⟩

theorem finite_matrix_principle_2 : local_factor_finite_matrix_condition := fun _ _ h a =>
  ⟨glued_value_none h.1 a, fun m j => by rw [theta_lattice_translation_eq_phase_mul, add_comm]⟩

theorem exists_congruent_automorphic_nonzero : exists_congruent_nonzero_automorphic_value := by
  intro g Ω h q
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.reduction_ne_zero_of_even (m := 2) even_two two_ne_zero ((2 : ℝ)⁻¹ • q))
  refine ⟨q + field_range_le_of_ratios_generate b, ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, fun e => hb ?_⟩
  · ext i <;> simp [field_range_le_of_ratios_generate, torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, div_eq_inv_mul]
  · simp [ComplexArithmetic.K.exi_110, trdeg_of_independent_coordinate_polynomials, smul_smul, e]

end NumberFieldEmbeddings_1
