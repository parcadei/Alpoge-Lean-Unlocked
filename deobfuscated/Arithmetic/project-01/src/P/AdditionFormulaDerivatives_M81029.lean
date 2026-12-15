import P.InseparableResidueComparison_M45289
import P.AlgebraicRelationOfCofiniteSpecializat_M36641

set_option autoImplicit false

noncomputable section

open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20

namespace ProjectiveVarieties_1.E

attribute [local irreducible] coordinate_polynomial_bound TranslatedFrame ModularDivisibilityData.TranslatedThresholdFamily bounded_parameter_condition has_bounded_period_chart_presentation

theorem h_arg_4841.addition_formula_derivatives (K : NormalLevelSubgroup) (ge : translated_threshold_family_definable) (go : definable_coordinate_polynomial_bound) (local_congruence_of_intertwining : definable_translated_frame) (R : ℕ → Prop)
    (hR : ∀ (Γ : BoundedCoefficientFamily) (b : Γ.α → ℕ), GeometricallyPrimeLinearPresentation Γ b → DefinableFormula Γ fun z => R (b z)) (Q : ∀ T p : ℕ, ℕ → ℕ → (Fin T → ℂ) → (Fin p → ℂ) → Prop)
    (hQ : ∀ (Γ : BoundedCoefficientFamily) (T E b p : Γ.α → ℕ) (y : ∀ a, Fin (T a) → ℂ) (τ : ∀ a, Fin (p a) → ℂ), GeometricallyPrimeLinearPresentation Γ T → GeometricallyPrimeLinearPresentation Γ E → GeometricallyPrimeLinearPresentation Γ b → GeometricallyPrimeLinearPresentation Γ p →
      complex_coordinate_condition Γ y → complex_coordinate_condition Γ τ → DefinableFormula Γ fun a => Q (T a) (p a) (E a) (b a) (y a) (τ a)) :
    modular_divisibility_predicate_condition fun D k E => 0 < D.a ∧ R D.b → D.TranslatedThresholdFamily k → coordinate_polynomial_bound (exists_uniform_residue_bound D.y) (D.N - (D.n + 1)) D.e (analytic_germ_comparison_1 D.G) →
      ∃ p ≤ k, ∃ τ : Fin p → ℂ, Q D.T p E k D.y τ ∧ TranslatedFrame k (analytic_germ_comparison_1 D.G) D.y τ := by
  intro Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have h1 : DefinableFormula Γ fun z => 0 < (D z).a ∧ R (D z).b := ana_103 K (padic_inv_norm_le_of_dvd K (algebraic_relation_of_cofinite_specializations 1) ha) (hR Γ _ hb)
  have h2 := ge Γ D k hs hN hn hd ha hb he hT hk hG hy hg
  have h3 := go Γ D (fun z => (D z).N - ((D z).n + 1)) hs hN hn hd ha hb he hT (prime_linear_presentation_sub K hN (prime_linear_presentation_add K hn (algebraic_relation_of_cofinite_specializations 1))) hG hy hg
  have h5 : ∀ (Θ : BoundedCoefficientFamily) (σ : Θ.α → Γ.α), DifferentialLieComparison Γ Θ σ → ∀ (p : Θ.α → ℕ) (τ : ∀ c, Fin (p c) → ℂ), GeometricallyPrimeLinearPresentation Θ p → complex_coordinate_condition Θ τ → DefinableFormula Θ fun c =>
      Q (D (σ c)).T (p c) (E (σ c)) (k (σ c)) (D (σ c)).y (τ c) ∧ TranslatedFrame (k (σ c)) (analytic_germ_comparison_1 (D (σ c)).G) (D (σ c)).y (τ c) := by
    intro Θ σ m p τ hp hτ
    have m' : DifferentialLieComparison (Γ.reindex_sigma_of_admissible fun z => Fin ((D z).s + 1)) (Θ.reindex_sigma_of_admissible fun c => Fin ((D (σ c)).s + 1)) fun b => ⟨σ b.1, b.2⟩ :=
      ((K.mor Γ fun z => Fin ((D z).s + 1)).2.2.2.2.2 _ _ (exists_computable_bound K m (eq_of_pairing_eq_on_submodule K Θ fun c => Fin ((D (σ c)).s + 1)))).2.1 _
        (is_hypersurface_presentation_snd K Θ fun c => Fin ((D (σ c)).s + 1))
    have g1 : InseparableResidueComparison Θ fun c => (D (σ c)).G := (coordinate_components_invariant_1 K m' hG :)
    have g2 : complex_coordinate_condition Θ fun c => (D (σ c)).y := (coordinate_condition_comp K m hy :)
    have lift_compatibility_of_intertwining : complex_coordinate_condition Θ fun c (u : Fin (D (σ c)).N × Fin (D (σ c)).N) => (D (σ c)).g u.1 u.2 := (coordinate_condition_comp K m hg :)
    exact ana_103 K (hQ Θ _ _ _ p _ τ (mul_le_small_rpow K m hT) (mul_le_small_rpow K m hE) (mul_le_small_rpow K m hk) hp g2 hτ)
      (local_congruence_of_intertwining Θ (fun c => D (σ c)) (fun c => k (σ c)) (mul_le_small_rpow K m hs) (mul_le_small_rpow K m hN) (mul_le_small_rpow K m hn) (mul_le_small_rpow K m hd) (mul_le_small_rpow K m ha) (mul_le_small_rpow K m hb)
        (mul_le_small_rpow K m he) (mul_le_small_rpow K m hT) (mul_le_small_rpow K m hk) g1 g2 lift_compatibility_of_intertwining p τ hp hτ)
  have h4 : DefinableFormula Γ fun z => ∃ p ≤ k z, ∃ τ : Fin p → ℂ, Q (D z).T p (E z) (k z) (D z).y τ ∧ TranslatedFrame (k z) (analytic_germ_comparison_1 (D z).G) (D z).y τ :=
    definable_bounded_exists K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, Q (D z).T p (E z) (k z) (D z).y τ ∧ TranslatedFrame (k z) (analytic_germ_comparison_1 (D z).G) (D z).y τ)
      fun Δ σ m p hp => definable_exists_coordinates K (analytic_relation_fraction K hp) (Φ := fun b τ => Q (D (σ b)).T (p b) (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
        TranslatedFrame (k (σ b)) (analytic_germ_comparison_1 (D (σ b)).G) (D (σ b)).y τ) fun Θ σ' m' τ hτ =>
          h5 Θ (fun c => σ (σ' c)) (exists_computable_bound K m m') (fun c => p (σ' c)) τ (mul_le_small_rpow K m' hp) hτ
  exact res_100 K h1 (res_100 K h2 (res_100 K h3 h4))

theorem polynomial_conditions_of_finite_data : EffectiveLevelHypotheses → translated_threshold_family_definable → definable_coordinate_polynomial_bound → definable_translated_frame → modular_divisibility_predicate_condition modular_divisibility_condition ∧ (definable_valuation_tuple_condition → modular_divisibility_predicate_condition modular_divisibility_bound_1) := fun f ge go local_congruence_of_intertwining =>
  ⟨h_arg_4841.addition_formula_derivatives f.toNormalLevelSubgroup ge go local_congruence_of_intertwining (· = 0) (fun _ _ h => symplectic_similitude_restriction (padic_inv_norm_le_of_dvd f.toNormalLevelSubgroup h (algebraic_relation_of_cofinite_specializations 0)) fun _ => Nat.le_zero.symm)
      (fun _ _ E k y τ => bounded_parameter_condition E k y τ) fun Γ _ E b p y τ hT => f.nat_identity Γ _ (analytic_relation_fraction f.toNormalLevelSubgroup hT) E b p y τ,
    fun t => h_arg_4841.addition_formula_derivatives f.toNormalLevelSubgroup ge go local_congruence_of_intertwining (0 < ·) (fun _ _ h => padic_inv_norm_le_of_dvd f.toNormalLevelSubgroup (algebraic_relation_of_cofinite_specializations 1) h)
      (fun _ _ E k y τ => has_bounded_period_chart_presentation E k y τ) fun Γ _ E b p y τ hT => t Γ _ (analytic_relation_fraction f.toNormalLevelSubgroup hT) E b p y τ⟩

end ProjectiveVarieties_1.E
