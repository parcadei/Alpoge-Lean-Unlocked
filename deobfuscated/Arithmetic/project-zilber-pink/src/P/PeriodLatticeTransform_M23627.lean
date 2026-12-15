import P.BoundedIntegralSolution_M48262
import P.ConjugateProjectorIntertwining_M95955
import P.RationalAdjointSpan_M57200

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.G
open Matrix MvPolynomial Filter Topology finite_scale_index.holds_after_finite_extension
open SiegelGeometry (complex_family_growth exists_uniform_residue_bound)
variable (D : IsHypersurfacePresentation)

def column_condition (y : complex_coordinate_condition D.n ℝ) (Q : transform_compatible D.n ℂ) : Prop := (1 - D.exi_101 y) * Q = 0 ∧ ∃ u, Q * u = D.exi_101 y
def period_lattice_transform {n m : ℕ} (c : Option (Fin m) × Option (Fin m) → transform_compatible n ℂ) (η : Fin m → ℂ) : transform_compatible n ℂ :=
  ∑ a, (a.1.elim 1 η * a.2.elim 1 η) • c a
def generator_of_polynomial_representation {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (h : MvPolynomial κ ℂ) (y : A) (o : Option κ) : ℂ :=
  o.elim (eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ y) h)⁻¹ (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ y)
def period_function_space_2 (M : ℕ) (S : Set (complex_coordinate_condition D.n ℝ)) : Prop := ∃ U y, D.lie_subspace_compatible U y ∧ S = mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y)

def is_admissible_selector : Prop := indexed_box_principle fun D _ κ _ θ => ∀ c : HomogeneousConePresentation D, ∀ y₁ ∈ D.X, ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ)
  (H : (Fin c.N → ℂ) → transform_compatible D.n ℂ) (X : Fin c.N → (Fin c.N → ℂ) → Fin c.N → ℂ) (a : Fin c.N → Option κ → MvPolynomial (Option κ) ℂ)
  (B : Fin c.N → transform_compatible D.n (MvPolynomial (Option κ) ℂ)), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
  (∀ i, AnalyticOnNhd ℂ (fun v => θ (c.pt v) i) c.Ω) ∧
  (∀ z, (∀ f, (∀ y ∈ D.X, eval (θ y) h ≠ 0 → eval (generator_of_polynomial_representation θ c₀ h y) f = 0) → eval z f = 0) →
    ∃ y ∈ D.X, eval (θ y) h ≠ 0 ∧ generator_of_polynomial_representation θ c₀ h y = z) ∧
  ∀ v ∈ c.Ω, eval (θ (c.pt v)) h ≠ 0 → θ (c.pt v) c₀ ≠ 0 ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
    D.exi_101 D.y₀ * H v * D.exi_101 (c.pt v) = H v * D.exi_101 (c.pt v) ∧ D.exi_101 (c.pt v) * (H v)⁻¹ * D.exi_101 D.y₀ = (H v)⁻¹ * D.exi_101 D.y₀ ∧
    (∀ z, ∃ r : Fin c.N → ℂ, z = ∑ k, r k • X k v) ∧ ∀ k, AnalyticAt ℂ (X k) v ∧
      (∀ o, fderiv ℂ (fun v => generator_of_polynomial_representation θ c₀ h (c.pt v) o) v (X k v) = eval (generator_of_polynomial_representation θ c₀ h (c.pt v)) (a k o)) ∧
      ∀ p q, fderiv ℂ (fun v => H v p q) v (X k v) = ((B k).map (eval (generator_of_polynomial_representation θ c₀ h (c.pt v))) * H v) p q
def polynomial_atlas_analytic_regularity : Prop := indexed_box_principle fun D M κ _ θ => ∀ (c : HomogeneousConePresentation D) W W' (c₀ : κ) U y, SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W →
  SiegelGeometry.F.Closed_1 D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W' → ¬ W ⊆ W' → (∀ x ∈ D.X, x ∉ W' → θ x c₀ ≠ 0) → D.lie_subspace_compatible U y →
  W ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y) → ∃ γ ∈ D.norm_kronecker_eq_mul M, ∃ (j : Fin (SiegelGeometry.F.dim D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W) → κ)
    (s : (Fin (SiegelGeometry.F.dim D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W) → ℂ) → Fin c.N → ℂ), AnalyticAt ℂ s 0 ∧ s 0 ∈ c.Ω ∧ c.pt (s 0) ∉ W' ∧
    ∀ᶠ τ in 𝓝 0, c.pt (s τ) ∈ W ∩ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y ∧
      ∀ i, SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt (s τ)) (j i) = SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (c.pt (s 0)) (j i) + τ i
def compatible_threshold_extension_criterion : Prop := ∀ (D : IsHypersurfacePresentation) (c : HomogeneousConePresentation D) U y₁, D.lie_subspace_compatible U y₁ → ∃ (q : _ → transform_compatible D.n ℂ) (η : (Fin c.N → ℂ) → Fin (D.dyadic_quadratic_valuation_bound U y₁) → ℂ)
  (R : (Fin c.N → ℂ) → transform_compatible D.n ℂ), (∀ y ∈ D.X, ∀ z, column_condition D y (period_lattice_transform q z) → y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁) ∧ ∀ v ∈ c.Ω, AnalyticAt ℂ η v ∧
    (∀ i i', AnalyticAt ℂ (fun v => R v i i') v) ∧ (c.pt v ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁ → (1 - D.exi_101 (c.pt v)) * period_lattice_transform q (η v) = 0 ∧
      period_lattice_transform q (η v) * R v * D.exi_101 (c.pt v) = D.exi_101 (c.pt v))
def analytic_polynomial_hypothesis : Prop := ∀ (D : IsHypersurfacePresentation) (y : ℂ → complex_coordinate_condition D.n ℝ) (Q : ℂ → transform_compatible D.n ℂ) (a : ℕ), D.PowerSeriesIntegralModel y → SiegelGeometry.DifferentiablePointGerm (exists_uniform_residue_bound Q) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, column_condition D (y t) (Q t)) → complex_family_growth a (exists_uniform_residue_bound Q) → complex_family_growth a fun t => D.co D.y₀ (y t)
def siegel_family_number_field_valuation_condition : Prop := indexed_box_principle fun D M κ _ θ => ∀ U, ∃ (𝓡 : Finset (MvPolynomial (κ ⊕ κ) ℂ)) (m : ℕ),
  (∀ y, D.lie_subspace_compatible U y → D.dyadic_quadratic_valuation_bound U y = m) ∧ ∀ p ∈ D.X, ∀ q ∈ D.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
    ((∀ f ∈ 𝓡, eval (Sum.elim (a • θ p) (b • θ q)) f = 0) ↔
      ∃ y, D.lie_subspace_compatible U y ∧ p ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {y} ∧ q ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y))
def period_height_and_countable_cover_condition : Prop := indexed_box_principle fun D M _ _ θ => SiegelGeometry.F.zilber_pink_height_bound_2 D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) (period_function_space_2 D M) ∧
  ∀ W (𝒞 : Set (Set (complex_coordinate_condition D.n ℝ))), SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W → 𝒞.Countable →
    (∀ Z ∈ 𝒞, SiegelGeometry.F.Closed_1 D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
def intermediate_field_polynomial_condition_15 : Prop := indexed_box_principle fun D M _ _ θ => ∀ V, SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) V → ∃ 𝒰 : Set (RootCorootAxioms D.n), 𝒰.Finite ∧
  ∀ W, SiegelGeometry.F.domain_pair_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) (period_function_space_2 D M) V W → ∃ U ∈ 𝒰, ∃ y, D.lie_subspace_compatible U y ∧
    IsLeast {S | period_function_space_2 D M S ∧ W ⊆ S} (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y))
def polynomial_differentiability_condition_2 : Prop := analytic_extension_condition_55 → differential_continuity_condition_36 → is_admissible_selector → polynomial_atlas_analytic_regularity → compatible_threshold_extension_criterion → analytic_polynomial_hypothesis → siegel_family_number_field_valuation_condition → period_height_and_countable_cover_condition → holds_for_admissible_forms → alg_of_size_of_invariant_siegel_quot → F.CanonicalHeights_1 → F.continuous_polynomial_condition_36 → intermediate_field_polynomial_condition_15
def analytic_differentiability_condition_38 : Prop := absolute_value_hypothesis → holds_for_admissible_forms → alg_of_size_of_invariant_siegel_quot → bounded_relation_of_valuation_cover → analytic_polynomial_hypothesis → period_height_and_countable_cover_condition → intermediate_field_polynomial_condition_15 → CompatibleThresholdExtension

end finite_scale_index.G
