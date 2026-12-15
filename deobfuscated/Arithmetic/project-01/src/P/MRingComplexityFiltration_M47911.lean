import P.BoundedCoefficientFamily_M75164
import P.PolynomialExpressionBoundMapOfMonomial_M54694

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.N
open Matrix Complex Filter Topology finite_scale_index.IsHypersurfacePresentation
variable (D : IsHypersurfacePresentation)

def exists_integral_commutator_expansion (R : Type) [CommRing R] (x x' : complex_coordinate_condition D.n R) : complex_coordinate_condition D.n R := ad D.L R x *ᵥ x'
def ProductFieldAutomorphism {R : Type} [CommRing R] (g : transform_compatible D.n R) : Prop := IsUnit g.det ∧ ∀ x, g * ad D.L R x = ad D.L R (g *ᵥ x) * g
def real_pair_transform_condition (g : transform_compatible D.n ℂ) (x y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧ D.exi_101 y *ᵥ (block_mem_lie_algebra_iff y - g *ᵥ block_mem_lie_algebra_iff x) = block_mem_lie_algebra_iff y - g *ᵥ block_mem_lie_algebra_iff x
def exists_rational_intertwiner_of_weight_vanishing (y : complex_coordinate_condition D.n ℝ) : transform_compatible D.n ℝ := 1 + (2 : ℝ) • ad D.L ℝ y ^ 2
abbrev Mie_100 (n : ℕ) := Fin n → Fin n → ℂ

def analytic_matrix_condition_17 : Prop := ∀ D : IsHypersurfacePresentation, (∀ y₁ ∈ D.X, ContinuousOn (D.co y₁) D.X ∧ ∀ y ∈ D.X, D.pm y₁ *ᵥ D.co y₁ y = D.co y₁ y ∧
    D.PeriodUniformization (D.co y₁ y) y₁ y ∧ (D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)).det ≠ 0 ∧
    ∀ O ∈ 𝓝[D.X] y, D.co y₁ '' O ∈ 𝓝[{ξ | D.pm y₁ *ᵥ ξ = ξ}] D.co y₁ y) ∧
  ∀ Z : complex_coordinate_condition D.n ℝ, ProductFieldAutomorphism D (NormedSpace.exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, NormedSpace.exp (ad D.L ℝ Z) *ᵥ y ∈ D.X
def zilber_pink_height_bound_13 : Prop := ∀ D : IsHypersurfacePresentation, (∀ Z, ad D.L ℂ Z ^ 3 = 0 → ProductFieldAutomorphism D (D.e2 Z)) ∧
  (∀ (a : D.CompactDomainData) z z', D.e2 (a.complex_linear_combination_1 (z + z')) = D.e2 (a.complex_linear_combination_1 z) * D.e2 (a.complex_linear_combination_1 z')) ∧ ∀ x ∈ D.X, ProductFieldAutomorphism D (exists_rational_intertwiner_of_weight_vanishing D x) ∧
    (∀ ξ, D.pm x *ᵥ ξ = ξ → ad D.L ℂ ξ ^ 3 = 0) ∧
    (∀ v : transform_compatible D.n ℝ, D.weighted_witt_matrix_condition (v.map ofReal) x → v * ad D.L ℝ x = ad D.L ℝ x * v) ∧ ∀ g y, ProductFieldAutomorphism D g → real_pair_transform_condition D g x y →
      (∀ y', real_pair_transform_condition D g x y' → y' = y) ∧ (∀ g' y', ProductFieldAutomorphism D g' → (real_pair_transform_condition D g' y y' ↔ real_pair_transform_condition D (g' * g) x y')) ∧
      ∀ v, D.weighted_witt_matrix_condition v y ↔ D.weighted_witt_matrix_condition (g⁻¹ * v * g) x
def theta_locus_cardinality_criterion : Prop := ∀ D : IsHypersurfacePresentation, ∀ y₀ ∈ D.X, ∀ y₁ ∈ D.X, ∃ Φ : Mie_100 D.n → complex_coordinate_condition D.n ℂ, AnalyticAt ℂ Φ (1 : transform_compatible D.n ℂ) ∧
  (∀ Z, y₀ = y₁ → fderiv ℂ Φ (1 : transform_compatible D.n ℂ) (ad D.L ℂ Z) = D.pm y₀ *ᵥ Z) ∧ ∀ O ∈ 𝓝[D.X] y₁,
    ∀ᶠ g in 𝓝 (1 : transform_compatible D.n ℂ), ProductFieldAutomorphism D g → ∃ y ∈ O, real_pair_transform_condition D g y₁ y ∧ D.co y₀ y = Φ g
def continuous_measure_condition_2 : Prop := analytic_matrix_condition_17 → zilber_pink_height_bound_13 → theta_locus_cardinality_criterion
def filtration_analytic_differential_condition : Prop := ∀ (D : IsHypersurfacePresentation) (a : D.CompactDomainData), ∀ x₀ ∈ D.X, ∃ (k : ℕ) (ξ : Fin k → complex_coordinate_condition D.n ℂ), (∀ i, D.pm x₀ *ᵥ ξ i = ξ i) ∧
  (∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.X] x₀, ∃ p ∈ O,
    real_pair_transform_condition D (D.e2 (a.complex_linear_combination_1 p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x) ∧
  ∃ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ p ∈ O, ∀ p' ∈ O, ∀ x,
    real_pair_transform_condition D (D.e2 (a.complex_linear_combination_1 p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x → real_pair_transform_condition D (D.e2 (a.complex_linear_combination_1 p'.1) * D.e2 (∑ i, p'.2 i • ξ i)) x₀ x → p = p'
def analytic_differential_condition_6 : Prop := analytic_matrix_condition_17 → zilber_pink_height_bound_13 → theta_locus_cardinality_criterion → filtration_analytic_differential_condition
def bounded_coordinate_set {D : IsHypersurfacePresentation} (a : D.CompactDomainData) (B : ℝ) : Set (complex_coordinate_condition D.n ℝ) := {y | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ a.K,
  D.PeriodUniformization (a.complex_linear_combination_1 fun j => I * t j) x y ∧ ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
def compact_domain_coordinate_bound : Prop := ∀ (D : IsHypersurfacePresentation) (a : D.CompactDomainData), ∃ B, a.set ⊆ bounded_coordinate_set a B
def polynomial_method_hypothesis_1 : Prop := indexed_box_principle fun D M κ _ θ => ∀ a : D.CompactDomainData, ∀ x₀ ∈ a.K, ∃ η : ℝ, 0 < η ∧
  ∃ Θ : (Fin a.m → ℂ) × complex_coordinate_condition D.n ℂ → κ → ℂ, AnalyticOnNhd ℂ Θ (Metric.ball 0 (Real.exp (Real.pi * η / M)) ×ˢ
    Metric.ball (D.co D.y₀ x₀) η) ∧ ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.PeriodUniformization (a.complex_linear_combination_1 z) x y →
      SiegelGeometry.HomogeneousEliminationData (Θ (fun j => SiegelGeometry.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
def siegel_polynomial_comparison : Prop := SiegelGeometry.Count_1.analytic_polynomial_comparison_1 → SiegelGeometry.F.zilber_pink_height_conjecture → zilber_pink_height_bound_13 → theta_locus_cardinality_criterion → filtration_analytic_differential_condition → compact_domain_coordinate_bound → polynomial_method_hypothesis_1 → differential_field_condition_15

def analytic_differentiability_condition_18 : Prop := ∀ (ι A : Type) [Fintype ι] (𝒰 : Ultrafilter A) (l : A → ι → ℝ), ∃ (a : ι → ℤ) (φ : A → ι → ℝ) (C : ℝ),
  (∀ᶠ y in (𝒰 : Filter A), ∀ i, |l y i - φ y i| ≤ C) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∀ y, ∑ i, m i * φ y i = 0) ∧
    (0 < ∑ i, m i * a i → Tendsto (fun y => ∑ i, m i * φ y i) (𝒰 : Filter A) atTop)
structure Mri_100 (W : ℤ → RootCorootAxioms D.n) : Prop where
  anti : Antitone W
  level_seven_fiber_relations : ∃ b, W b = ⊥ ∧ W (-b) = ⊤
  exists_integral_commutator_expansion : ∀ b c, ∀ x ∈ W b, ∀ x' ∈ W c, exists_integral_commutator_expansion D ℚ x x' ∈ W (b + c)
  dual : ∀ b x, x ∈ W (-b) ↔ ∀ x' ∈ W (b + 1), x ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x' = 0
structure WeightFiltrationSplitting (W : ℤ → RootCorootAxioms D.n) (y H : complex_coordinate_condition D.n ℝ) (f : ℤ →₀ complex_coordinate_condition D.n ℝ) : Prop where
  mem : y ∈ D.X ∧ H ∈ D.pp y
  transfer_invariant_valuation_predicate : ∀ b, ∀ x ∈ derivation_residue_set (W b), exists_integral_commutator_expansion D ℝ H x - (b : ℝ) • x ∈ derivation_residue_set (W (b + 1))
  cmp : (f.sum fun _ x => x) = y ∧ ∀ b, exists_integral_commutator_expansion D ℝ H (f b) = (b : ℝ) • f b
def ultrafilter_weight_splitting_principle : Prop := ∀ (D : IsHypersurfacePresentation) P (c : ℝ) (𝒰 : Ultrafilter (complex_coordinate_condition D.n ℝ)), 0 < c → (∀ᶠ y in (𝒰 : Filter _), D.CompatibleValuationFamily P c y) →
  ∃ W y₁ H f, Mri_100 D W ∧ WeightFiltrationSplitting D W y₁ H f ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ y in (𝒰 : Filter _), ∃ Z ∈ derivation_residue_set (W 0), ‖Z‖ < ε ∧
    ∃ φ : ℤ → ℝ, MonotoneOn φ (insert 0 f.support) ∧ (∀ b, φ (-b) = -φ b) ∧
      y = NormedSpace.exp (ad D.L ℝ Z) *ᵥ f.sum fun b x => Real.exp (φ b) • x
def analytic_differential_condition_51 : Prop := SiegelGeometry.coordinate_degree_condition → analytic_matrix_condition_17 → zilber_pink_height_bound_13 → theta_locus_cardinality_criterion → analytic_differentiability_condition_18 → ultrafilter_weight_splitting_principle
structure OrthogonalCoordinateConditions (y : complex_coordinate_condition D.n ℝ) {ι : Type} [Fintype ι] (e : ι → complex_coordinate_condition D.n ℝ) : Prop where
  adjoint_commutator_estimate : ∀ i j, exists_integral_commutator_expansion D ℝ (e i) (e j) = 0 ∧ (i ≠ j → exists_integral_commutator_expansion D ℝ (e i) (exists_rational_intertwiner_of_weight_vanishing D y *ᵥ e j) = 0)
  com_108 : ∀ i, exists_integral_commutator_expansion D ℝ (y - ∑ j, (e j + exists_rational_intertwiner_of_weight_vanishing D y *ᵥ e j)) (e i) = 0
  sl2 : ∀ i, exists_integral_commutator_expansion D ℝ (exists_integral_commutator_expansion D ℝ (e i) (exists_rational_intertwiner_of_weight_vanishing D y *ᵥ e i)) (e i) = -(2 : ℝ)⁻¹ • e i
  nil : ∀ s t : Finset ι, Disjoint s t → ad D.L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, exists_rational_intertwiner_of_weight_vanishing D y *ᵥ e i) ^ 3 = 0
def special_locus_height_condition : Prop := ∀ D : IsHypersurfacePresentation, ∀ y ∈ D.X, ∀ H ∈ D.pp y, ∃ (r : ℕ) (e : Fin r → complex_coordinate_condition D.n ℝ) (l : Fin r → ℝ), StrictAnti l ∧
  (∀ i, 0 < l i ∧ e i ≠ 0) ∧ OrthogonalCoordinateConditions D y e ∧ H = ∑ i, (-2 * l i) • exists_integral_commutator_expansion D ℝ (e i) (exists_rational_intertwiner_of_weight_vanishing D y *ᵥ e i)
def joint_eigenvalue_integrality_and_bound : Prop := ∀ (D : IsHypersurfacePresentation) (ι : Type) [Fintype ι] (e : ι → complex_coordinate_condition D.n ℝ), ∀ y ∈ D.X, OrthogonalCoordinateConditions D y e →
  ∀ (m : ι → ℝ) x, x ≠ 0 → (∀ i, exists_integral_commutator_expansion D ℝ ((-4 : ℝ) • exists_integral_commutator_expansion D ℝ (e i) (exists_rational_intertwiner_of_weight_vanishing D y *ᵥ e i)) x = m i • x) →
    ∑ i, |m i| ≤ 2 ∧ ∀ i, (∃ k : ℤ, m i = k) ∧ (m i < 0 → exists_integral_commutator_expansion D ℝ (e i) x ≠ 0)
def complexity_derivative_condition : Prop := ∀ (D : IsHypersurfacePresentation) (ι : Type) [Fintype ι] (e : ι → complex_coordinate_condition D.n ℝ) (t : ι → ℝ), ∀ y ∈ D.X, OrthogonalCoordinateConditions D y e →
  (∀ i, 0 < t i) → D.PeriodUniformization (I • block_mem_lie_algebra_iff (∑ i, (-2 * (t i - 1)) • e i)) y
    (y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • exists_rational_intertwiner_of_weight_vanishing D y *ᵥ e i))
def top {D : IsHypersurfacePresentation} (f : ℤ →₀ complex_coordinate_condition D.n ℝ) (b : ℤ) : complex_coordinate_condition D.n ℝ := f.sum fun c x => if b ≤ c then (-2 : ℝ) • x else 0
def signed_level_modular_matrix_condition : Prop := ∀ (D : IsHypersurfacePresentation) W y H f, Mri_100 D W → WeightFiltrationSplitting D W y H f → ∃ (U : ℤ → RootCorootAxioms D.n) (η : ℝ), 0 < η ∧ Antitone U ∧
  (∀ x ∈ U 1, ∀ x' ∈ U 1, exists_integral_commutator_expansion D ℚ x x' = 0 ∧ ∀ x'' ∈ U 1, ad D.L ℚ x * ad D.L ℚ x' * ad D.L ℚ x'' = 0) ∧
  (∀ b, 0 < b → top f b ∈ derivation_residue_set (U b) ∧ ∀ z ∈ W 0, ∀ x ∈ U b, exists_integral_commutator_expansion D ℚ z x ∈ U b) ∧ ∀ Y ∈ PointedCone.hull ℝ
    {N | ∃ b, 0 < b ∧ N ∈ derivation_residue_set (U b) ∧ ‖N - top f b‖ < η}, ∀ Y' ∈ derivation_residue_set (U 1), ‖Y'‖ < η → ∃ y', D.PeriodUniformization (I • block_mem_lie_algebra_iff (Y + Y')) y y'
def modular_matrix_of_filtration_and_measure : Prop := zilber_pink_height_bound_13 → special_locus_height_condition → joint_eigenvalue_integrality_and_bound → complexity_derivative_condition → signed_level_modular_matrix_condition
def derivative_growth_hypothesis : Prop := analytic_matrix_condition_17 → zilber_pink_height_bound_13 → theta_locus_cardinality_criterion → ultrafilter_weight_splitting_principle → special_locus_height_condition → complexity_derivative_condition → signed_level_modular_matrix_condition → ∀ (D : IsHypersurfacePresentation) P (c : ℝ), 0 < c →
  ∃ (𝒞 : Set D.CompactDomainData) (B : ℝ), 𝒞.Finite ∧ ∀ y, D.CompatibleValuationFamily P c y → ∃ a ∈ 𝒞, y ∈ bounded_coordinate_set a B

def intermediate_field_matrix_condition_4 : Prop := ∀ (n : ℕ) (s : Set (Fin n)) (R : ℝ) (f : (Fin n → ℂ) → ℂ),
  DifferentiableOn ℂ f {q ∈ Metric.ball 0 R | ∀ j ∈ s, q j ≠ 0} →
  (∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → ∀ j ∈ s, Tendsto (fun w => w * f (Function.update q j w)) (𝓝[≠] 0) (𝓝 0)) →
  ∃ F, AnalyticOnNhd ℂ F (Metric.ball 0 R) ∧ ∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → F q = f q

end finite_scale_index.N
