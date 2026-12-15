import P.IntegralityAndDegreeGrowthBounds_M83139

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

def BoundaryClosedFlags.flag_functional {X : Type} {n : ℕ} (U : BoundaryClosedFlags X (n + 1)) (φ : X → ℝ) : ℝ :=
  sSup {b | ∀ᶠ L in exists_finite_coordinates_of_rel_prime n, (U.exists_branched_fibers_and_pullback L).residue_degree_eq_finrank_of_surjective φ = b}

def BoundaryClosedFlags.flag_vanishing_condition {X : Type} {n : ℕ} (U : BoundaryClosedFlags X n) (f : X → ℂ) (ξ : Space_1 n) (μ : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.exists_nearby_value_with_bounded_finset ζ, ‖f x‖ ≤ C * ‖ζ - ξ‖ ^ μ

def BoundaryClosedFlags.rooted_direction_relation {X : Type} [TopologicalSpace X] {n : ℕ} (U V : BoundaryClosedFlags X n) (φ : X → ℝ) : Prop :=
  (∃ J, U.has_unit_multiplier V J) ∧ ∃ h ∈ V.derivation_coordinate_valuation (φ - V.α), h ≠ 0

namespace valued_extension_condition_1

def uniform_dimension_bound_under_perturbation : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (χ : X → ℝ), U.radial_contraction_condition → U.IsMeromorphicUnitAtCusp χ →
  ∃ c : ℕ, ∀ φ, U.IsMeromorphicUnitAtCusp φ → ∀ t ∈ Icc (-1 : ℝ) 1, dim (U.exists_spanning_families_of_power_bound (φ + t • χ)) ≤ dim (U.exists_spanning_families_of_power_bound (φ + (c : ℝ) • U.α)) ∧
    dim (U.derivation_coordinate_valuation (φ + t • χ)) ≤ dim (U.derivation_coordinate_valuation (φ + (c : ℝ) • U.α))

def pullback_dimension_mono_under_shift : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : BoundaryClosedFlags X n)
  (π : X' → X) (d : ℕ) (φ β : X → ℝ) (h : X → ℂ) (k : ℕ), U.radial_contraction_and_connected → U.Isc_100 π d → U.IsMeromorphicUnitAtCusp φ → U.IsMeromorphicUnitAtCusp β →
  h ∈ U.derivation_coordinate_valuation β → h ≠ 0 → dim (U.exists_spanning_families_of_power_bound φ) ≤ dim (U.exists_spanning_families_of_power_bound (φ + (k : ℝ) • β)) ∧
    dim ((U.pull π).exists_spanning_families_of_power_bound (φ ∘ π)) ≤ dim ((U.pull π).exists_spanning_families_of_power_bound ((φ + (k : ℝ) • β) ∘ π))

def frequently_dimension_lower_bound_1 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (φ : X → ℝ) (c : ℝ), U.radial_contraction_condition →
  U.IsMeromorphicUnitAtCusp φ → (∀ χ, U.IsMeromorphicUnitAtCusp χ → (∃ᶠ s : ℝ in atTop, c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (s • φ + χ))) →
    c ≤ U.compact_chart_density_gluing φ) ∧
  (c < U.compact_chart_density_gluing φ → ∀ ε > (0 : ℝ), ∃ᶠ k : ℕ in atTop,
    c * k ^ (n + 1) ≤ (n + 1).factorial * dim (U.derivation_coordinate_valuation ((k : ℝ) • (φ + ε • U.α))))

def directional_differentiability_condition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (φ : X → ℝ), U.radial_contraction_and_connected →
  U.IsMeromorphicUnitAtCusp φ → 0 ≤ U.compact_chart_density_gluing φ ∧ (∀ c > (0 : ℝ), U.compact_chart_density_gluing (c • φ) = c ^ (n + 1) * U.compact_chart_density_gluing φ) ∧
  Tendsto (fun ε : ℝ => U.compact_chart_density_gluing (φ + ε • U.α)) (𝓝[>] 0) (𝓝 (U.compact_chart_density_gluing φ)) ∧
  (∀ β, U.IsMeromorphicUnitAtCusp β → U.EffectiveForm_1 β → ∀ t ≥ (0 : ℝ), U.compact_chart_density_gluing φ ≤ U.compact_chart_density_gluing (φ + t • β)) ∧ (∀ B, U.SeparatedBasisData B → U.EffectiveForm_1 B) ∧
  (U.Le 0 φ → U.EffectiveForm_1 φ) ∧ (0 < U.compact_chart_density_gluing φ → ∀ ε > (0 : ℝ), U.EffectiveForm_1 (φ + ε • U.α)) ∧
  (∀ c > (0 : ℝ), U.EffectiveForm_1 φ → ∀ ε > (0 : ℝ), U.EffectiveForm_1 (c • φ + ε • U.α)) ∧ ∃ c : ℕ, U.EffectiveForm_1 ((c : ℝ) • U.α - φ)

def continuous_map_condition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : BoundaryClosedFlags X (n + 1)) (J : X → ℂ) (φ : X → ℝ),
  U.radial_contraction_and_connected → U.has_unit_multiplier V J → U.IsMeromorphicUnitAtCusp φ → V.compact_chart_density_gluing φ = U.compact_chart_density_gluing φ ∧ (V.EffectiveForm_1 φ ↔ U.EffectiveForm_1 φ)

def InvariantPairHypotheses : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V V' : BoundaryClosedFlags X n) (J J' : X → ℂ), U.radial_contraction_and_connected →
  U.has_unit_multiplier V J → U.has_unit_multiplier V' J' → ∃ (T : BoundaryClosedFlags X n) (I I' : X → ℂ), T.p = U.p ∧ V.has_unit_multiplier T I ∧ V'.has_unit_multiplier T I'

def cusp_pullback_density_le : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : BoundaryClosedFlags X (n + 1))
  (π : X' → X) (e : ℕ) (φ : X → ℝ), U.radial_contraction_and_connected → U.Isc_100 π e → U.IsMeromorphicUnitAtCusp φ → (U.pull π).compact_chart_density_gluing (φ ∘ π) ≤ e * U.compact_chart_density_gluing φ

def differentiable_map_condition_1 : Prop := ∀ (n : ℕ) (R : ℕ → ℝ),
  (∀ a b : ℝ, (∀ m : ℕ, 1 ≤ m → (fwdDiff 1)^[n] R m = m * a + b) →
    Tendsto (fun m : ℕ => (n + 1).factorial * R m / m ^ (n + 1)) atTop (𝓝 a) ∧
      (a = 0 → Tendsto (fun m : ℕ => n.factorial * R m / m ^ n) atTop (𝓝 b))) ∧
  ∀ (h γ A : ℝ) (M : ℕ), (∀ m : ℕ, 1 ≤ m → m * h + (n * h + γ) / 2 ≤ (fwdDiff 1)^[n] R m) →
    (∀ m ∈ Icc 1 n, |R m - m ^ (n + 1) * h / (n + 1).factorial| ≤ A) →
      M.choose n * (γ / 2) - 2 ^ n * A * ∑ k ∈ Finset.range n, (M.choose k : ℝ) ≤
        R (M + 1) - (M + 1) ^ (n + 1) * h / (n + 1).factorial

def finrank_span_pow_bound_by_trdeg : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)), U.radial_contraction_condition →
  (∀ φ, U.IsMeromorphicUnitAtCusp φ → (∀ᶠ L in exists_finite_coordinates_of_rel_prime n, (U.exists_branched_fibers_and_pullback L).residue_degree_eq_finrank_of_surjective φ = U.flag_functional φ) ∧ (∀ c : ℝ, U.flag_functional (c • φ) = c * U.flag_functional φ) ∧
    ∀ ψ, U.IsMeromorphicUnitAtCusp ψ → U.flag_functional (φ + ψ) = U.flag_functional φ + U.flag_functional ψ) ∧ ∀ B, U.SeparatedBasisData B → 0 ≤ U.flag_functional B ∧
  Tendsto (fun m : ℕ => ((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (B + (m : ℝ) • U.α)) : ℝ) / m ^ (n + 1)) atTop (𝓝 U.finrank_adjoin_le_card_of_galois_labels) ∧
  Tendsto (fun m : ℕ => (n.factorial * (dim (U.exists_spanning_families_of_power_bound (B + (m : ℝ) • U.α)) - dim (U.exists_spanning_families_of_power_bound ((m : ℝ) • U.α))) : ℝ) / m ^ n)
    atTop (𝓝 (U.flag_functional B))

def flag_functional_supporting_bound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)), U.radial_contraction_and_connected →
  0 < U.finrank_adjoin_le_card_of_galois_labels ∧ U.compact_chart_density_gluing U.α = U.finrank_adjoin_le_card_of_galois_labels ∧ ∀ B, U.SeparatedBasisData B → ∀ t : ℝ, U.finrank_adjoin_le_card_of_galois_labels + t * ((n + 1) * U.flag_functional B) ≤ U.compact_chart_density_gluing (U.α + t • B)

def flag_density_lower_bound_of_lift : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : BoundaryClosedFlags X (n + 1)) (φ B : X → ℝ) (s t : ℝ),
  U.radial_contraction_and_connected → U.IsMeromorphicUnitAtCusp φ → U.SeparatedBasisData B → 0 < s → U.rooted_direction_relation V (s • φ) →
    V.finrank_adjoin_le_card_of_galois_labels / s ^ (n + 1) + t * ((n + 1) * V.flag_functional B / s ^ n) ≤ U.compact_chart_density_gluing (φ + t • B)

def polynomial_bound_hypothesis : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (φ : X → ℝ), U.radial_contraction_condition →
  U.IsMeromorphicUnitAtCusp φ → (∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.exists_spanning_families_of_power_bound φ) ∧ ∀ f ∈ U.exists_spanning_families_of_power_bound φ, ∀ x ∈ U.Ω,
    ‖f x‖ ^ 2 ≤ (U.paired_integrals_eq_diagonal fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))).toReal * sq_le_sum_norm_pow_sq W x) ∧
  ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.derivation_coordinate_valuation φ) ∧ ∀ (f : X → ℂ) (C : ℝ), U.DifferentiablePointGerm f →
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) → ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * sq_le_sum_norm_pow_sq W x

def four_term_relation : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (φ : X → ℝ) (W : Fin r → X → ℂ),
  U.radial_contraction_and_connected → U.IsMeromorphicUnitAtCusp φ → (∀ i, W i ∈ U.derivation_coordinate_valuation φ) → W ≠ 0 → ∃ (V : BoundaryClosedFlags X n) (h : X → ℂ) (C : ℝ),
    U.rooted_direction_relation V (φ + U.α) ∧ U.is_differentiable_function h ∧ ∀ x ∈ V.Ω, h x ≠ 0 ∧
      sq_le_sum_norm_pow_sq W x * (1 + exists_bounded_radical_certificate (U.p x)) ≤ C * (‖h x‖ ^ 2 * (1 + exists_bounded_radical_certificate (V.p x)))

def binary_polynomial_value_condition_1 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (φ : X → ℝ), U.radial_contraction_condition →
  U.IsMeromorphicUnitAtCusp φ → ∃ E c : ℕ, ∀ s : ℝ, ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.derivation_coordinate_valuation (s • φ + (c : ℝ) • U.α)) ∧
    ∀ k > (0 : ℝ), ∀ σ ∈ U.derivation_coordinate_valuation (k • s • φ), ∃ C : ℝ, ∀ x ∈ U.Ω,
      ‖σ x‖ ^ (2 / k) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) ≤ C * sq_le_sum_norm_pow_sq W x

def differentiable_map_condition_2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (φ : X → ℝ), U.radial_contraction_and_connected →
  U.IsMeromorphicUnitAtCusp φ → 0 < U.compact_chart_density_gluing φ → ∀ ε > (0 : ℝ), ∃ (V : BoundaryClosedFlags X (n + 1)) (l : ℕ), 0 < l ∧
    U.rooted_direction_relation V ((l : ℝ) • (φ + ε • U.α)) ∧ l ^ (n + 1) * U.compact_chart_density_gluing φ ≤ V.finrank_adjoin_le_card_of_galois_labels

def rational_shadow_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (i₀ : ι) (v : (ι → ℝ) → ℝ) (D : Set (ι → ℝ)),
  (∀ x, 0 ≤ v x) → Monotone v → (∀ x, Tendsto (fun ε : ℝ => v (x + Pi.single i₀ ε)) (𝓝[>] 0) (𝓝 (v x))) →
  (∀ x, 0 < v x → ∀ ε > (0 : ℝ), ∃ b ∈ D, ∀ i t, v x + t * b i ≤ v (x + Pi.single i₀ ε + Pi.single i t)) →
    LocallyLipschitz v ∧ ∀ x, 0 < v x → DifferentiableAt ℝ v x → (fun i => fderiv ℝ v x (Pi.single i 1)) ∈ closure D

def differential_continuity_hypothesis_2 : Prop := ∀ (ι : Type) [Fintype ι] (v : (ι → ℝ) → ℝ) (β : ι → ℝ), LocallyLipschitz v → (∀ x, 0 ≤ v x) →
  (∀ x, 0 < v x → DifferentiableAt ℝ v x → 0 ≤ fderiv ℝ v x β) → ∀ x, ∀ t ≥ (0 : ℝ), v x ≤ v (x + t • β)

def flag_density_monotonicity : Prop := ∀ (n : ℕ) (X ι : Type) [TopologicalSpace X] [Fintype ι] (U : BoundaryClosedFlags X (n + 1))
  (B : ι → X → ℝ), U.radial_contraction_and_connected → (∀ i, U.IsMeromorphicUnitAtCusp (B i)) → LocallyLipschitz (fun x : ι → ℝ => U.compact_chart_density_gluing (∑ i, x i • B i)) ∧
    ∀ φ β, U.IsMeromorphicUnitAtCusp φ → U.IsMeromorphicUnitAtCusp β → (∀ V J, U.has_unit_multiplier V J → 0 ≤ V.flag_functional β) → U.compact_chart_density_gluing φ ≤ U.compact_chart_density_gluing (φ + β)

def Dual : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (β : X → ℝ), U.radial_contraction_and_connected →
  U.IsMeromorphicUnitAtCusp β → ((∀ t > (0 : ℝ), 0 < U.compact_chart_density_gluing (U.α + t • β)) ∨ ∀ V J, U.has_unit_multiplier V J → 0 ≤ V.flag_functional β) →
    ∀ ε > (0 : ℝ), U.EffectiveForm_1 (β + ε • U.α)

def continuous_derivative_condition_4 : Prop := ∀ (n k r d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : BoundaryClosedFlags X n)
  (π : X' → X) (W : Fin r → X → ℂ), U.radial_contraction_condition → U.Isc_100 π d → 0 < k → (∀ i, U.DifferentiablePointGerm (W i)) →
  LinearIndependent ℂ (fun i => U.Ω.indicator (W i)) → ∃ (s : ℕ) (F : Fin s → X' → ℂ), d * r ≤ k ^ n * s ∧
    LinearIndependent ℂ F ∧ ∀ j, F j ∈ (U.pull π).exists_polynomial_of_independent_ratios ((U.pull π).vanishing_of_torsion_vanishing (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * n + 1))

def integer_parameter_condition : Prop := ∀ (n d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : BoundaryClosedFlags X (n + 1))
  (π : X' → X) (φ : X → ℝ), U.radial_contraction_condition → U.Isc_100 π d → U.IsMeromorphicUnitAtCusp φ →
    d * U.compact_chart_density_gluing (φ - (2 * n + 4 : ℝ) • U.α) ≤ (n + 1).factorial * dim ((U.pull π).exists_spanning_families_of_power_bound (φ ∘ π))

def continuous_map_condition_1 : Prop := ∀ (n μ r : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (Λ : X → ℝ)
  (ξ : Fin r → Space_1 (n + 1)), U.radial_contraction_and_connected → U.IsMeromorphicUnitAtCusp Λ → (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧
    ∃ σ ∈ U.derivation_coordinate_valuation ((k : ℝ) • Λ), (∀ x ∈ U.exists_nearby_value_with_bounded_finset (ξ i), σ x ≠ 0) ∧ ∀ j < i, U.flag_vanishing_condition σ (ξ j) (k * μ)) →
    r * U.finrank_adjoin_le_card_of_galois_labels * μ ^ (n + 1) ≤ U.compact_chart_density_gluing (Λ + (μ : ℝ) • U.α)

def derivative_continuity_condition : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (Λ : X → ℝ), U.radial_contraction_and_connected →
  U.IsMeromorphicUnitAtCusp Λ → 0 < μ → ∃ (r : ℕ) (ξ : Fin r → Space_1 (n + 1)), Function.Injective ξ ∧
    (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) ∧ r * U.finrank_adjoin_le_card_of_galois_labels * μ ^ (n + 1) ≤ U.compact_chart_density_gluing (Λ + (μ : ℝ) • U.α) ∧
      ∀ k : ℕ, 0 < k → ∀ σ ∈ U.derivation_coordinate_valuation ((k : ℝ) • Λ), (∀ i, U.flag_vanishing_condition σ (ξ i) (k * μ)) → σ = 0

def differential_map_condition : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (ξ : Fin r → Space_1 (n + 1)),
  U.radial_contraction_and_connected → Function.Injective ξ → (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) → ∃ (V : BoundaryClosedFlags X (n + 1)) (χ : X → ℝ),
    U.has_unit_multiplier V 1 ∧ V.p = U.p ∧ V.regular_real_function χ ∧
    (∀ (Λ : X → ℝ) (μ : ℕ), U.IsMeromorphicUnitAtCusp Λ → ∀ f ∈ V.derivation_coordinate_valuation (Λ + (μ : ℝ) • χ),
      ∃ g ∈ U.derivation_coordinate_valuation Λ, EqOn g f V.Ω ∧ ∀ i, U.flag_vanishing_condition g (ξ i) μ) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ), U.Isc_100 π d → U.IsMeromorphicUnitAtCusp L →
      dim ((U.pull π).derivation_coordinate_valuation (L ∘ π)) ≤
        dim ((V.pull π).derivation_coordinate_valuation ((L + (μ : ℝ) • χ) ∘ π)) + r * (d * U.finrank_adjoin_le_card_of_galois_labels * (μ + n).choose (n + 1))

def continuous_chart_condition_3 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (y : X → Space_1 (d + 2)),
  U.radial_contraction_condition → U.boundary_flag_compatible y → U.SeparatedBasisData (exists_bounded_degree_map y) ∧ U.regular_real_function (exists_aeval_compatible_specialization y) ∧ U.Le 0 (exists_aeval_compatible_specialization y) ∧
  (∀ V J, U.has_unit_multiplier V J → V.boundary_flag_compatible y) ∧
  (∀ E : GradedTopologicalSpace (d + 2), Continuous (E.proj y) ∧ U.Isc_100 (E.proj y) E.deg) ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.Isc_100 π e → Continuous π → (U.pull π).boundary_flag_compatible (y ∘ π) ∧
    ∀ E : GradedTopologicalSpace (d + 2), pullback_coordinate_condition y π → pullback_coordinate_condition y (π ∘ E.proj (y ∘ π))

def DirectionalValuationData : Prop := ∀ (n d μ : ℕ) (E : ℕ → GradedTopologicalSpace (d + 2)) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1))
  (y : X → Space_1 (d + 2)) (L : X → ℝ), LaurentChainConditions E → U.radial_contraction_and_connected → U.boundary_flag_compatible y → U.regular_real_function L → 0 < μ → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, (dim ((U.pull ((E j).proj y)).derivation_coordinate_valuation (L ∘ (E j).proj y)) : ℝ) ≤ (E j).deg *
      ((μ + n).choose (n + 1) / μ ^ (n + 1) * U.compact_chart_density_gluing (L - (1 / 2 : ℝ) • exists_bounded_degree_map y + (μ + 1 : ℝ) • U.α) + η)

def boundary_flag_condition_1 {X : Type} [TopologicalSpace X] {n d : ℕ} (U : BoundaryClosedFlags X n) (y : X → Space_1 d) (m : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∃ r, U.is_differentiable_function r ∧ ∀ x ∈ U.Ω, r x ^ m = y x i - y x j

def differential_continuity_condition_2 : Prop := ∀ (n d m : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (y : X → Space_1 (d + 2)),
  U.radial_contraction_and_connected → IsOpen U.Ω → U.boundary_flag_compatible y → 0 < m → ∃ (X' : Type) (_ : TopologicalSpace X') (π : X' → X) (e : ℕ), 0 < e ∧
    U.Isc_100 π e ∧ Continuous π ∧ (U.pull π).radial_contraction_and_connected ∧ pullback_coordinate_condition y π ∧ boundary_flag_condition_1 (U.pull π) (y ∘ π) m

def directional_continuous_family_condition : Prop := ∀ (n d μ m : ℕ) (E : ℕ → GradedTopologicalSpace (d + 2)) (X : Type) [TopologicalSpace X]
  (U : BoundaryClosedFlags X (n + 1)) (y : X → Space_1 (d + 2)) (b : Fin (n + 1) → Fin (d + 2)) (L : X → ℝ), LaurentChainConditions E → U.radial_contraction_and_connected →
  U.boundary_flag_compatible y → U.Indep (fun i x => y x (b i)) 1 → U.regular_real_function L → 0 < μ → 0 < m → boundary_flag_condition_1 U y m → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, (dim ((U.pull ((E j).proj y)).derivation_coordinate_valuation (L ∘ (E j).proj y)) : ℝ) ≤ (E j).deg *
      ((μ + n).choose (n + 1) / μ ^ (n + 1) * U.compact_chart_density_gluing (L - (1 / 2 - (μ + 1) / m : ℝ) • exists_bounded_degree_map y) + η)

def Wro_100 : Prop := ∀ (n d m₀ : ℕ) (X ι : Type) [TopologicalSpace X] [Finite ι] (U : BoundaryClosedFlags X (n + 1))
  (y : X → Space_1 (d + 2)) (b : Fin (n + 1) → Fin (d + 2)) (L : ι → X → ℝ), U.radial_contraction_and_connected → IsOpen U.Ω → U.boundary_flag_compatible y →
  U.Indep (fun i x => y x (b i)) 1 → (∀ i, U.regular_real_function (L i)) → ∀ η > (0 : ℝ),
    ∃ (X' : Type) (_ : TopologicalSpace X') (π : X' → X) (e m : ℕ), 0 < e ∧ m₀ < m ∧ U.Isc_100 π e ∧ pullback_coordinate_condition y π ∧
      boundary_flag_condition_1 (U.pull π) (y ∘ π) m ∧ ∀ i, ((n + 1).factorial * dim ((U.pull π).derivation_coordinate_valuation (L i ∘ π)) : ℝ) ≤
        e * (U.compact_chart_density_gluing (L i - (1 / 2 : ℝ) • exists_bounded_degree_map y) + η)

def pullback_asymptotic_bound : Prop := ∀ (n d m e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X']
  (U V : BoundaryClosedFlags X (n + 1)) (J : X → ℂ) (y : X → Space_1 (d + 2)) (κ : X → ℝ) (π : X' → X), U.radial_contraction_and_connected → U.boundary_flag_compatible y →
  U.regular_real_function κ → (∀ ε > (0 : ℝ), U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp (κ x - ε * exists_aeval_compatible_specialization y x))) < ⊤) →
  U.has_unit_multiplier V J → U.Isc_100 π e → 0 < m → boundary_flag_condition_1 (U.pull π) (y ∘ π) m → ∀ᶠ L in exists_finite_coordinates_of_rel_prime n,
    e * (n * V.finrank_adjoin_le_card_of_galois_labels + (V.flag_functional κ - 2 * V.flag_functional (exists_aeval_compatible_specialization y) / m)) ≤ 2 * ((V.pull π).exists_branched_fibers_and_pullback L).prime_matrix_condition_of_siegel_geometry

def BoundaryBundleData {X : Type} [TopologicalSpace X] {n d : ℕ} (U : BoundaryClosedFlags X (n + 1)) (y : X → Space_1 (d + 2)) (κ : X → ℝ) : Prop :=
  U.radial_contraction_and_connected ∧ IsOpen U.Ω ∧ U.boundary_flag_compatible y ∧ (∃ b : Fin (n + 1) → Fin (d + 2), U.Indep (fun i x => y x (b i)) 1) ∧
    U.ExponentialIntegrabilityBounds y κ

def Core : Prop := ∀ (n d M : ℕ) (X : Type) [TopologicalSpace X] (U V : BoundaryClosedFlags X (n + 1)) (y : X → Space_1 (d + 2))
  (κ : X → ℝ) (v : ℤ × ℤ × ℤ), BoundaryBundleData U y κ → U.rooted_direction_relation V (U.exists_simultaneous_valuation_witness y κ v) → ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
    (∀ m : ℕ, 1 ≤ m → m * V.finrank_adjoin_le_card_of_galois_labels + (n * V.finrank_adjoin_le_card_of_galois_labels + (V.flag_functional κ - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
    (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * V.finrank_adjoin_le_card_of_galois_labels - (2 * n + 4) * m ^ n * ((n + 1) * V.flag_functional U.α) ≤ (n + 1).factorial * R m) ∧
    ∀ m ≤ M, (n + 1).factorial * R m ≤ U.compact_chart_density_gluing (κ + (m : ℝ) • U.exists_simultaneous_valuation_witness y κ v - (1 / 2 : ℝ) • exists_bounded_degree_map y) + η

def boundary_flag_lift_shift_inequality : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (y : X → Space_1 (d + 2))
  (κ : X → ℝ), BoundaryBundleData U y κ → ∃ c : ℕ, ∀ (v : ℤ × ℤ × ℤ) (V' : BoundaryClosedFlags X (n + 1)) (l : ℕ), 0 < l →
    U.rooted_direction_relation V' ((l : ℝ) • U.exists_simultaneous_valuation_witness y κ v) → ∃ V, U.rooted_direction_relation V (U.exists_simultaneous_valuation_witness y κ (v + ((c : ℤ), 0, 0))) ∧
      V'.finrank_adjoin_le_card_of_galois_labels / l ^ (n + 1) + c * ((n + 1) * V'.flag_functional U.α / l ^ n) ≤ V.finrank_adjoin_le_card_of_galois_labels

def directional_derivative_nonneg_criterion : Prop := ∀ (n c : ℕ) (v : (Fin 3 → ℝ) → ℝ) (x k q : Fin 3 → ℝ) (A : ℝ), Continuous v → 0 < v x →
  DifferentiableAt ℝ v x → (∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z) →
  (∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) → ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
    v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
    h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
    ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
      (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
      ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η) →
  0 ≤ fderiv ℝ v x (k - (2 : ℝ) • q)

def differentiable_family_condition : Prop := EquivariantRadialContraction → uniform_dimension_bound_under_perturbation

def directional_local_continuity_condition : Prop := EquivariantRadialContraction → pullback_dimension_mono_under_shift

def local_differentiability_condition : Prop := EquivariantRadialContraction → uniform_dimension_bound_under_perturbation → frequently_dimension_lower_bound_1

def directional_continuous_extension_condition : Prop := EquivariantRadialContraction → uniform_dimension_bound_under_perturbation → pullback_dimension_mono_under_shift → frequently_dimension_lower_bound_1 → directional_differentiability_condition

def differentiable_extension_condition : Prop := EquivariantRadialContraction → uniform_dimension_bound_under_perturbation → pullback_dimension_mono_under_shift → frequently_dimension_lower_bound_1 → directional_differentiability_condition → continuous_map_condition

def invariant_pair_of_radial_contraction : Prop := EquivariantRadialContraction → InvariantPairHypotheses

def continuous_lift_condition_2 : Prop := EquivariantRadialContraction → IntegralityAndDegreeGrowthBounds → frequently_dimension_lower_bound_1 → directional_differentiability_condition → cusp_pullback_density_le

def differentiable_lift_condition : Prop := EquivariantRadialContraction → IntegralityAndDegreeGrowthBounds → differentiable_map_condition_1 → finrank_span_pow_bound_by_trdeg

def continuous_coordinate_condition_2 : Prop := EquivariantRadialContraction → IntegralityAndDegreeGrowthBounds → uniform_dimension_bound_under_perturbation → frequently_dimension_lower_bound_1 → finrank_span_pow_bound_by_trdeg → flag_functional_supporting_bound

def differentiable_coordinate_condition : Prop := EquivariantRadialContraction → directional_differentiability_condition → continuous_map_condition → flag_functional_supporting_bound → flag_density_lower_bound_of_lift

def root_translation_polynomial_degree_condition : Prop := EquivariantRadialContraction → polynomial_bound_hypothesis

def continuous_transition_condition : Prop := EquivariantRadialContraction → four_term_relation

def differentiable_transition_condition : Prop := EquivariantRadialContraction → weighted_sq_integral_interpolation → polynomial_bound_hypothesis → binary_polynomial_value_condition_1

def continuous_parametrization_condition : Prop := EquivariantRadialContraction → uniform_dimension_bound_under_perturbation → frequently_dimension_lower_bound_1 → directional_differentiability_condition → flag_functional_supporting_bound → four_term_relation → binary_polynomial_value_condition_1 → differentiable_map_condition_2

def differentiable_parametrization_condition : Prop := EquivariantRadialContraction → directional_differentiability_condition → finrank_span_pow_bound_by_trdeg → flag_density_lower_bound_of_lift → differentiable_map_condition_2 → rational_shadow_condition → differential_continuity_hypothesis_2 → flag_density_monotonicity

def valuation_comparison_principle : Prop := EquivariantRadialContraction → directional_differentiability_condition → finrank_span_pow_bound_by_trdeg → flag_functional_supporting_bound → flag_density_monotonicity → Dual

def continuous_derivative_of_germ_embedding : Prop := EquivariantRadialContraction → IntegralityAndDegreeGrowthBounds → GermEmbedding → continuous_derivative_condition_4

def prime_sum_measure_criterion_1 : Prop := EquivariantRadialContraction → frequently_dimension_lower_bound_1 → continuous_derivative_condition_4 → integer_parameter_condition

def continuous_map_of_differentiable_chart : Prop := EquivariantRadialContraction → IntegralityAndDegreeGrowthBounds → frequently_dimension_lower_bound_1 → continuous_map_condition_1

def derivative_map_condition : Prop := EquivariantRadialContraction → directional_differentiability_condition → continuous_map_condition_1 → derivative_continuity_condition

def differential_map_of_radial_contraction : Prop := EquivariantRadialContraction → differential_map_condition

def directional_differentiability_condition_1 : Prop := EquivariantRadialContraction → continuous_chart_condition_3

def directional_valuation_data_of_duality : Prop := EquivariantRadialContraction → finrank_span_pow_bound_by_trdeg → Dual → derivative_continuity_condition → differential_map_condition → continuous_chart_condition_3 → DirectionalValuationData

def directional_differential_continuity_condition : Prop := EquivariantRadialContraction → continuous_chart_condition_3 → differential_continuity_condition_2

def differential_compatibility_condition : Prop := EquivariantRadialContraction → directional_differentiability_condition → continuous_map_condition → continuous_chart_condition_3 → DirectionalValuationData → directional_continuous_family_condition

def wronskian_bounds_of_chart_conditions : Prop := EquivariantRadialContraction → number_field_polynomial_log_estimate → directional_differentiability_condition → cusp_pullback_density_le → flag_density_monotonicity → continuous_chart_condition_3 → differential_continuity_condition_2 → directional_continuous_family_condition → Wro_100

def pullback_asymptotic_bound_of_continuous_chart : Prop := EquivariantRadialContraction → IntegralityAndDegreeGrowthBounds → finrank_span_pow_bound_by_trdeg → continuous_chart_condition_3 → pullback_asymptotic_bound

def valuation_extension_condition_5 : Prop := EquivariantRadialContraction → IntegralityAndDegreeGrowthBounds → InvariantPairHypotheses → pullback_dimension_mono_under_shift → directional_differentiability_condition → continuous_map_condition → flag_functional_supporting_bound → integer_parameter_condition → continuous_chart_condition_3
    → Wro_100 → pullback_asymptotic_bound → Core

def local_differentiability_of_four_term_relation : Prop := EquivariantRadialContraction → InvariantPairHypotheses → directional_differentiability_condition → continuous_map_condition → flag_functional_supporting_bound → flag_density_lower_bound_of_lift → polynomial_bound_hypothesis → four_term_relation →
    continuous_chart_condition_3 → boundary_flag_lift_shift_inequality

def differential_regularity_of_level_hypotheses : Prop := differentiable_map_condition_1 → directional_derivative_nonneg_criterion

def skolem_bound_condition : Prop := EquivariantRadialContraction → directional_differentiability_condition → finrank_span_pow_bound_by_trdeg → flag_functional_supporting_bound → flag_density_lower_bound_of_lift → differentiable_map_condition_2 → differential_continuity_hypothesis_2 → flag_density_monotonicity →
    Dual → continuous_chart_condition_3 → Core → boundary_flag_lift_shift_inequality → directional_derivative_nonneg_criterion → Positivity_1

structure ModelLiftingPrinciples : Prop where
  finite_family_condition_24 : differentiable_map_condition_1
  approximation_values : rational_shadow_condition
  finite_differential_condition_5 : differential_continuity_hypothesis_2
  height_parameter_estimate_1 : differentiable_family_condition
  differential_continuity_9 : directional_local_continuity_condition
  differential_continuity_16 : local_differentiability_condition
  differential_continuity_4 : directional_continuous_extension_condition
  differential_continuity_12 : differentiable_extension_condition
  common : invariant_pair_of_radial_contraction
  continuous_differential_condition_24 : continuous_lift_condition_2
  submodule_condition_of_data : differentiable_lift_condition
  weierstrass_ratio_bound : continuous_coordinate_condition_2
  differential_estimate_2 : differentiable_coordinate_condition
  evaluation : root_translation_polynomial_degree_condition
  eventually_not_smul : continuous_transition_condition
  aeval_aeval_eq_zero_or_pow_mul_unit : differentiable_transition_condition
  differential_continuity_18 : continuous_parametrization_condition
  continuous_derivative_bound : differentiable_parametrization_condition
  dual : valuation_comparison_principle
  diamond : continuous_derivative_of_germ_embedding
  lowerBound : prime_sum_measure_criterion_1
  differential_compatibility_4 : continuous_map_of_differentiable_chart
  derivative_continuity : derivative_map_condition
  differentiability_condition_5 : differential_map_of_radial_contraction
  differential_continuity_3 : directional_differentiability_condition_1
  star : directional_valuation_data_of_duality
  exists_alg_equiv_of_power_mem : directional_differential_continuity_condition
  differential_continuity_6 : differential_compatibility_condition
  deep : wronskian_bounds_of_chart_conditions
  dedekind_domain_result : pullback_asymptotic_bound_of_continuous_chart
  core : valuation_extension_condition_5
  continuous_differentiability : local_differentiability_of_four_term_relation
  limit : differential_regularity_of_level_hypotheses
  positivity : skolem_bound_condition

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (l : EquivariantRadialContraction) (c : IntegralityAndDegreeGrowthBounds) (x : GermEmbedding) (p : weighted_sq_integral_interpolation) (w : number_field_polynomial_log_estimate) :
    Positivity_1 := by
  have height_parameter_estimate_1 := s.height_parameter_estimate_1 l
  have differential_continuity_9 := s.differential_continuity_9 l
  have differential_continuity_16 := s.differential_continuity_16 l height_parameter_estimate_1
  have differential_continuity_4 := s.differential_continuity_4 l height_parameter_estimate_1 differential_continuity_9 differential_continuity_16
  have differential_continuity_12 := s.differential_continuity_12 l height_parameter_estimate_1 differential_continuity_9 differential_continuity_16 differential_continuity_4
  have common := s.common l
  have continuous_differential_condition_24 := s.continuous_differential_condition_24 l c differential_continuity_16 differential_continuity_4
  have submodule_condition_of_data := s.submodule_condition_of_data l c s.finite_family_condition_24
  have weierstrass_ratio_bound := s.weierstrass_ratio_bound l c height_parameter_estimate_1 differential_continuity_16 submodule_condition_of_data
  have differential_estimate_2 := s.differential_estimate_2 l differential_continuity_4 differential_continuity_12 weierstrass_ratio_bound
  have evaluation := s.evaluation l
  have eventually_not_smul := s.eventually_not_smul l
  have aeval_aeval_eq_zero_or_pow_mul_unit := s.aeval_aeval_eq_zero_or_pow_mul_unit l p evaluation
  have differential_continuity_18 := s.differential_continuity_18 l height_parameter_estimate_1 differential_continuity_16 differential_continuity_4 weierstrass_ratio_bound eventually_not_smul aeval_aeval_eq_zero_or_pow_mul_unit
  have continuous_derivative_bound := s.continuous_derivative_bound l differential_continuity_4 submodule_condition_of_data differential_estimate_2 differential_continuity_18 s.approximation_values s.finite_differential_condition_5
  have dual := s.dual l differential_continuity_4 submodule_condition_of_data weierstrass_ratio_bound continuous_derivative_bound
  have diamond := s.diamond l c x
  have lowerBound := s.lowerBound l differential_continuity_16 diamond
  have differential_compatibility_4 := s.differential_compatibility_4 l c differential_continuity_16
  have derivative_continuity := s.derivative_continuity l differential_continuity_4 differential_compatibility_4
  have differentiability_condition_5 := s.differentiability_condition_5 l
  have differential_continuity_3 := s.differential_continuity_3 l
  have star := s.star l submodule_condition_of_data dual derivative_continuity differentiability_condition_5 differential_continuity_3
  have exists_alg_equiv_of_power_mem := s.exists_alg_equiv_of_power_mem l differential_continuity_3
  have differential_continuity_6 := s.differential_continuity_6 l differential_continuity_4 differential_continuity_12 differential_continuity_3 star
  have deep := s.deep l w differential_continuity_4 continuous_differential_condition_24 continuous_derivative_bound differential_continuity_3 exists_alg_equiv_of_power_mem differential_continuity_6
  have dedekind_domain_result := s.dedekind_domain_result l c submodule_condition_of_data differential_continuity_3
  have core := s.core l c common differential_continuity_9 differential_continuity_4 differential_continuity_12 weierstrass_ratio_bound lowerBound differential_continuity_3 deep dedekind_domain_result
  have continuous_differentiability := s.continuous_differentiability l common differential_continuity_4 differential_continuity_12 weierstrass_ratio_bound differential_estimate_2 evaluation eventually_not_smul differential_continuity_3
  have limit := s.limit s.finite_family_condition_24
  have positivity := s.positivity l differential_continuity_4 submodule_condition_of_data weierstrass_ratio_bound differential_estimate_2 differential_continuity_18 s.finite_differential_condition_5 continuous_derivative_bound dual
    differential_continuity_3 core continuous_differentiability limit
  exact positivity

end valued_extension_condition_1
end w_arith.PolynomialLinearAlgebra_1
