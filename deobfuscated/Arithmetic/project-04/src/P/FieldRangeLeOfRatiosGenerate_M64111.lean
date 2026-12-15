import P.EquivariantRadialContraction_M23568
import P.MulVolumeBallLeLintegralOfCircleAverag_M75271

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Order
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

section h_arg_10656
variable {X Z T : Type} {n d : ℕ}

structure IsInvariantCoveringOn [TopologicalSpace X] [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] (π : Z → X)
    (Ω : Set X) : Prop where
  covering : IsCoveringMapOn π Ω
  cont : ∀ g : G, Continuous fun z : Z => g • z
  inv : ∀ (g : G) z, π (g • z) = π z
  surj : ∀ x ∈ Ω, ∃ z, π z = x
  trans : ∀ z z', π z ∈ Ω → π z' = π z → ∃! g : G, g • z = z'

def FilteredValuationUnit (S : Finset (Fin d)) (y : Space_1 d) (φ : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, 0 < (Complex.exp (-φ * Complex.I) * (y j - y i)).re

def equivariant_lift_bound [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] [MulAction G T] (π : Z → X) (c : T → T → ℝ)
    (σ : ℂ → X) (m : ℝ) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
  (∀ θ ∈ Icc 0 (2 * Real.pi), π (γ θ) = σ (circleMap 0 r θ)) → ∀ g : G, γ (2 * Real.pi) = g • γ 0 →
    ∃ b, ∀ t, c t (g • b) = c t b + m

structure TopologicalGroupData (d : ℕ) : Type 1 where
  G : Type
  [grp : Group G]
  E : Type
  [top : TopologicalSpace E]
  [act : MulAction G E]
  q : E → Space_1 d
  principal : IsInvariantCoveringOn G q {y | Function.Injective y}
  N : ℕ → Subgroup G
  residual : subgroup_sequence_condition N
  F : ℕ → GradedTopologicalSpace d
  r : ∀ j, E → (F j).E
  quotient : ∀ j, Continuous (r j) ∧ Function.Surjective (r j) ∧ (∀ e, (F j).q (r j e) = q e) ∧
    ∀ (g : G) e, r j (g • e) = r j e → g ∈ N j
  T : Type
  [exists_universal_polynomial_system : MulAction G T]
  t₀ : T
  c : T → T → ℝ
  norm_data : AlternatingDefectBound c
  map_int_smul : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  fix : ∀ S : Finset (Fin d), S.Nonempty → S ≠ Finset.univ → ∃ b : E × ℝ → T,
    (∀ x : E × ℝ, Function.Injective (q x.1) → FilteredValuationUnit S (q x.1) x.2 → ∀ᶠ x' in 𝓝 x, b x' = b x) ∧
    (∀ (g : G) e φ, b (g • e, φ) = g • b (e, φ)) ∧ ∀ e φ t, c t (b (e, φ + 2 * Real.pi)) = c t (b (e, φ)) + 1

attribute [instance] TopologicalGroupData.grp TopologicalGroupData.top TopologicalGroupData.act TopologicalGroupData.exists_universal_polynomial_system

def lie_word_functional_of_graph_condition (π : Z → X) (s : Z → ℂ) (x : X) : ℝ := ∑' z : π ⁻¹' {x}, ‖s z‖ ^ 2

def boundary_section_condition (U : BoundaryClosedFlags X n) (π : Z → X) (s : Z → ℂ) (ξ : Space_1 n) : Prop := ∀ x ∈ U.exists_nearby_value_with_bounded_finset ξ, ∃ z, π z = x ∧ s z ≠ 0

def BoundedLieWordFunctional (Δ : MvPolynomial (Fin n) ℂ) (K : Set (Space_1 n)) : Prop := IsCompact K ∧ ∀ ξ ∈ K, MvPolynomial.eval ξ Δ ≠ 0

def field_range_le_of_ratios_generate (t : ℂ) : Space_1 1 := fun _ => t

def integral_family_over_fraction_field (C : BoundaryClosedFlags X 1) : Set ℂ := {b | MvPolynomial.eval (field_range_le_of_ratios_generate b) C.Δ = 0}

variable [TopologicalSpace X] [TopologicalSpace Z]

def IndependentDerivationEstimates (C : BoundaryClosedFlags X 1) (O : Set ℂ) (τ : ℂ → X) : Prop :=
  IsOpen O ∧ ContinuousOn τ O ∧ ∀ t ∈ O, τ t ∈ C.Ω ∧ C.p (τ t) = field_range_le_of_ratios_generate t

def boundary_flag_estimate (U : BoundaryClosedFlags X n) (π : Z → X) (s : Z → ℂ) (L : X → ℝ) : Prop := (U.pull π).DifferentiablePointGerm s ∧ ∃ C : ℝ, ∀ x ∈ U.Ω,
  ∀ A : Finset Z, (∀ z ∈ A, π z = x) → ∑ z ∈ A, ‖s z‖ ^ 2 ≤ C * Real.exp (L x)

def TopologicalGroupData.projective_pullback_compatible (A : TopologicalGroupData d) (y : X → Space_1 d) [MulAction A.G Z] (π : Z → X) (ι : Z → A.E) : Prop :=
  IsInvariantCoveringOn A.G π univ ∧ Continuous ι ∧ (∀ (g : A.G) z, ι (g • z) = g • ι z) ∧ ∀ z, A.q (ι z) = y (π z)

structure BoundaryBundleData (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : BoundaryClosedFlags X 1) (π : Z → X) (c : T → T → ℝ)
    (s : Z → ℂ) (L : X → ℝ) : Prop where
  eventually_transfer_to_alg_closed_fields : C.radial_contraction_condition
  principal : IsInvariantCoveringOn G π C.Ω
  norm_data : AlternatingDefectBound c
  map_int_smul : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  balanced_direction_estimate : boundary_flag_estimate C π s L
  cont : ContinuousOn L C.Ω
  alive : ∀ ξ, boundary_section_condition C π s ξ

structure InvariantBoundaryPotential (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : BoundaryClosedFlags X 1) (π : Z → X) (c : T → T → ℝ)
    (s : Z → ℂ) (t₀ : T) (u : Z → T → ℝ) : Prop where
  inv : ∀ (g : G) z b, π z ∈ C.Ω → u (g • z) (g • b) = u z b
  sub : ∀ z b b', π z ∈ C.Ω → u z b' - u z b =
    ∑' g : G, (c (g • t₀) b' - c (g • t₀) b) * (‖s (g⁻¹ • z)‖ ^ 2 / lie_word_functional_of_graph_condition π s (π z))
  smooth : ∀ O τ b, IndependentDerivationEstimates (C.pull π) O τ → ContDiffOn ℝ 2 (fun t => u (τ t) b) O

structure BoundaryInvariantPairing (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : BoundaryClosedFlags X 1) (π : Z → X)
    (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ) : Prop where
  inv : ∀ (g : G) z b, π z ∈ C.Ω → u (g • z) (g • b) = u z b
  shift : ∀ z b b' m, π z ∈ C.Ω → (∀ t, c t b' = c t b + m) → u z b' = u z b + m
  leaf : ∀ O τ, IndependentDerivationEstimates (C.pull π) O τ → ContDiffOn ℝ 2 (fun t => w (π (τ t))) O ∧
    ContDiffOn ℝ 1 (fun t => a (π (τ t))) O ∧ (∀ b, ContDiffOn ℝ 1 (fun t => u (τ t) b) O) ∧ ∀ t ∈ O,
      μ (π (τ t)) = etale_solution_det (fun t => w (π (τ t))) t ∧ 2 * Real.pi * |form_component (fun t => a (π (τ t))) t| ≤ μ (π (τ t)) ∧
      ∀ b, ‖a (π (τ t)) + fderiv ℝ (fun t => u (τ t) b) t‖ ^ 2 ≤ μ (π (τ t))

end h_arg_10656

def meromorphic_continuity_condition_5 : Prop := ∀ (d : ℕ) (B : ResidualSubgroupSequence d),
  ∃ K : {y : Space_1 d // Function.Injective y} → {y : Space_1 d // Function.Injective y} → B.G, kernel_continuity_condition K ∧
    ∀ S : Finset (Fin d), S.Nonempty → S ≠ Finset.univ → ∃ b : {y : Space_1 d // Function.Injective y} × ℝ → B.T,
      (∀ x, FilteredValuationUnit S x.1.1 x.2 → ∀ᶠ x' in 𝓝 x, b x' = K x.1 x'.1 • b x) ∧ ∀ y φ, b (y, φ + 2 * Real.pi) = B.z (b (y, φ))

def binary_growth_bound_condition : Prop := ∀ d : ℕ, Nonempty (TopologicalGroupData (d + 2))

def meromorphic_extension_condition_4 : Prop := ∀ (d : ℕ) (A : TopologicalGroupData (d + 2)) (Y : ℂ → Space_1 (d + 2)) (a : ℝ),
  (∀ i, MeromorphicAt (fun s => Y s i) 0) → (∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ Y s 0 = 0) →
  complex_pullback_growth_condition Y (fun y => Real.log (exists_bounded_radical_certificate y)) a → equivariant_lift_bound A.G A.q A.c Y (-a)

def smooth_continuity_condition : Prop := ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (y : X → Space_1 d), Continuous y →
  (∀ x, Function.Injective (y x)) → (∀ (E : GradedTopologicalSpace d) (n : ℕ) (U : BoundaryClosedFlags X n), U.Isc_100 (E.proj y) E.deg) ∧
  ∀ A : TopologicalGroupData d, ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MulAction A.G Z) (π : Z → X) (ι : Z → A.E),
    A.projective_pullback_compatible y π ι

def chart_lifts_locally_equal_up_to_action : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : BoundaryClosedFlags X n) (π : Z → X), U.radial_contraction_condition → IsInvariantCoveringOn G π U.Ω →
  (∀ O : Set (Space_1 n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
    ∃ τ : Fin U.finrank_adjoin_le_card_of_galois_labels → Space_1 n → Z, (∀ i, (U.pull π).evaluation_chart_condition O (τ i)) ∧
      ∀ ξ ∈ O, BijOn (fun i => π (τ i ξ)) univ (U.exists_nearby_value_with_bounded_finset ξ)) ∧
  (∀ O τ, (U.pull π).evaluation_chart_condition O τ → U.evaluation_chart_condition O (π ∘ τ) ∧ (∀ g : G, (U.pull π).evaluation_chart_condition O fun ξ => g • τ ξ) ∧
    ∀ ξ ∈ O, ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z) ∧
  (∀ z, π z ∈ U.Ω → ∃ O τ, (U.pull π).evaluation_chart_condition O τ ∧ U.p (π z) ∈ O ∧ τ (U.p (π z)) = z) ∧
  (∀ O τ O' τ' ξ, (U.pull π).evaluation_chart_condition O τ → (U.pull π).evaluation_chart_condition O' τ' → ξ ∈ O → ξ ∈ O' → π (τ' ξ) = π (τ ξ) →
    ∃ g : G, ∀ᶠ ζ in 𝓝 ξ, τ' ζ = g • τ ζ)

def uniform_boundedness_of_preperiodic_points : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (L : X → ℝ), U.radial_contraction_and_connected →
  U.regular_real_function L → ∃ (K : Set (Space_1 n)) (C : ℝ), BoundedLieWordFunctional U.Δ K ∧ ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X)
    (e : ℕ) (b : ℝ), U.Isc_100 π e → 0 ≤ b → ∀ f ∈ (U.pull π).derivation_coordinate_valuation (L ∘ π),
      (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).exists_nearby_value_with_bounded_finset ξ, ‖f z‖ ^ 2 ≤ b) → ∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C * b * Real.exp (L x)

def meromorphic_continuity_condition_3 : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ) (K : Set (Space_1 n)), BoundedLieWordFunctional Δ K →
  ∃ (K' : Set (Space_1 n)) (C : ℝ), BoundedLieWordFunctional Δ K' ∧ ∀ (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n)
    (V : Submodule ℂ (X → ℂ)), U.radial_contraction_condition → U.Δ = Δ → Module.Finite ℂ V → V ≠ ⊥ →
    (∀ f ∈ V, U.DifferentiablePointGerm f ∧ ((∀ x ∈ U.Ω, U.p x ∈ K → f x = 0) → f = 0)) → ∃ f ∈ V,
      (∀ ξ ∈ K, ∑ᶠ x ∈ U.exists_nearby_value_with_bounded_finset ξ, ‖f x‖ ^ 2 ≤ 1) ∧
      ∃ x ∈ U.Ω, U.p x ∈ K' ∧ (Module.finrank ℂ V : ℝ) ≤ C * U.finrank_adjoin_le_card_of_galois_labels * ‖f x‖ ^ 2

def directional_derivative_nonneg_criterion : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : BoundaryClosedFlags X n) (π : Z → X) (L : X → ℝ) (K : Set (Space_1 n)) (C c : ℝ) (s : ℕ → Z → ℂ), U.radial_contraction_condition →
  IsInvariantCoveringOn G π U.Ω → ContinuousOn L U.Ω → BoundedLieWordFunctional U.Δ K → 0 < c → (∀ j, (U.pull π).DifferentiablePointGerm (s j)) →
  (∀ A : Finset G, ∀ᶠ j in atTop, ∀ (k : G) z, π z ∈ U.Ω → ∑ g ∈ A, ‖s j ((k * g) • z)‖ ^ 2 ≤ C * Real.exp (L (π z))) →
  (∃ᶠ j in atTop, ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K ∧ c ≤ ‖s j z‖) → ∃ f, boundary_flag_estimate U π f L ∧ ∃ z, π z ∈ U.Ω ∧ f z ≠ 0

def weighted_frame_polynomial_existence : Prop := ∀ (n d : ℕ) (A : TopologicalGroupData d) (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z]
  [MulAction A.G Z] (U : BoundaryClosedFlags X n) (y : X → Space_1 d) (π : Z → X) (ι : Z → A.E) (L : X → ℝ) (c : ℝ), U.radial_contraction_and_connected →
  Continuous y → (∀ x, Function.Injective (y x)) → A.projective_pullback_compatible y π ι → U.regular_real_function L → 0 < c →
  (∃ᶠ j in atTop, c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).derivation_coordinate_valuation (L ∘ (A.F j).proj y))) →
    ∃ f, boundary_flag_estimate U π f L ∧ ∃ z, π z ∈ U.Ω ∧ f z ≠ 0

def DifferentialCoordinateSystem : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : BoundaryClosedFlags X n) (π : Z → X) (s : Z → ℂ), U.radial_contraction_and_connected → IsInvariantCoveringOn G π U.Ω → (U.pull π).DifferentiablePointGerm s →
  (∃ z, π z ∈ U.Ω ∧ s z ≠ 0) →
    ∃ O, IsOpen O ∧ O.Nonempty ∧ ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ boundary_section_condition U π s ξ

def covering_branches_off_finite_set : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (C : BoundaryClosedFlags X 1) (π : Z → X), C.radial_contraction_condition → IsInvariantCoveringOn G π C.Ω →
  (∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ t, Q.eval t = MvPolynomial.eval (field_range_le_of_ratios_generate t) C.Δ) ∧ (integral_family_over_fraction_field C).Finite ∧
  (∀ O : Set ℂ, IsOpen O → Convex ℝ O → O ⊆ (integral_family_over_fraction_field C)ᶜ → ∃ τ : Fin C.finrank_adjoin_le_card_of_galois_labels → ℂ → Z, (∀ i, IndependentDerivationEstimates (C.pull π) O (τ i)) ∧
    ∀ t ∈ O, BijOn (fun i => π (τ i t)) univ (C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t))) ∧
  (∀ z, π z ∈ C.Ω → ∃ O τ, IndependentDerivationEstimates (C.pull π) O τ ∧ C.p (π z) 0 ∈ O ∧ τ (C.p (π z) 0) = z) ∧
  ∀ O τ, IndependentDerivationEstimates (C.pull π) O τ → (∀ g : G, IndependentDerivationEstimates (C.pull π) O fun t => g • τ t) ∧
    (∀ t ∈ O, (∀ᶠ z in 𝓝[π ⁻¹' C.Ω] (τ t), τ (C.p (π z) 0) = z) ∧ ∀ᶠ x in 𝓝[C.Ω] (π (τ t)), π (τ (C.p x 0)) = x) ∧
    (∀ O' τ' t, IndependentDerivationEstimates (C.pull π) O' τ' → t ∈ O → t ∈ O' → π (τ' t) = π (τ t) → ∃ g : G, ∀ᶠ w in 𝓝 t, τ' w = g • τ w) ∧
    ∀ s L, boundary_flag_estimate C π s L → ContinuousOn L C.Ω → SmoothHomogeneousFamily O (fun (g : G) t => s (g⁻¹ • τ t)) ∧
      ∀ t ∈ O, lie_word_functional_of_graph_condition π s (π (τ t)) = family_norm_at (fun (g : G) t => s (g⁻¹ • τ t)) t

def finite_boundary_section_exceptions : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (C : BoundaryClosedFlags X 1) (π : Z → X) (s : Z → ℂ) (L : X → ℝ), C.radial_contraction_condition → IsInvariantCoveringOn G π C.Ω → C.IsMeromorphicUnitAtCusp L →
  boundary_flag_estimate C π s L → (∃ t ∉ integral_family_over_fraction_field C, boundary_section_condition C π s (field_range_le_of_ratios_generate t)) → {t | ¬boundary_section_condition C π s (field_range_le_of_ratios_generate t)}.Finite

def weighted_polynomial_condition : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BoundaryClosedFlags X 1) (B : Set ℂ), C.radial_contraction_condition → B.Finite →
  ∃ Δ, BoundaryClosedFlags.radial_contraction_condition ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ ∧
    (∀ f, C.is_differentiable_function f → BoundaryClosedFlags.is_differentiable_function ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ f) ∧ ∀ φ, C.IsMeromorphicUnitAtCusp φ →
      BoundaryClosedFlags.IsMeromorphicUnitAtCusp ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ φ ∧ BoundaryClosedFlags.residue_degree_eq_finrank_of_surjective ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ φ = C.residue_degree_eq_finrank_of_surjective φ

def WeightedRingFiltration : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : BoundaryClosedFlags X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (t₀ : T), BoundaryBundleData G C π c s L →
    ∃ u, InvariantBoundaryPotential G C π c s t₀ u

def exists_boundary_pairing_of_invariant_potential : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : BoundaryClosedFlags X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (t₀ : T) (u : Z → T → ℝ),
  BoundaryBundleData G C π c s L → InvariantBoundaryPotential G C π c s t₀ u → ∃ μ a, BoundaryInvariantPairing G C π c (fun x => Real.log (lie_word_functional_of_graph_condition π s x)) μ a u

def meromorphic_extension_condition : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : BoundaryClosedFlags X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ),
  C.radial_contraction_condition → IsInvariantCoveringOn G π C.Ω → BoundaryInvariantPairing G C π c w μ a u →
    ContinuousOn a C.Ω ∧ ContinuousOn μ C.Ω ∧ (∀ x ∈ C.Ω, 0 ≤ μ x) ∧
    ContDiffOn ℝ 2 (fun t => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), w x) (integral_family_over_fraction_field C)ᶜ ∧
    ContDiffOn ℝ 1 (fun t => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), a x) (integral_family_over_fraction_field C)ᶜ ∧ ∀ t ∉ integral_family_over_fraction_field C,
      etale_solution_det (fun t => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), w x) t = ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), μ x ∧
      2 * Real.pi * |form_component (fun t => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), a x) t| ≤ ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), μ x

def meromorphic_domain_condition : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : BoundaryClosedFlags X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (x : ℝ → X) (η : ℝ → ℂ) (l m : ℝ), C.radial_contraction_condition → IsInvariantCoveringOn G π C.Ω → BoundaryInvariantPairing G C π c w μ a u → 0 < l →
  ContinuousOn x (Icc 0 l) → ContDiff ℝ 1 η → (∀ θ ∈ Icc 0 l, x θ ∈ C.Ω ∧ C.p (x θ) 0 = η θ) → x l = x 0 →
  (∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 l) → (∀ θ ∈ Icc 0 l, π (γ θ) = x θ) → ∀ g : G, γ l = g • γ 0 →
    ∃ b, ∀ t, c t (g • b) = c t b + m) →
    |(∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m| ≤ ∫ θ in (0 : ℝ)..l, √(μ (x θ)) * ‖deriv η θ‖

def meromorphic_continuity_condition : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BoundaryClosedFlags X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ r : ℝ) (Φ : X → ℂ → ℝ) (b : Option ℂ), C.boundary_chart_condition β e σ r₀ → 0 < r → r < r₀ →
  (∀ c, b = some c → c ∈ integral_family_over_fraction_field C) → ContinuousOn (Function.uncurry Φ) (C.Ω ×ˢ univ) →
  (∀ x v (l : ℝ), 0 ≤ l → Φ x (l • v) = l * Φ x v) →
    window_bound_of_iterated_jump (fun t v => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), Φ x v) b r = ∑ i with β i = b, ∫ θ in (0 : ℝ)..2 * Real.pi,
      Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) (deriv (fun θ => meromorphic_factor b (e i) (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) θ)

def polynomial_bound_growth_condition : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : BoundaryClosedFlags X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ) (b : Option ℂ),
  C.radial_contraction_condition → IsInvariantCoveringOn G π C.Ω → BoundaryInvariantPairing G C π c w μ a u → C.boundary_chart_condition β e σ r₀ →
  (∀ i, equivariant_lift_bound G π c (σ i) (m i)) → (∀ c, b = some c → c ∈ integral_family_over_fraction_field C) → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |window_bound_of_iterated_jump (fun t => ⇑(∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), a x)) b r - ∑ i with β i = b, m i| ≤
      C.finrank_adjoin_le_card_of_galois_labels * window_bound_of_iterated_jump (fun t v => √(etale_solution_det (fun t => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), w x) t) * ‖v‖) b r

def meromorphic_continuation_condition : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : BoundaryClosedFlags X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (δ : ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ), BoundaryBundleData G C π c s L →
  C.boundary_control L δ → C.boundary_chart_condition β e σ r₀ → (∀ i, equivariant_lift_bound G π c (σ i) (m i)) → |∑ i, m i| ≤ 2 * δ

def exists_uniform_sharp_mordell_bound : Prop := ∀ (d : ℕ) (A : TopologicalGroupData (d + 2)) (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z]
  [MulAction A.G Z] (C : BoundaryClosedFlags X 1) (y : X → Space_1 (d + 2)) (π : Z → X) (ι : Z → A.E) (s : Z → ℂ) (L : X → ℝ),
  C.radial_contraction_condition → C.boundary_flag_compatible y → A.projective_pullback_compatible y π ι → C.IsMeromorphicUnitAtCusp L → boundary_flag_estimate C π s L → (∃ t ∉ integral_family_over_fraction_field C, boundary_section_condition C π s (field_range_le_of_ratios_generate t)) →
    C.residue_degree_eq_finrank_of_surjective (exists_bounded_degree_map y) ≤ 2 * C.residue_degree_eq_finrank_of_surjective L

def meromorphic_continuity_condition_2 : Prop := ∀ (d : ℕ) (A : TopologicalGroupData (d + 2)), LaurentChainConditions A.F

end w_arith.PolynomialLinearAlgebra_1.Order
