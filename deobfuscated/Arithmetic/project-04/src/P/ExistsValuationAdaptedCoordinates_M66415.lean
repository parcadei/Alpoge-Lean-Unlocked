import P.ExistsIterateCloseToConstant_M27564
import P.DirectionalValuationData_M17190
import P.ModelLiftingPrinciples_M50454
import P.ExistsBihomogeneousCoordinates_M86068
import P.CompactChartDensityGluing_M35625

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

section
variable {X Y : Type} [TopologicalSpace X] {n : ℕ}

def BoundaryClosedFlags.comp (U : BoundaryClosedFlags X n) (x : X) : BoundaryClosedFlags X n := ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩

def BoundaryClosedFlags.regular_at_point (U : BoundaryClosedFlags X n) (f : X → ℂ) (x : X) (μ : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ z in 𝓝[U.Ω] x, ‖f z‖ ≤ C * ‖U.p z - U.p x‖ ^ μ

def BoundaryClosedFlags.NormalizedMomentBounds (U : BoundaryClosedFlags X (n + 1)) (c : ℕ) (x : X) (μ : ℕ) : Prop := ∃ c' : ℕ, ∀ l : ℕ,
  ∃ F : Fin ((l * μ + n).choose (n + 1)) → X → ℂ, (∀ i, F i ∈ U.derivation_coordinate_valuation (((l * c + c' : ℕ) : ℝ) • U.α)) ∧
    ∀ a : Fin ((l * μ + n).choose (n + 1)) → ℂ, U.regular_at_point (∑ i, a i • F i) x (l * μ) → a = 0

def BoundaryClosedFlags.exists_valuation_adapted_coordinates (U : BoundaryClosedFlags X n) (c : ℕ) (x : X) (μ : ℕ) : Set X :=
  {z ∈ U.Ω | ∀ f ∈ U.derivation_coordinate_valuation ((c : ℝ) • U.α), U.regular_at_point f x μ → f z = 0}

def BoundaryClosedFlags.valuation_subrings_agree_at (U : BoundaryClosedFlags X n) (c : ℕ) : Prop :=
  ∀ x₀ ∈ U.Ω, ∃ f ∈ U.derivation_coordinate_valuation ((c : ℝ) • U.α), f x₀ = 1 ∧ ∀ x ∈ U.exists_nearby_value_with_bounded_finset (U.p x₀), x ≠ x₀ → f x = 0

def fiber_product_fst {W B : Type} (a : Y → B) (b : W → B) (z : {z : Y × W // a z.1 = b z.2}) : Y := z.1.1

end

namespace Core

structure ArithmeticProductHypotheses : Prop where
  height_parameter_estimate_1 : valued_extension_condition_1.uniform_dimension_bound_under_perturbation
  differential_continuity_9 : valued_extension_condition_1.pullback_dimension_mono_under_shift
  differential_continuity_16 : valued_extension_condition_1.frequently_dimension_lower_bound_1
  differential_continuity_4 : valued_extension_condition_1.directional_differentiability_condition
  differential_continuity_12 : valued_extension_condition_1.continuous_map_condition
  common : valued_extension_condition_1.InvariantPairHypotheses
  continuous_differential_condition_24 : valued_extension_condition_1.cusp_pullback_density_le
  submodule_condition_of_data : valued_extension_condition_1.finrank_span_pow_bound_by_trdeg
  weierstrass_ratio_bound : valued_extension_condition_1.flag_functional_supporting_bound
  differential_estimate_2 : valued_extension_condition_1.flag_density_lower_bound_of_lift
  evaluation : valued_extension_condition_1.polynomial_bound_hypothesis
  eventually_not_smul : valued_extension_condition_1.four_term_relation
  differential_continuity_18 : valued_extension_condition_1.differentiable_map_condition_2
  finite_differential_condition_5 : valued_extension_condition_1.differential_continuity_hypothesis_2
  continuous_derivative_bound : valued_extension_condition_1.flag_density_monotonicity
  dual : valued_extension_condition_1.Dual
  lowerBound : valued_extension_condition_1.integer_parameter_condition
  limit : valued_extension_condition_1.directional_derivative_nonneg_criterion
  field_tower_derivation_property_of_uniformity : GeneratedSubspace.BoundedSpecialization
  count_continuity : Count_1.boundary_integrability_and_space_formula
  finite_count_property : Count_1.boundary_dimension_formula
  dense_rational_place_criterion : DenseRationalPlaceSystem.exists_clopen_chart_over_subalgebra
  prime_absolute_value_condition_1 : DenseRationalPlaceSystem.prime_absolute_value_condition_4

def continuous_extension_condition_11 : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ c : ℕ, ∀ (X : Type) [TopologicalSpace X]
  (U : BoundaryClosedFlags X n), U.radial_contraction_condition → U.Δ = Δ → U.valuation_subrings_agree_at c

def local_taylor_congruence : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n), U.radial_contraction_condition → ∀ x ∈ U.Ω,
  (∀ f, U.DifferentiablePointGerm f → ∃ q : MvPolynomial (Fin n) ℂ, U.regular_at_point (fun z => f z - MvPolynomial.eval (U.p z - U.p x) q) x μ) ∧
  (∀ q : MvPolynomial (Fin n) ℂ, U.regular_at_point (fun z => MvPolynomial.eval (U.p z - U.p x) q) x μ ↔
    q ∈ Ideal.span (range MvPolynomial.X) ^ μ) ∧
  ∀ A : Submodule ℂ (X → ℂ), (∀ f ∈ A, U.DifferentiablePointGerm f) → ∃ l : A →ₗ[ℂ] (Fin ((μ + n - 1).choose n) → ℂ),
    ∀ f, l f = 0 → U.regular_at_point f.1 x μ

def intermediate_field_continuity_1 : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n), U.radial_contraction_condition → U.valuation_subrings_agree_at c →
  ∀ x ∈ U.Ω, (∀ ξ, (U.exists_valuation_adapted_coordinates c x μ ∩ U.exists_nearby_value_with_bounded_finset ξ).ncard ≤ (μ + n - 1).choose n) ∧ ∃ (r : ℕ) (g : Fin r → X → ℂ),
    (∀ i, g i ∈ U.derivation_coordinate_valuation ((c : ℝ) • U.α) ∧ U.regular_at_point (g i) x μ) ∧ U.exists_valuation_adapted_coordinates c x μ = {z ∈ U.Ω | ∀ i, g i z = 0}

def polynomial_ideal_germ_representation : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (g : Fin r → X → ℂ), U.radial_contraction_condition →
  (∀ i, U.is_differentiable_function (g i)) → ∃ I : Ideal (MvPolynomial (Fin n) ℂ),
    U.p '' {z ∈ U.Ω | ∀ i, g i z = 0} = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0} ∧
    ∀ Q ∈ I, ∃ a : Fin r → X → ℂ, (∀ i, U.DifferentiablePointGerm (a i)) ∧ ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) Q = ∑ i, a i z * g i z

def continuous_subfield_condition_1 : Prop := ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (Δ : MvPolynomial (Fin n) ℂ),
  {ξ : Space_1 n | MvPolynomial.eval ξ Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (u : Fin n → K) (i : Fin n), IsTranscendenceBasis ℂ ![u i] ∧
      IntermediateField.adjoin ℂ (range u) = ⊤ ∧ MvPolynomial.aeval u Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.aeval u Q = 0

def continuous_embedding_condition_2 : Prop := ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (Δ : MvPolynomial (Fin n) ℂ),
  {ξ : Space_1 n | MvPolynomial.eval ξ Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (C : BoundaryClosedFlags Y 1) (γ : Y → Space_1 n) (i : Fin n), C.radial_contraction_and_connected ∧ Continuous γ ∧
      (∀ l, C.is_differentiable_function fun y => γ y l) ∧ ∀ y, γ y i = C.p y 0 ∧ MvPolynomial.eval (γ y) Δ ≠ 0 ∧
        ∀ Q ∈ I, MvPolynomial.eval (γ y) Q = 0

def continuous_field_extension_condition : Prop := ∀ (k d : ℕ) (Y W B : Type) [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace B]
  (C : BoundaryClosedFlags Y k) (a : Y → B) (b : W → B) (O : Set B), Continuous a → MapsTo a C.Ω O → IsCoveringMapOn b O →
    IsCoveringMapOn (fiber_product_fst a b) C.Ω ∧ ((∀ t ∈ O, (b ⁻¹' {t}).encard = d) → C.Isc_100 (fiber_product_fst a b) d)

def continuous_restriction_condition_1 : Prop := ∀ (n N : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : Tow_100 X) (U : BoundaryClosedFlags X n)
  (C : BoundaryClosedFlags Y 1) (ι : Y → X), A.boundary_flag_condition_2 U → C.radial_contraction_and_connected → Continuous ι → MapsTo ι C.Ω U.Ω →
  (∀ i, C.is_differentiable_function fun y => U.p (ι y) i) → (¬ ∃ ξ, ∀ y ∈ C.Ω, U.p (ι y) = ξ) → ∀ᶠ j in atTop,
    ∀ z ∈ (C.pull (fiber_product_fst ι (A.proj j))).Ω, N < ((C.pull (fiber_product_fst ι (A.proj j))).comp z).finrank_adjoin_le_card_of_galois_labels

def continuous_field_map_condition : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (A : Tow_100 X) (U : BoundaryClosedFlags X n)
  (I : Ideal (MvPolynomial (Fin n) ℂ)), U.radial_contraction_condition → A.boundary_flag_condition_2 U →
  {ξ : Space_1 n | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite → ∀ᶠ j in atTop,
    ∀ (r : ℕ) (g : Fin r → A.IterateUpperBound j → ℂ), (∀ i, (U.pull (A.proj j)).is_differentiable_function (g i)) →
      (∀ ξ, {z ∈ (U.pull (A.proj j)).exists_nearby_value_with_bounded_finset ξ | ∀ i, g i z = 0}.ncard ≤ N) → ∃ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 ∧
        (∀ Q ∈ I, MvPolynomial.eval ξ Q = 0) ∧ ∀ z ∈ (U.pull (A.proj j)).exists_nearby_value_with_bounded_finset ξ, ∃ i, g i z ≠ 0

def ideal_sheaf_locus_condition : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (A : Tow_100 X) (U : BoundaryClosedFlags X n) (z : A.Z),
  U.radial_contraction_condition → A.boundary_flag_condition_2 U → (∀ j, (U.pull (A.proj j)).valuation_subrings_agree_at c) → A.π z ∈ U.Ω →
    ∃ j, ((U.pull (A.proj j)).exists_valuation_adapted_coordinates c (Quotient.mk'' z) μ).Finite

def coordinate_power_germ_representation : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (g : Fin r → X → ℂ), U.radial_contraction_condition →
  (∀ i, U.is_differentiable_function (g i)) → {z ∈ U.Ω | ∀ i, g i z = 0}.Finite → ∀ x ∈ U.Ω, ∃ (e : ℕ) (u : MvPolynomial (Fin n) ℂ),
    MvPolynomial.eval (U.p x) u ≠ 0 ∧ ∀ k, ∃ a : Fin r → X → ℂ, (∀ i, U.DifferentiablePointGerm (a i)) ∧
      ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) u * (U.p z k - U.p x k) ^ e = ∑ i, a i z * g i z

def field_continuity_condition_1 : Prop := ∀ (n r e l T : ℕ) (g : Fin r → MvPolynomial (Fin n) ℂ) (J : Ideal (MvPolynomial (Fin n) ℂ)),
  Ideal.span (range g) ^ l ≤ J → (∀ k, MvPolynomial.X k ^ e ∈ Ideal.span (range g) ⊔ J) → n * e ≤ T → ∀ q,
    ∃ q' ∈ Submodule.span ℂ {h | ∃ (β : Fin r → ℕ) (s : MvPolynomial (Fin n) ℂ), ∑ i, β i ≤ l ∧ s.totalDegree ≤ T ∧
      h = s * ∏ i, g i ^ β i}, q - q' ∈ J

def is_continuous_embedding : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)), U.radial_contraction_condition →
  U.valuation_subrings_agree_at c → ∀ x ∈ U.Ω, (U.exists_valuation_adapted_coordinates c x μ).Finite → U.NormalizedMomentBounds c x μ ∧ (U.comp x).NormalizedMomentBounds c x μ

def continuous_scalar_condition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : Tow_100 X) (U : BoundaryClosedFlags X (n + 1)), U.radial_contraction_and_connected →
  A.boundary_flag_condition_2 U → ∃ c : ℕ, ∀ μ : ℕ, ∃ (i : ℕ) (z : A.IterateUpperBound i), A.proj i z ∈ U.Ω ∧ volume ((U.p ∘ A.proj i) ''
    {w ∈ ((U.pull (A.proj i)).comp z).Ω | ((U.pull (A.proj i)).comp z).NormalizedMomentBounds c w μ}) ≠ 0

def continuous_map_condition_1 : Prop := ∀ (n c μ t r : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (Λ : X → ℝ)
  (x : Fin r → X), U.radial_contraction_and_connected → U.IsMeromorphicUnitAtCusp Λ → 0 < t → (∀ i, x i ∈ U.Ω ∧ U.NormalizedMomentBounds c (x i) (t * μ) ∧ ∃ k : ℕ, 0 < k ∧
    ∃ σ ∈ U.derivation_coordinate_valuation ((k : ℝ) • Λ), σ (x i) ≠ 0 ∧ ∀ j < i, U.regular_at_point σ (x j) (k * μ)) →
    r * μ ^ (n + 1) ≤ U.compact_chart_density_gluing (Λ + (c / t : ℝ) • U.α)

def derivative_continuity_condition : Prop := ∀ (n c μ t : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (Λ : X → ℝ), U.radial_contraction_and_connected →
  U.IsMeromorphicUnitAtCusp Λ → 0 < μ → 0 < t → volume (U.p '' {w ∈ U.Ω | U.NormalizedMomentBounds c w (t * μ)}) ≠ 0 → ∃ (r : ℕ) (x : Fin r → X),
    Function.Injective x ∧ (∀ i, x i ∈ U.Ω) ∧ r * μ ^ (n + 1) ≤ U.compact_chart_density_gluing (Λ + (c / t : ℝ) • U.α) ∧
      ∀ k : ℕ, 0 < k → ∀ σ ∈ U.derivation_coordinate_valuation ((k : ℝ) • Λ), (∀ i, U.regular_at_point σ (x i) (k * μ)) → σ = 0

def differential_map_condition : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (x : Fin r → X),
  U.radial_contraction_and_connected → Function.Injective x → (∀ i, x i ∈ U.Ω) → ∃ (V : BoundaryClosedFlags X (n + 1)) (χ : X → ℝ),
    U.has_unit_multiplier V 1 ∧ V.p = U.p ∧ V.regular_real_function χ ∧
    (∀ (Λ : X → ℝ) (μ : ℕ), U.IsMeromorphicUnitAtCusp Λ → ∀ f ∈ V.derivation_coordinate_valuation (Λ + (μ : ℝ) • χ),
      ∃ g ∈ U.derivation_coordinate_valuation Λ, EqOn g f V.Ω ∧ ∀ i, U.regular_at_point g (x i) μ) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ), U.Isc_100 π d → U.IsMeromorphicUnitAtCusp L →
      dim ((U.pull π).derivation_coordinate_valuation (L ∘ π)) ≤ dim ((V.pull π).derivation_coordinate_valuation ((L + (μ : ℝ) • χ) ∘ π)) + r * (d * (μ + n).choose (n + 1))

def DirectionalValuationData : Prop := ∀ (n c μ t i : ℕ) (X : Type) [TopologicalSpace X] (A : Tow_100 X) (U : BoundaryClosedFlags X (n + 1)) (ψ : X → ℝ)
  (V : BoundaryClosedFlags (A.IterateUpperBound i) (n + 1)) (L : A.IterateUpperBound i → ℝ), A.derivation_scalar_integrality U ψ → V.radial_contraction_and_connected → MapsTo (A.proj i) V.Ω U.Ω →
  V.p = U.p ∘ A.proj i → V.IsMeromorphicUnitAtCusp (ψ ∘ A.proj i) → V.regular_real_function L → 0 < μ → 0 < t →
  volume (V.p '' {w ∈ V.Ω | V.NormalizedMomentBounds c w (t * μ)}) ≠ 0 → ∀ η > (0 : ℝ), ∀ᶠ j in atTop, ∀ h : i ≤ j,
    (dim ((V.pull (A.con_101 h)).derivation_coordinate_valuation (L ∘ A.con_101 h)) : ℝ) ≤ (A.N j).relIndex (A.N i) * ((μ + n).choose (n + 1) /
      μ ^ (n + 1) * V.compact_chart_density_gluing (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • V.α) + η)

def polynomial_size_arithmetic_bound_1 : Prop := ∀ (n i : ℕ) (X : Type) [TopologicalSpace X] (A : Tow_100 X) (U : BoundaryClosedFlags X (n + 1))
  (z : A.IterateUpperBound i), U.radial_contraction_and_connected → A.proj i z ∈ U.Ω → ∃ r : ℕ, r ≤ (A.N i).index ∧ ∀ φ, U.IsMeromorphicUnitAtCusp φ →
    r * ((U.pull (A.proj i)).comp z).compact_chart_density_gluing (φ ∘ A.proj i) ≤ (U.pull (A.proj i)).compact_chart_density_gluing (φ ∘ A.proj i) ∧ ∀ j (h : i ≤ j),
      dim ((U.pull (A.proj j)).derivation_coordinate_valuation (φ ∘ A.proj j)) ≤
        r * dim ((((U.pull (A.proj i)).comp z).pull (A.con_101 h)).derivation_coordinate_valuation (φ ∘ A.proj j))

def Wro_100 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : Tow_100 X) (U : BoundaryClosedFlags X (n + 1)) (ψ L : X → ℝ),
  U.radial_contraction_and_connected → A.derivation_scalar_integrality U ψ → A.boundary_flag_condition_2 U → U.IsMeromorphicUnitAtCusp ψ → U.regular_real_function L → ∀ η > (0 : ℝ), ∀ᶠ j in atTop,
    ((n + 1).factorial * dim ((U.pull (A.proj j)).derivation_coordinate_valuation (L ∘ A.proj j)) : ℝ) ≤
      (A.N j).index * (U.compact_chart_density_gluing (L - (1 / 2 : ℝ) • ψ) + η)

def continuous_coordinate_condition : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BoundaryClosedFlags X 1) (κ θ : X → ℝ) (m : ℝ), C.radial_contraction_condition →
  C.regular_real_function κ → C.IsMeromorphicUnitAtCusp θ → 0 < m → (∀ σ a, C.matrix_orbit_condition σ → (∀ ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ s) ≠ ξ) →
    complex_pullback_growth_condition σ θ a → a = 0 ∨ a ≤ -m) → C.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp (κ x - θ x / m))) < ⊤ →
    C.residue_degree_eq_finrank_of_surjective κ - 2 * C.residue_degree_eq_finrank_of_surjective θ / m ≤ 2 * C.prime_matrix_condition_of_siegel_geometry

def pullback_asymptotic_bound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : Tow_100 X) (U V : BoundaryClosedFlags X (n + 1)) (J : X → ℂ)
  (κ θ : X → ℝ), U.radial_contraction_and_connected → U.regular_real_function κ → U.regular_real_function θ → A.boundary_weight_condition U θ →
  (∀ ε > (0 : ℝ), U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤) → U.has_unit_multiplier V J → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, ∀ᶠ L in exists_finite_coordinates_of_rel_prime n,
      (A.N j).index * (n * V.finrank_adjoin_le_card_of_galois_labels + (V.flag_functional κ - η)) ≤ 2 * ((V.pull (A.proj j)).exists_branched_fibers_and_pullback L).prime_matrix_condition_of_siegel_geometry

def tag_angle_condition : Prop := ∀ (n m M : ℕ) (X : Type) [TopologicalSpace X] (A : Tow_100 X) (U V : BoundaryClosedFlags X (n + 1))
  (ψ κ θ : X → ℝ) (v : ℤ × ℤ × ℤ), A.BoundaryBundleData U ψ κ θ m → U.rooted_direction_relation V (U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ v) → ∀ η > (0 : ℝ),
  ∃ R : ℕ → ℝ, (∀ k : ℕ, 1 ≤ k → k * V.finrank_adjoin_le_card_of_galois_labels + (n * V.finrank_adjoin_le_card_of_galois_labels + (V.flag_functional κ - η)) / 2 ≤ (fwdDiff 1)^[n] R k) ∧
    (∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (n + 1) * V.finrank_adjoin_le_card_of_galois_labels - (2 * n + 4) * k ^ n * ((n + 1) * V.flag_functional U.α) ≤ (n + 1).factorial * R k) ∧
    ∀ k ≤ M, (n + 1).factorial * R k ≤ U.compact_chart_density_gluing (κ + (k : ℝ) • U.exists_iterate_close_to_constant ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η

def boundary_flag_lift_shift_inequality : Prop := ∀ (n c l : ℕ) (X : Type) [TopologicalSpace X] (U V' : BoundaryClosedFlags X (n + 1)) (Λ : X → ℝ),
  U.radial_contraction_and_connected → U.IsMeromorphicUnitAtCusp Λ → U.BlockNormalForm Λ c → 0 < l → U.rooted_direction_relation V' ((l : ℝ) • Λ) →
    ∃ V, U.rooted_direction_relation V (Λ + (c + 1 : ℝ) • U.α) ∧ V'.finrank_adjoin_le_card_of_galois_labels / l ^ (n + 1) + (c + 1) * ((n + 1) * V'.flag_functional U.α / l ^ n) ≤ V.finrank_adjoin_le_card_of_galois_labels

def continuous_extension_condition_5 : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → weighted_sq_integral_interpolation → continuous_extension_condition_11

def continuous_evaluation_condition_2 : Prop := EquivariantRadialContraction → local_taylor_congruence

def continuous_adjoin_condition : Prop := EquivariantRadialContraction → local_taylor_congruence → intermediate_field_continuity_1

def continuous_field_extension_condition_1 : Prop := EquivariantRadialContraction → polynomial_ideal_germ_representation

def torus_continuity_condition : Prop := ArithmeticProductHypotheses → continuous_subfield_condition_1 → continuous_embedding_condition_2

def continuous_lift_condition_1 : Prop := EquivariantRadialContraction → proper_flat_model_field_range_extension → continuous_field_extension_condition → continuous_restriction_condition_1

def continuous_field_extension_condition_2 : Prop := EquivariantRadialContraction → proper_flat_model_field_range_extension → meromorphic_continuity_condition_1 → continuous_embedding_condition_2 → continuous_field_extension_condition → continuous_restriction_condition_1 → continuous_field_map_condition

def ideal_sheaf_locus_of_coefficient_condition : Prop := EquivariantRadialContraction → proper_flat_model_field_range_extension → intermediate_field_continuity_1 → polynomial_ideal_germ_representation → continuous_field_map_condition → ideal_sheaf_locus_condition

def intermediate_field_continuity_9 : Prop := polynomial_ideal_germ_representation → coordinate_power_germ_representation

def continuous_field_extension_condition_5 : Prop := EquivariantRadialContraction → local_taylor_congruence → intermediate_field_continuity_1 → coordinate_power_germ_representation → field_continuity_condition_1 → is_continuous_embedding

def continuous_field_condition_2 : Prop := EquivariantRadialContraction → proper_flat_model_field_range_extension → continuous_extension_condition_11 → ideal_sheaf_locus_condition → is_continuous_embedding → continuous_scalar_condition

def continuous_map_of_differentiable_chart : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → continuous_map_condition_1

def derivative_map_condition : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → continuous_map_condition_1 → derivative_continuity_condition

def differential_map_of_radial_contraction : Prop := EquivariantRadialContraction → IntegralityAndDegreeGrowthBounds → local_taylor_congruence → differential_map_condition

def directional_valuation_data_of_duality : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → proper_flat_model_field_range_extension → derivative_continuity_condition → differential_map_condition → DirectionalValuationData

def subfield_continuity_condition : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → proper_flat_model_field_range_extension → polynomial_size_arithmetic_bound_1

def wronskian_bounds_of_chart_conditions : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → proper_flat_model_field_range_extension → continuous_scalar_condition → DirectionalValuationData → polynomial_size_arithmetic_bound_1 → Wro_100

def continuous_subfield_condition : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → continuous_coordinate_condition

def pullback_asymptotic_bound_of_continuous_chart : Prop := EquivariantRadialContraction → IntegralityAndDegreeGrowthBounds → ArithmeticProductHypotheses → proper_flat_model_field_range_extension → meromorphic_continuity_condition_1 → continuous_coordinate_condition → pullback_asymptotic_bound

def tag_angle_of_witt_and_residue : Prop := EquivariantRadialContraction → IntegralityAndDegreeGrowthBounds → ArithmeticProductHypotheses → proper_flat_model_field_range_extension → Wro_100 → pullback_asymptotic_bound → tag_angle_condition

def local_differentiability_of_four_term_relation : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → boundary_flag_lift_shift_inequality

def continuous_extension_condition_9 : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → tag_angle_condition → boundary_flag_lift_shift_inequality → measure_condition_5

structure ModelLiftingPrinciples : Prop where
  intermediate_field_integer_property : continuous_subfield_condition_1
  continuity_condition_6 : continuous_field_extension_condition
  polynomial_comparison_1 : field_continuity_condition_1
  measure_difference : continuous_extension_condition_5
  taylor : continuous_evaluation_condition_2
  finite_index_condition_32 : continuous_adjoin_condition
  polynomial_identity_eq_2 : continuous_field_extension_condition_1
  polynomial_identity_5 : torus_continuity_condition
  evaluation_continuous : continuous_lift_condition_1
  uncovered : continuous_field_extension_condition_2
  minimal_polynomial_condition : ideal_sheaf_locus_of_coefficient_condition
  primary : intermediate_field_continuity_9
  polynomial_continuous : continuous_field_extension_condition_5
  polynomial_measure_eq : continuous_field_condition_2
  differential_compatibility_4 : continuous_map_of_differentiable_chart
  derivative_continuity : derivative_map_condition
  differentiability_condition_5 : differential_map_of_radial_contraction
  star : directional_valuation_data_of_duality
  components : subfield_continuity_condition
  deep : wronskian_bounds_of_chart_conditions
  integer_identity : continuous_subfield_condition
  dedekind_domain_result : pullback_asymptotic_bound_of_continuous_chart
  between : tag_angle_of_witt_and_residue
  continuous_differentiability : local_differentiability_of_four_term_relation
  measure_bound_3 : continuous_extension_condition_9

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (l : EquivariantRadialContraction) (c : IntegralityAndDegreeGrowthBounds) (p : weighted_sq_integral_interpolation) (e : ArithmeticProductHypotheses) (v : proper_flat_model_field_range_extension) (a : meromorphic_continuity_condition_1) :
    measure_condition_5 := by
  have measure_difference := s.measure_difference l e p
  have taylor := s.taylor l
  have finite_index_condition_32 := s.finite_index_condition_32 l taylor
  have polynomial_identity_eq_2 := s.polynomial_identity_eq_2 l
  have polynomial_identity_5 := s.polynomial_identity_5 e s.intermediate_field_integer_property
  have evaluation_continuous := s.evaluation_continuous l v s.continuity_condition_6
  have uncovered := s.uncovered l v a polynomial_identity_5 s.continuity_condition_6 evaluation_continuous
  have minimal_polynomial_condition := s.minimal_polynomial_condition l v finite_index_condition_32 polynomial_identity_eq_2 uncovered
  have primary := s.primary polynomial_identity_eq_2
  have polynomial_continuous := s.polynomial_continuous l taylor finite_index_condition_32 primary s.polynomial_comparison_1
  have polynomial_measure_eq := s.polynomial_measure_eq l v measure_difference minimal_polynomial_condition polynomial_continuous
  have differential_compatibility_4 := s.differential_compatibility_4 l e
  have derivative_continuity := s.derivative_continuity l e differential_compatibility_4
  have differentiability_condition_5 := s.differentiability_condition_5 l c taylor
  have star := s.star l e v derivative_continuity differentiability_condition_5
  have components := s.components l e v
  have deep := s.deep l e v polynomial_measure_eq star components
  have integer_identity := s.integer_identity l e
  have dedekind_domain_result := s.dedekind_domain_result l c e v a integer_identity
  have between := s.between l c e v deep dedekind_domain_result
  have continuous_differentiability := s.continuous_differentiability l e
  have measure_bound_3 := s.measure_bound_3 l e between continuous_differentiability
  exact measure_bound_3

end Core
end w_arith.PolynomialLinearAlgebra_1
