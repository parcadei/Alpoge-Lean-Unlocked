import P.FieldRangeLeOfRatiosGenerate_M64111

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open Order

structure Tow_100 (X : Type) [TopologicalSpace X] : Type 1 where
  G : Type
  [grp : Group G]
  Z : Type
  [top : TopologicalSpace Z]
  [act : MulAction G Z]
  π : Z → X
  principal : IsInvariantCoveringOn G π univ
  N : ℕ → Subgroup G
  residual : subgroup_sequence_condition N
  anti : Antitone N
  free : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1
  T : Type
  [exists_universal_polynomial_system : MulAction G T]
  t₀ : T
  c : T → T → ℝ
  norm_data : AlternatingDefectBound c
  map_int_smul : ∀ (g : G) s t, c (g • s) (g • t) = c s t

attribute [instance] Tow_100.grp Tow_100.top Tow_100.act Tow_100.exists_universal_polynomial_system

variable {X : Type} [TopologicalSpace X] {n : ℕ}

def BoundaryClosedFlags.matrix_orbit_condition (U : BoundaryClosedFlags X n) (σ : ℂ → X) : Prop :=
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω) ∧ ∀ i, MeromorphicAt (fun s => U.p (σ s) i) 0

def BoundaryClosedFlags.rational_exponent_condition (U : BoundaryClosedFlags X n) (θ : X → ℝ) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (C : BoundaryClosedFlags Y 1) (ι : Y → X),
  C.radial_contraction_and_connected → ContinuousOn ι C.Ω → MapsTo ι C.Ω U.Ω → (∀ i, C.is_differentiable_function fun y => U.p (ι y) i) → C.Le (θ ∘ ι) 0 →
    ∃ ξ, ∀ y ∈ C.Ω, U.p (ι y) = ξ

namespace Tow_100
variable (A : Tow_100 X)

abbrev IterateUpperBound (j : ℕ) : Type := Quotient (MulAction.orbitRel (A.N j) A.Z)

def proj (j : ℕ) : A.IterateUpperBound j → X := Quotient.lift A.π fun _ b ⟨g, h⟩ => h ▸ A.principal.inv g.1 b

def con_101 {i j : ℕ} (h : i ≤ j) : A.IterateUpperBound j → A.IterateUpperBound i :=
  Quotient.map' id fun _ _ ⟨g, e⟩ => ⟨⟨g.1, A.anti h g.2⟩, e⟩

def MonotoneSubadditiveFunctional (σ : ℂ → X) (P : A.G → Prop) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → A.Z,
  ContinuousOn γ (Icc 0 (2 * Real.pi)) → (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = σ (circleMap 0 r θ)) →
    ∀ g : A.G, γ (2 * Real.pi) = g • γ 0 → P g

def meromorphic_growth_condition_2 (m : ℝ) (g : A.G) : Prop := ∃ l : ℕ, 0 < l ∧ ∃ b, ∀ t, A.c t (g ^ l • b) = A.c t b + l * m

def boundary_flag_condition (U : BoundaryClosedFlags X n) (ψ : X → ℝ) : Prop := ∀ σ a, U.matrix_orbit_condition σ → complex_pullback_growth_condition σ ψ a → A.MonotoneSubadditiveFunctional σ (A.meromorphic_growth_condition_2 (-a))

def bounded_polynomial_representation_1 (U : BoundaryClosedFlags X n) (θ : X → ℝ) : Prop := ∀ σ a, U.matrix_orbit_condition σ → complex_pullback_growth_condition σ θ a → A.MonotoneSubadditiveFunctional σ fun g => g = 1 ↔ a = 0

def boundary_flag_condition_2 (U : BoundaryClosedFlags X n) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (C : BoundaryClosedFlags Y 1) (ι : Y → A.Z),
  C.radial_contraction_and_connected → ContinuousOn ι C.Ω → MapsTo (A.π ∘ ι) C.Ω U.Ω → (∀ i, C.is_differentiable_function fun y => U.p (A.π (ι y)) i) →
    ∃ ξ, ∀ y ∈ C.Ω, U.p (A.π (ι y)) = ξ

def boundary_weight_condition (U : BoundaryClosedFlags X n) (θ : X → ℝ) : Prop := ∃ h, U.is_differentiable_function h ∧ (∃ x ∈ U.Ω, h x ≠ 0) ∧ ∀ m : ℝ, ∀ᶠ j in atTop,
  ∀ σ a, (U.pull (A.proj j)).matrix_orbit_condition σ → (∃ᶠ s in 𝓝[≠] (0 : ℂ), h (A.proj j (σ s)) ≠ 0) →
    complex_pullback_growth_condition σ (θ ∘ A.proj j) a → a = 0 ∨ a ≤ -m

def boundary_flag_growth_condition (U : BoundaryClosedFlags X n) (κ Λ : X → ℝ) : Prop :=
  ∀ j, (U.pull (A.proj j)).exists_spanning_families_of_power_bound (Λ ∘ A.proj j) ⊆ (U.pull (A.proj j)).derivation_coordinate_valuation ((κ + Λ) ∘ A.proj j)

def derivation_scalar_integrality (U : BoundaryClosedFlags X n) (ψ : X → ℝ) : Prop := ∀ (i k : ℕ) (V : BoundaryClosedFlags (A.IterateUpperBound i) (k + 1)) (L : A.IterateUpperBound i → ℝ)
  (c : ℝ), V.radial_contraction_and_connected → MapsTo (A.proj i) V.Ω U.Ω → (∀ l, V.is_differentiable_function fun x => U.p (A.proj i x) l) → V.regular_real_function L →
  0 < c → (∃ᶠ j in atTop, ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.con_101 h)).derivation_coordinate_valuation (L ∘ A.con_101 h))) →
    ∃ᶠ l in exists_finite_coordinates_of_rel_prime k, (V.exists_branched_fibers_and_pullback l).residue_degree_eq_finrank_of_surjective (ψ ∘ A.proj i) ≤ 2 * (V.exists_branched_fibers_and_pullback l).residue_degree_eq_finrank_of_surjective L

end Tow_100

def proper_flat_model_field_range_extension : Prop := ∀ (X : Type) [TopologicalSpace X] (A : Tow_100 X) (j : ℕ), 0 < (A.N j).index ∧
  (∀ (n : ℕ) (U : BoundaryClosedFlags X n), U.Isc_100 (A.proj j) (A.N j).index) ∧ IsCoveringMap (A.proj j) ∧
  IsInvariantCoveringOn (A.N j) (Quotient.mk'' : A.Z → A.IterateUpperBound j) univ ∧
  (∀ g : A.G, ∃ e : A.IterateUpperBound j ≃ₜ A.IterateUpperBound j, ∀ z, e (Quotient.mk'' z) = Quotient.mk'' (g • z)) ∧
  ∀ i (h : i ≤ j), A.proj i ∘ A.con_101 h = A.proj j ∧ IsCoveringMap (A.con_101 h) ∧
    ∀ (n : ℕ) (V : BoundaryClosedFlags (A.IterateUpperBound i) n), V.Isc_100 (A.con_101 h) ((A.N j).relIndex (A.N i))

def meromorphic_continuity_condition_1 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n), U.radial_contraction_condition →
  (∀ σ, U.matrix_orbit_condition σ → (∀ f, U.is_differentiable_function f → MeromorphicAt (f ∘ σ) 0) ∧ (∀ φ, U.regular_real_function φ → ∃ a : ℤ, complex_pullback_growth_condition σ φ a) ∧
    ∀ φ, U.IsMeromorphicUnitAtCusp φ → ∃ a, complex_pullback_growth_condition σ φ a) ∧
  ∀ (k : ℕ) (Y : Type) [TopologicalSpace Y] (V : BoundaryClosedFlags Y k) (ι : Y → X), V.radial_contraction_condition → ContinuousOn ι V.Ω →
    MapsTo ι V.Ω U.Ω → (∀ i, V.is_differentiable_function fun y => U.p (ι y) i) → (∀ σ, V.matrix_orbit_condition σ → U.matrix_orbit_condition (ι ∘ σ)) ∧
      (∀ f, U.is_differentiable_function f → V.is_differentiable_function (f ∘ ι)) ∧ (∀ B, U.SeparatedBasisData B → V.SeparatedBasisData (B ∘ ι)) ∧
      ∀ φ, U.IsMeromorphicUnitAtCusp φ → V.IsMeromorphicUnitAtCusp (φ ∘ ι)

def meromorphic_extension_property : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (A : Tow_100 X) (ψ : X → ℝ),
  U.radial_contraction_condition → U.IsMeromorphicUnitAtCusp ψ → A.boundary_flag_condition U ψ → A.derivation_scalar_integrality U ψ

def meromorphic_continuation_condition_1 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (A : Tow_100 X) (θ : X → ℝ),
  U.radial_contraction_condition → U.IsMeromorphicUnitAtCusp θ → A.bounded_polynomial_representation_1 U θ → U.rational_exponent_condition θ → A.boundary_flag_condition_2 U

end w_arith.PolynomialLinearAlgebra_1
