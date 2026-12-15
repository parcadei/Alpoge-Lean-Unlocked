module

public import P.FgAdjoinAndIsTranscendenceBasis_M32817
public import P.LocalSqErrorCutoffEstimate_M62496

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

abbrev preserves_product_and_polynomial (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

section FiltrationBreakpoints
variable {B : Type} [Fintype B]
abbrev Ari_100 (B : Type) : Type := B → ℝ × ℝ
def admissible_polynomial_family_estimate (j : B → ℕ) (κ : ℝ) : Measure (Ari_100 B) := Measure.pi fun β =>
  (gaussianReal 0 ((j β + 1) * κ).toNNReal).prod (gaussianReal 0 ((j β + 1) * κ).toNNReal)
def polynomial_expression_bound_map_of_monomials (s t : B → ℝ≥0) (ω : Ari_100 B) : ℝ := ∑ β, (s β * (ω β).1 + t β * (ω β).2)
def elliptic_quotient_parameter (ω : Ari_100 B) (β : B) : ℝ := (ω β).1 + (ω β).2
def exists_bounded_eliminant_of_invariant_family [DecidableEq B] (T : Finset B) : B → ℝ≥0 := fun β => if β ∈ T then 1 else 0

structure HomogeneousEliminationData where
  A : ℝ
  N : ℝ
  Δ : ℝ
  R : ℝ
  ε : ℝ
  r : ℝ
  s : ℝ

namespace HomogeneousEliminationData
variable (P : HomogeneousEliminationData)
def represents_uniformized_map : Set (Ari_100 B) := {ω | ∀ β, P.A ≤ elliptic_quotient_parameter ω β ∧ 0 ≤ (ω β).2}
def prime_function_set : Set (Ari_100 B) := P.represents_uniformized_map ∩ ({ω | ∃ β, P.A + P.Δ ≤ elliptic_quotient_parameter ω β} ∪ {ω | P.N ≤ ∑ β, (ω β).2})
def prime_arithmetic_families : Set (Ari_100 B) := {ω | ∀ β, P.A ≤ elliptic_quotient_parameter ω β ∧ elliptic_quotient_parameter ω β < P.A + P.Δ}
def BoundedProductRing : Set (Ari_100 B) := P.prime_arithmetic_families ∩ {ω | ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < P.R}
def y (ω : Ari_100 B) (β : B) : ℝ := P.A + P.Δ - (ω β).1
def arithmetic_families_of_functions (G : Set (B → ℝ)) : Set (Ari_100 B) := P.prime_arithmetic_families ∩ {ω | (fun β => (ω β).2) ∈ G}
def admissible_function_families (G : Set (B → ℝ)) : Set (Ari_100 B) := P.prime_arithmetic_families ∩ {ω | P.y ω ∈ G}
structure AffineRelationSystem (j : B → ℕ) (κ : ℝ) : Prop where
  ε_pos : 0 < P.ε
  epsilon_le_one_div_hundred : 100 * (Fintype.card B + 1) * P.ε ≤ 1
  discriminant_eq : P.Δ = P.ε * P.N
  exi_138 : 8 ≤ P.ε * P.Δ
  cartan_matrix_a_pos_def : 0 < P.A
  five_mul_le_radius : 5 * P.N ≤ P.R
  r_pos : 0 < P.r
  measurable_box_condition : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(admissible_polynomial_family_estimate j κ).real (P.arithmetic_families_of_functions G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  measurable_box_condition_1 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(admissible_polynomial_family_estimate j κ).real (P.admissible_function_families G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  tail : (admissible_polynomial_family_estimate j κ).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  scalar_nonneg : 0 ≤ P.s
  field_tower_derivation_property_of_uniformity : ∀ β, P.s ≤ (P.A + P.Δ) / (j β + 1) - 5 * P.N - 15
  small : Real.exp (-P.s ^ 2 / (4 * κ)) * (3 * P.N) ^ Fintype.card B ≤ P.ε ^ 2 * P.Δ ^ Fintype.card B
end HomogeneousEliminationData

def EquivariantDomainMap (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) := {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}
def bounded_real_vectors (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := EquivariantDomainMap 0 0 N
end FiltrationBreakpoints

section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

structure TranslatedThresholdFamily (Ω : Fin_101.{0} (preserves_product_and_polynomial p)) (j : B → ℕ) (κ : ℝ) where
  C : Fin_102 (Ari_100 B) (Ω.Sub Unit)
  law : C.ν = admissible_polynomial_family_estimate j κ
  Y : (B → ℤ) → (B → ℝ≥0) → (B → ℝ≥0) → ℝ → Ω.Sub Unit
  value_zero_eq_one : ∀ s t c, Y 0 s t c = C.cell {ω | c ≤ polynomial_expression_bound_map_of_monomials s t ω}
  fix : ∀ z s t c, s ≤ t → Y z s t c = Y 0 s t c
  move : ∀ z, ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, eta_100 (g S) = eta_100 S) ∧ ∀ s t c, g (Y 0 s t c) = Y z s t c
  step_split_measurable_cell : ∀ β c (F : Set (B → ℝ)), MeasurableSet F →
    Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c =
      Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (elliptic_quotient_parameter ⁻¹' F) ⊔
        Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (elliptic_quotient_parameter ⁻¹' F)ᶜ
  meet : ∀ β (E : Set (Ari_100 B)) (a a' s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') →
    eta_100 (C.cell E ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a') ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

abbrev relation_term_degree (j : B → ℕ) : B → ℕ := fun β => j β + 1

variable {p} {j : B → ℕ}
abbrev complex_coordinate_components {A : Type} [Ring A] [Algebra (preserves_product_and_polynomial p) A] (T : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ A) (ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) : A :=
  PolynomialElimination_2.val T ε

namespace TranslatedThresholdFamily
variable {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ} (X : TranslatedThresholdFamily p Ω j κ)
def e : Set (Ari_100 B) → Ω.toint_102.admissible_endomorphisms := (exists_multiplicative_probability X.C).choose
def field_tower_polynomial_criterion (D : ℕ) (k : B → ℤ) : Set (Ari_100 B) := {ω | ∀ β, ⌊(ω β).1 * (p : ℝ) ^ D⌋ = k β}
def M (P : HomogeneousEliminationData) : Ω.Sub Unit := X.C.cell P.represents_uniformized_map
def Pol_101 (P : HomogeneousEliminationData) : Ω.Sub Unit := X.C.cell P.prime_function_set
def matrix_submodule (P : HomogeneousEliminationData) : Ω.Sub Unit := X.C.cell (P.represents_uniformized_map \ P.BoundedProductRing)
def analytic_at_of_local_condition (P : HomogeneousEliminationData) : ℝ := Con_101.rel (X.M P) (X.Pol_101 P)
def endomorphism_degree_condition (D : ℕ) (F : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p) → Ω.toint_102.admissible_endomorphisms) : Prop :=
  ∀ k k' : B → ℤ, ∃ co : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ Ω.toint_102.admissible_endomorphisms,
    (∀ I ∈ co.support, ∀ β, (PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β : ℤ) = (k β - k' β) * p ^ j β) ∧
    ∀ ξ, X.e (field_tower_polynomial_criterion (p := p) D k') * F ξ * X.e (field_tower_polynomial_criterion (p := p) D k) = complex_coordinate_components co ξ
end TranslatedThresholdFamily

structure WittUnitFamily {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ} (X : TranslatedThresholdFamily p Ω j κ) (D c : ℕ) where
  U : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p) → Ω.toint_102.admissible_endomorphismsˣ
  zero : U 0 = 1
  poly : X.endomorphism_degree_condition D fun ξ => (U ξ).1
  uniform_fiber_lower_bound : X.endomorphism_degree_condition D fun ξ => (U ξ)⁻¹.1
  measurable_family_eq : ∀ ξ (F : Set (B → ℝ)), MeasurableSet F → Commute (U ξ).1 (X.e (elliptic_quotient_parameter ⁻¹' F))
  residue_bound_eq : ∀ ξ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).transform_submodule (U ξ).1 = X.C.cell {ω | a ≤ (ω β).2}
  automorphy_factor_action : ∀ ξ ε β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).1}).transform_submodule ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 ≤
    X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1}
  pt : ∀ (z : B → ℤ) (T : Finset B) (a : ℝ), (X.Y 0 (exists_bounded_eliminant_of_invariant_family T) 0 a).transform_submodule (U (PolynomialElimination_2.integer_witt_lift p (preserves_product_and_polynomial p) z)).1 ≤
    X.Y z (exists_bounded_eliminant_of_invariant_family T) 0 (a - c / (p : ℝ) ^ D)

structure SubobjectIntervalQuotient (M : Fin_101.{0} (preserves_product_and_polynomial p)) (j : B → ℕ) (c : ℕ) where
  G : MonodromySubspaceConditions M (B → ℕ)
  U : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p) → M.toint_102.admissible_endomorphismsˣ
  zero : U 0 = 1
  co : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ M.toint_102.admissible_endomorphisms
  homogeneous_coeff_of_weighted_homogeneous : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ M.toint_102.admissible_endomorphisms
  U_eq : ∀ ξ, (U ξ).1 = complex_coordinate_components co ξ
  inv_eq : ∀ ξ, (U ξ)⁻¹.1 = complex_coordinate_components homogeneous_coeff_of_weighted_homogeneous ξ
  hom : ∀ I h h', G.π h' * co I * G.π h ≠ 0 ∨ G.π h' * homogeneous_coeff_of_weighted_homogeneous I * G.π h ≠ 0 →
    ∀ β, h' β * p ^ j β = h β * p ^ j β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β
  automorphy_factor_action : ∀ ξ ε h h' β, h β + c < h' β → G.π h' * ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 * G.π h = 0

structure PeriodicTranslationRepresentation (N : Fin_101.{0} (preserves_product_and_polynomial p)) (j : B → ℕ) where
  G : MonodromySubspaceConditions N (B → ℕ)
  T : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ N.toint_102.admissible_endomorphisms
  rep : PolynomialElimination_2.PeriodicSubmodule p (preserves_product_and_polynomial p) T
  intertwining_relation : ∀ I d, T I * G.π d = G.π (d + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I) * T I

structure IntervalQuotientLift {M : Fin_101.{0} (preserves_product_and_polynomial p)} {c : ℕ} (w : SubobjectIntervalQuotient M j c) (s : ℕ) (η : ℝ) where
  N : Fin_101.{0} (preserves_product_and_polynomial p)
  a : PeriodicTranslationRepresentation N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  value_le_lift : ∀ S, eta_100 S ≤ eta_100 (lift S)
  multiplier_le_cubic : ∀ S, eta_100 (lift S) ≤ (1 + η) * eta_100 S
  singleton_le_lift_box : ∀ d, a.G.fg_adjoin_and_is_transcendence_basis {d} ≤ lift (w.G.fg_adjoin_and_is_transcendence_basis {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s})
  lift_le_scaled_window : ∀ H : Set (B → ℕ),
    lift (w.G.fg_adjoin_and_is_transcendence_basis H) ≤ a.G.fg_adjoin_and_is_transcendence_basis {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.fg_adjoin_and_is_transcendence_basis {d}).transform_submodule (complex_coordinate_components a.T ε) ≤
    lift ((w.G.fg_adjoin_and_is_transcendence_basis {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).transform_submodule (w.U ε).1)

def bounded_complexity_of_uniform_implication (p : ℕ) (j : B → ℕ) (D : ℕ) (d : B → ℕ) (β : B) : ℝ := d β / (p : ℝ) ^ (D + j β)

structure dist_le_of_observable_family_close {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ} (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) (D : ℕ) where
  N : Fin_101.{0} (preserves_product_and_polynomial p)
  a : PeriodicTranslationRepresentation N j
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.matrix_submodule P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  lift_inf_sup : ∀ S, lift (S ⊓ X.M P ⊔ X.matrix_submodule P) = lift S
  lift_top : lift ⊤ = ⊤
  value_le_lift : ∀ S, eta_100 (S ⊓ X.M P) - eta_100 (S ⊓ X.matrix_submodule P) ≤ eta_100 (lift S)
  multiplier_le_cubic : ∀ S, eta_100 (lift S) ≤ eta_100 (S ⊓ X.M P) - eta_100 (S ⊓ X.matrix_submodule P) + P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  top : ∀ d, a.G.π d ≠ 0 → ∀ β, bounded_complexity_of_uniform_implication p j D d β ≤ P.R + P.Δ + 2
  singleton_le_lift_cell : ∀ d, a.G.fg_adjoin_and_is_transcendence_basis {d} ≤ lift (X.C.cell (P.BoundedProductRing ∩ {ω | ∀ β, |P.y ω β - bounded_complexity_of_uniform_implication p j D d β| ≤ 2}))
  lift_cell_le : ∀ E, MeasurableSet E →
    lift (X.C.cell E) ≤ a.G.fg_adjoin_and_is_transcendence_basis {d | ∃ ω ∈ E ∩ P.BoundedProductRing, ∀ β, |P.y ω β - bounded_complexity_of_uniform_implication p j D d β| ≤ 2}
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - bounded_complexity_of_uniform_implication p j D d β) →
    (a.G.fg_adjoin_and_is_transcendence_basis {d}).transform_submodule (complex_coordinate_components a.T (PolynomialElimination_2.integer_witt_lift p (preserves_product_and_polynomial p) z)) ≤ lift (X.Y z (exists_bounded_eliminant_of_invariant_family T) 0 c)
end Geometry

end Ari_102.Pri_101.prime_power_bound_condition
