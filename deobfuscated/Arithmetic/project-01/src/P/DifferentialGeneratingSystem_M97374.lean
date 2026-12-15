import P.ArithmeticAction_M21270
import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1
open AbelianSetting_1 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open SiegelGeometry (power_series_order_ideal)
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100)
open Fintype (card)

abbrev matrix_entry_transform (F : Type) [Field F] := Grp (CategoryTheory.Over (Spec (.of F)))
abbrev TorusCoordinateRealization {F : Type} [Field F] (i : F →+* Algebraic_1) (G : matrix_entry_transform F) : Type := CategoryTheory.Over.mk (specMap_1 i) ⟶ G.X
abbrev WeightedColumnData (α C : Type) [Group C] : Type := ∀ n : ℕ+, Multiplicative (α → ZMod n) →* C
abbrev compatible_group_actions (K : Ground_1) : Type := Algebraic_1 ≃ₐ[K] Algebraic_1
def UniversalFiniteLift {α C : Type} [Group C] (t : WeightedColumnData α C) : Prop :=
  ∀ n, Function.Injective (t n) ∧ ∀ P, P ∈ (t n).range ↔ P ^ (n : ℕ) = 1

section
variable {F α κ : Type} [Field F] {i : F →+* Algebraic_1} {G H : matrix_entry_transform F} [Fintype α] [DecidableEq α] [Fintype κ]
  (t : WeightedColumnData α (TorusCoordinateRealization i G)) (t' : WeightedColumnData κ (TorusCoordinateRealization i H))
def InvolutionPreservingRepresentation (f : G ⟶ H) (a : Matrix κ α ℤ) : Prop :=
  ∀ n p, t n (ofAdd p) ≫ f.hom.hom = t' n (ofAdd (local_parameter (ZMod n) a *ᵥ p))
structure Dual (U : AddSubgroup (Matrix κ α ℤ)) : Prop where
  mat : ∀ f, ∃ a ∈ U, InvolutionPreservingRepresentation t t' f a ∧ ∀ δ, point_set_degree_condition a δ → ∀ P ∈ kernel i f, P ^ δ = 1
  mor : ∀ a ∈ U, ∃ f, InvolutionPreservingRepresentation t t' f a
  ext : ∀ f f' a, InvolutionPreservingRepresentation t t' f a → InvolutionPreservingRepresentation t t' f' a → f = f'
  add : ∀ f f' : G ⟶ H, ∃ f'' : G ⟶ H, f''.hom.hom = f.hom.hom * f'.hom.hom
end

variable {K : Ground_1}
structure DifferentialGeneratingSystem (A : AbelianVariety_1 K) (g : ℕ) where
  L : DerivationEmbeddingInvariance (compatible_group_actions K) (power_series_order_ideal g)
  t : WeightedColumnData (power_series_order_ideal g) (TranslatedThresholdFamily A)
  exists_intertwining_endomorphism : UniversalFiniteLift t
  law : ∀ s n p, arithmeticAction_1 s (t n (ofAdd p)) = t n (ofAdd (pow_100 n (L.ρ s) *ᵥ p))
variable {A : AbelianVariety_1 K} {g : ℕ}
def torus_realization_condition (u : TranslatedThresholdFamily A ≃* TorusCoordinateRealization (RingHom.id _) (disjoint_average_norm_dist_bounds A)) : Prop := ∀ P, (u P).left ≫ Limits.pullback.fst _ _ = P.left
def DifferentialGeneratingSystem.up (Φ : DifferentialGeneratingSystem A g) (u : TranslatedThresholdFamily A ≃* TorusCoordinateRealization (RingHom.id _) (disjoint_average_norm_dist_bounds A)) : WeightedColumnData (power_series_order_ideal g) (TorusCoordinateRealization (RingHom.id _) (disjoint_average_norm_dist_bounds A)) :=
  fun n => u.toMonoidHom.comp (Φ.t n)
def BasedComparisonFamily (e : Algebraic_1 →+* ℂ) {k : Equ_100} (r : ThetaLevelHypotheses k →* compatible_group_actions K) : Prop := ∀ σ x, e (r σ x) = σ.1 (e x)
def RelationTerm (P : ∀ {K : Ground_1} [NumberField K], AbelianVariety_1 K → AbelianVariety_1 K → Prop) : Prop :=
  ∀ (K : Ground_1) [NumberField K] (A B : AbelianVariety_1 K), P A B

def SubobjectUltraproduct : Prop := RelationTerm fun A _ => ∃ u, torus_realization_condition (A := A) u
def analytic_map_differential_bound : Prop := ∀ (K : Ground_1) (e : Algebraic_1 →+* ℂ) (k : Equ_100), (∀ x : K, e x ∈ k) → ∃ r : ThetaLevelHypotheses k →* compatible_group_actions K, BasedComparisonFamily e r
def arithmetic_geometry_condition_9 : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* Algebraic_1) (G : matrix_entry_transform F) (t : WeightedColumnData α (TorusCoordinateRealization i G))
  U (v : GL α ℤ) (O : Subring (Matrix α α ℤ)), UniversalFiniteLift t → Dual t t U → (∀ a, a ∈ O ↔ v.1 * a * v⁻¹.1 ∈ U) → has_ring_endomorphism_presentation G O
def arithmetic_model_condition_2 : Prop := ∀ (F α κ : Type) [Field F] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] (i : F →+* Algebraic_1)
  (G H : matrix_entry_transform F) (t : WeightedColumnData α (TorusCoordinateRealization i G)) (t' : WeightedColumnData κ (TorusCoordinateRealization i H)) U X Y, UniversalFiniteLift t → UniversalFiniteLift t' → Dual t t' U → X ^ card α ≤ Y →
    ((∃ a ∈ U, ∃ δ, point_set_degree_condition a δ) → ∃ a ∈ U, ∃ δ ≤ X, point_set_degree_condition a δ) → SquareCornerBounds i G H Y
def number_field_geometry_property : Prop := RelationTerm fun A B => ∀ g g' (Φ : DifferentialGeneratingSystem A g) (Φ' : DifferentialGeneratingSystem B g') X,
  (Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤) → complex_polynomial_family_condition Φ.L Φ'.L X → torsion_map_lifting X A B) ∧
    (Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → labelled_configuration_relation Φ.L X → marked_label_condition X A)
def arithmetic_geometry_hypothesis_1 : Prop := RelationTerm fun A _ => ∀ g (Φ : DifferentialGeneratingSystem A g) X,
  Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → Sub Φ.L X → coefficient_degree_condition Φ.L X → torsion_finiteness_condition X A
def arithmetic_scheme_condition_3 : Prop := RelationTerm fun {K} _ A _ => ∀ e g (Φ : DifferentialGeneratingSystem A g) (k : Equ_100) (r : ThetaLevelHypotheses k →* compatible_group_actions K) c X Y, BasedComparisonFamily e r → theta_endomorphism_condition c →
  X ^ card (power_series_order_ideal g) ≤ Y → Gal_100 (Φ.L.exi_108 r) c X → torsion_conjecture_1 Y A
def has_rational_point_1 : Prop := RelationTerm fun A _ => ∀ (_ : DifferentialGeneratingSystem A A.relative_dimension_eq_one) X, torsion_conjecture_1 X A → uniform_torsion_bound X A

end TorsionPoints_1
