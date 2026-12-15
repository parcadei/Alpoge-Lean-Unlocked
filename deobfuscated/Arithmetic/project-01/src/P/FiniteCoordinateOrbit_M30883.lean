import P.LaurentExponentData_M34725
import P.MeasureEstimateOfContinuousGraph_M74162
import P.SignedLevelSetRealization_M03103

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1
open AbelianSetting_1 CategoryTheory AlgebraicGeometry MonObj Module Matrix
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100)

def FiniteCoordinateOrbit {K : Ground_1} (χ : compatible_group_actions K → compatible_residues) : Prop :=
  ∀ s (N : ℕ+) (ζ : Algebraic_1), ζ ^ (N : ℕ) = 1 → s ζ = ζ ^ ((χ s).1 N).val
abbrev compatible_differential_systems {K : Ground_1} {A B : AbelianVariety_1 K} {g g' : ℕ} (Φ : DifferentialGeneratingSystem A g) (Φ' : DifferentialGeneratingSystem B g') : Prop :=
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)

def polynomial_method_condition : Prop := RelationTerm fun {K} _ A _ => ∀ e g (Φ : DifferentialGeneratingSystem A g) X Y, Real e Φ → (X + 1) ^ (4 * g ^ 2 + 1) ≤ Y →
  (∀ (B : AbelianVariety_1 K) (Φ' : DifferentialGeneratingSystem B B.relative_dimension_eq_one), B.relative_dimension_eq_one = A.relative_dimension_eq_one → Real e Φ' → OrderedFamilyIso Φ.L Φ'.L ⊤ X) → LaurentExponentData Y A
def abelian_variety_condition_1 : Prop := RelationTerm fun A B => ∀ g g' (Φ : DifferentialGeneratingSystem A g) (Φ' : DifferentialGeneratingSystem B g') X, compatible_differential_systems Φ Φ' →
  (compatible_differential_systems Φ' Φ → compatible_differential_systems Φ Φ → modular_divisibility_data_condition Φ.L Φ'.L X → vanishing_relation_or_matrix_point_bound X A B) ∧ (torsion_map_lifting X A B → congruent_mod_valuation X A B)
def arithmetic_variety_condition_1 : Prop := modular_matrix_condition_10 → modular_rank_condition_3 → torsion_bound_property → number_field_geometry_condition_1
def abelian_variety_height_condition : Prop := ∀ (K : Ground_1) [NumberField K], ∃ χ, FiniteCoordinateOrbit χ ∧
  ∀ (A : AbelianVariety_1 K) e g (Φ : DifferentialGeneratingSystem A g), Real e Φ → GeneratedDegreeBound χ Φ.L
def exists_period_pairing_of_finite_orbit : Prop := RelationTerm fun {K} _ A _ => ∀ e g (Φ : DifferentialGeneratingSystem A g) χ E (u : _ →+ Additive (A.FieldValuedPoint (e.comp (algebraMap K _)))),
  Real e Φ → FiniteCoordinateOrbit χ → PositiveTraceInvolution χ Φ.L E → AbelianExponentialMap u → ∃ P, Dua_100 u.ker P Φ.L.j ∧ is_period_pairing u P E
def intermediate_field_valuation_bound_7 : Prop := RelationTerm fun {K} _ A _ => ∀ e g (Φ : DifferentialGeneratingSystem A g) Δ, Real e Φ → subgroup_domain_condition_1 Φ.L Δ → ∃ k : Equ_100, FiniteDimensional ℚ k ∧
  finrank ℚ k ≤ finrank ℚ K * Δ.index ∧ ∀ s : compatible_group_actions K, (∀ x, e x ∈ k → s x = x) → s ∈ Δ
def abelian_variety_degree_condition : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* Algebraic_1) (G : matrix_entry_transform F) (t : WeightedColumnData α (TorusCoordinateRealization i G))
  U, UniversalFiniteLift t → Dual t t U → has_ring_endomorphism_presentation G ℤ → ∀ a ∈ U, ∃ k : ℤ, a = k • 1
def abelian_variety_embedding_condition : Prop := RelationTerm fun A _ => ∀ g (Φ : DifferentialGeneratingSystem A g) M X, g = 1 → 0 < M → M ≤ X → Sig_100 Φ.L M → PairedCoordinateIndices Φ.L X → arithmetic_model_condition X A
def abelian_variety_uniformity_condition : Prop := ∀ R X m, PolynomialMatrix_4.ContainsSpecialLinear_1 R → (∀ n ≤ R, (X + 1) ^ (n ^ 2 + 1) ≤ exists_uniform_valuation_bound_of_is_algebraic 1 R X) ∧ X * X ^ 4 ≤ exists_uniform_valuation_bound_of_is_algebraic 1 R X ∧
  PolynomialMatrix_4.E 1 R * X * X ≤ exists_uniform_valuation_bound_of_is_algebraic 2 R X ∧ PolynomialMatrix_4.E 1 R * X ≤ exists_uniform_valuation_bound_of_is_algebraic 2 R X ∧
    exists_uniform_valuation_bound_of_is_algebraic 60 R ((PolynomialMatrix_4.E 1 R * X * (X * m)) ^ 2) ≤ (PolynomialMatrix_4.E 1 R * X * X * m + 2) ^ PolynomialMatrix_4.E 61 R

end TorsionPoints_1
