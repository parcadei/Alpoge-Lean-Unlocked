import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1
open Matrix Module
open SiegelGeometry (WittCoordinateLift DifferentialHeightData)
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100)
open PolynomialMatrix_4 (ContainsSpecialLinear_1)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : DerivationEmbeddingInvariance Γ ι) (L' : DerivationEmbeddingInvariance Γ κ)
def modular_divisibility_data_condition (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ a ∈ Hom L L' ⊤, point_set_degree_condition a 1 → ∃ a' ∈ Hom L' L ⊤, a' * a = N • 1
def subgroup_domain_condition_1 (Δ : Subgroup Γ) : Prop := ∃ n, ∀ s, pow_100 n (L.ρ s) = 1 → s ∈ Δ
def polynomial_direction_condition_1 (c D : ℕ) : Prop := ∀ Δ, subgroup_domain_condition_1 L Δ → ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ (D * Δ.index + 2) ^ c ∧
  ∀ φ : Matrix ι ι (ZMod n), ∃ l : List Δ, N • φ = (l.map fun s => pow_100 n (L.ρ s)).sum
def Sig_100 (M : ℕ) : Prop := ∀ (n : ℕ+) (a : Matrix ι ι (ZMod n)), a.det = 1 → (∃ Y : Matrix ι ι (ZMod n), a = 1 + M • Y) →
  ∃ s ∈ commutator Γ, pow_100 n (L.ρ s) = a
def totient_le_mul_card_det_range (D : ℕ) : Prop := ∀ n : ℕ+, (n : ℕ).totient ≤ D * Nat.card (Set.range fun s => (pow_100 n (L.ρ s)).det)
def PairedCoordinateIndices (X : ℕ) : Prop := ∀ n : ℕ+, Nat.card (GL ι (ZMod n)) ≤ X * Nat.card (Set.range fun s => pow_100 n (L.ρ s))
end

def modular_matrix_condition_9 : Prop := LieFactorIsomorphism fun L L' => ∀ χ N, GeneratedDegreeBound χ L → Proj (Hom (L.pol_100 L') (L.pol_100 L') ⊤) N → modular_divisibility_data_condition L L' N
def bounded_signed_level_realization : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (a : Matrix κ ι ℤ),
  (∀ (n : ℕ+) p, local_parameter (ZMod n) a *ᵥ p = 0 → p = 0) → point_set_degree_condition a 1
def modular_matrix_condition_10 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (j j' : Matrix ι ι ℝ) E, j * j = -1 → j' * j' = -1 →
  is_compatible_complex_structure j E → is_compatible_complex_structure j' E → congruence_orbit_bound j = congruence_orbit_bound j' → IsLieAbelian (congruence_orbit_bound j) → j = j'
def modular_rank_condition_3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P P' : Matrix (Fin g) ι ℂ) j j', Dua_100 Λ P j →
  Dua_100 Λ P' j' → j * j = -1 ∧ (IsLieAbelian (congruence_orbit_bound j) → IsLieAbelian (congruence_orbit_bound j'))
def residue_matrix_condition_10 : Prop := One fun {Γ ι} _ _ _ L => ∀ χ E, PositiveTraceInvolution χ L E → ∃ (L' : DerivationEmbeddingInvariance Γ ι) (E' : _) (t : ℕ), L'.j = -L.jᵀ ∧
  (∀ s, (L.ρ s)ᵀ * L'.ρ s = χ s • 1) ∧ PositiveTraceInvolution χ L' E' ∧ E ∈ Hom L L' ⊤ ∧ E' ∈ Hom L' L ⊤ ∧ 0 < t ∧ -E' * E = t • 1 ∧
    L'.jᵀ * local_parameter ℝ E' = (t : ℝ) • (L.jᵀ * local_parameter ℝ E)⁻¹
def signed_level_modular_matrix_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q b c : Matrix ι ι ℝ), Q.PosDef → (Q * b).PosDef →
  (Q * c).IsSymm → (∀ k : ℕ, (c * c ^ k).trace = (b * c ^ k).trace) → (Q * c).PosDef
def modular_matrix_hypothesis_1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (U : AddSubgroup (Matrix ι ι ℤ)) (x : Matrix ι ι ℤ),
  ContainsSpecialLinear_1 R → card ι ≤ R → projective_point_field_condition X (U : Set (Matrix ι ι ℤ)) → (∀ y ∈ U, (∀ z ∈ U, (y * z).trace = 0) → y = 0) →
    (∀ i j, |x i j| ≤ X) → ∃ N : ℕ, ∃ y ∈ U, 0 < N ∧ (∀ i j, |y i j| ≤ exists_uniform_valuation_bound_of_is_algebraic 1 R X) ∧ ∀ z ∈ U, ((N • x - y) * z).trace = 0
def modular_matrix_bound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : WittCoordinateLift h) (j : Matrix ι ι ℝ) E w, Sc h R → padic_presentation_condition j τ →
  Core τ X → is_compatible_complex_structure j E → DifferentialHeightData (1 / (card ι + 1).factorial) (jᵀ * local_parameter ℝ E) w →
    ∃ E₀, is_compatible_complex_structure j E₀ ∧ ∀ a b, |E₀ a b| ≤ exists_uniform_valuation_bound_of_is_algebraic 24 R X
def modular_matrix_property_1 : Prop := One fun L => ∀ h R X (τ : WittCoordinateLift h) χ, Sc h R → padic_presentation_condition L.j τ → Core τ X → GeneratedDegreeBound χ L → Full_1 (L.pol_100 L) ⊤ X →
  ∃ E, PositiveTraceInvolution χ L E ∧ E.det ≤ exists_uniform_valuation_bound_of_is_algebraic 30 R X
def modular_matrix_condition_4 : Prop := ∀ (k : Equ_100) (ι : Type) [Fintype ι] [DecidableEq ι] (L : DerivationEmbeddingInvariance (ThetaLevelHypotheses k) ι), card ι = 2 →
  FiniteDimensional ℚ k → CompatibleLevelCorrespondences k L → totient_le_mul_card_det_range L (finrank ℚ k)
def paired_indices_of_signed_level_realization : Prop := One fun {_ ι} _ _ _ L => ∀ M D, card ι = 2 → 0 < M → Sig_100 L M → totient_le_mul_card_det_range L D → PairedCoordinateIndices L (D * M ^ 4)
def exists_bounded_signed_level_realization : Prop := One fun {_ ι} _ _ _ L => ∀ R k D, card ι = 2 → ContainsSpecialLinear_1 R → polynomial_direction_condition_1 L (PolynomialMatrix_4.E k R) D →
  ∃ M, 0 < M ∧ M ≤ exists_uniform_valuation_bound_of_is_algebraic (k + 5) R D ∧ Sig_100 L M

end TorsionPoints_1
