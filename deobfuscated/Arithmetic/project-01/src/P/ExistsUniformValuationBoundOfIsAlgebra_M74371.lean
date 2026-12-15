import P.ScaledBallMeanLeIntegral_M16593
import P.ExistsRingMapsWithNilpotentImages_M58304
import P.ReducedPeriodMatrixHeightBounds_M70019
import P.FiniteMatrixCondition_M19929

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1
open Matrix
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system GaloisLevelCompatibility DifferentialHeightData)
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100)
open PolynomialMatrix_4 (ContainsSpecialLinear_1)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def compatible_residues : Subring (∀ N : ℕ+, ZMod N) := ⨅ (N : ℕ+) (N' : ℕ+) (h : (N : ℕ) ∣ N'),
  RingHom.eqLocus ((ZMod.castHom h (ZMod N)).comp (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N'))
    (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
def exists_uniform_valuation_bound_of_is_algebraic (k R X : ℕ) : ℕ := (X + 2) ^ PolynomialMatrix_4.E k R

section
variable {ι κ : Type}
abbrev local_parameter (R : Type) [Ring R] (a : Matrix κ ι ℤ) : Matrix κ ι R := a.map (Int.cast : ℤ → R)
def pow_100 (n : ℕ+) (u : Matrix κ ι compatible_residues) : Matrix κ ι (ZMod n) := u.map fun x => x.1 n
variable {R : Type} [Ring R]
theorem local_parameter_add (a b : Matrix κ ι ℤ) : local_parameter R (a + b) = local_parameter R a + local_parameter R b := by ext; simp
theorem local_parameter_neg (a : Matrix κ ι ℤ) : local_parameter R (-a) = -local_parameter R a := by ext; simp
theorem local_parameter_mul {μ : Type} [Fintype ι] (a : Matrix κ ι ℤ) (b : Matrix ι μ ℤ) : local_parameter R (a * b) = local_parameter R a * local_parameter R b := by
  ext; simp [mul_apply]
end

structure DerivationEmbeddingInvariance (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] where
  j : Matrix ι ι ℝ
  ρ : Γ →* Matrix ι ι compatible_residues

variable {Γ Γ' ι κ : Type} [Group Γ] [Group Γ'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (L : DerivationEmbeddingInvariance Γ ι) (L' : DerivationEmbeddingInvariance Γ κ)

def DerivationEmbeddingInvariance.pol_100 : DerivationEmbeddingInvariance Γ (ι ⊕ κ) := ⟨fromBlocks L.j 0 0 L'.j, ⟨⟨fun s => fromBlocks (L.ρ s) 0 0 (L'.ρ s), by
  simp only [map_one, fromBlocks_one]⟩, fun s t => by simp [fromBlocks_multiply]⟩⟩
def DerivationEmbeddingInvariance.pow (μ : Type) [Fintype μ] [DecidableEq μ] : DerivationEmbeddingInvariance Γ (ι × μ) := ⟨blockDiagonal fun _ => L.j,
  ⟨⟨fun s => blockDiagonal fun _ => L.ρ s, by simp only [map_one]; exact blockDiagonal_one⟩, fun s t => by
    simp only [map_mul]; exact blockDiagonal_mul _ _⟩⟩
def DerivationEmbeddingInvariance.exi_108 (r : Γ' →* Γ) : DerivationEmbeddingInvariance Γ' ι := ⟨L.j, L.ρ.comp r⟩
def DerivationEmbeddingInvariance.disjoint_average_norm_dist_bounds (c : Γ →* Γ) : DerivationEmbeddingInvariance Γ ι := ⟨-L.j, L.ρ.comp c⟩
def DerivationEmbeddingInvariance.theta_relations_of_matrix (j : Matrix ι ι ℝ) : DerivationEmbeddingInvariance Unit ι := ⟨j, 1⟩

def Hom (Δ : Subgroup Γ) : AddSubgroup (Matrix κ ι ℤ) where
  carrier := {a | local_parameter ℝ a * L.j = L'.j * local_parameter ℝ a ∧ ∀ s ∈ Δ, local_parameter compatible_residues a * L.ρ s = L'.ρ s * local_parameter compatible_residues a}
  zero_mem' := by simp [local_parameter]
  add_mem' h k := ⟨by rw [local_parameter_add, Matrix.add_mul, Matrix.mul_add, h.1, k.1], fun s m => by
    rw [local_parameter_add, Matrix.add_mul, Matrix.mul_add, h.2 s m, k.2 s m]⟩
  neg_mem' h := ⟨by rw [local_parameter_neg, Matrix.neg_mul, Matrix.mul_neg, h.1], fun s m => by
    rw [local_parameter_neg, Matrix.neg_mul, Matrix.mul_neg, h.2 s m]⟩

def point_set_degree_condition (a : Matrix κ ι ℤ) (δ : ℕ) : Prop := 0 < δ ∧ ∃ a' : Matrix ι κ ℤ, a' * a = δ • 1
def bounded_trace_orthogonal_approximation : Prop := Fintype.card ι = Fintype.card κ ∧ ∃ T ∈ Hom L L' ⊤, ∃ δ, point_set_degree_condition T δ
def PositiveTraceInvolution (χ : Γ → compatible_residues) (L : DerivationEmbeddingInvariance Γ ι) (E : Matrix ι ι ℤ) : Prop :=
  L.j * L.j = -1 ∧ is_compatible_complex_structure L.j E ∧ ∀ s, (L.ρ s)ᵀ * local_parameter compatible_residues E * L.ρ s = χ s • local_parameter compatible_residues E
def GeneratedDegreeBound (χ : Γ → compatible_residues) (L : DerivationEmbeddingInvariance Γ ι) : Prop := ∃ E, PositiveTraceInvolution χ L E
def lie_subspace_compatible : Prop := ∀ s, ∀ a ∈ Hom L L' ⊥, ∃ a' ∈ Hom L L' ⊥, L'.ρ s * local_parameter compatible_residues a = local_parameter compatible_residues a' * L.ρ s
def Proj (U : AddSubgroup (Matrix ι ι ℤ)) (N : ℕ) : Prop := 0 < N ∧ ∀ x, ∃ y ∈ U, ∀ z ∈ U, ((N • x - y) * z).trace = 0
def Full_1 (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ L₁ : DerivationEmbeddingInvariance Γ ι, bounded_trace_orthogonal_approximation L₁ L → ∃ N ≤ X, Proj (Hom L₁ L₁ Δ) N
def SplitLieQuotient (Q : Matrix ι ι ℝ) (U : AddSubgroup (Matrix ι ι ℤ)) : Prop :=
  ∀ a ∈ U, ∃ (m : ℕ) (b : _), 0 < m ∧ b ∈ U ∧ Q * local_parameter ℝ b = m • ((local_parameter ℝ a)ᵀ * Q)
def IsSaturated_1 (U : AddSubgroup (Matrix κ ι ℤ)) : Prop := ∀ (m : ℕ) a, 0 < m → m • a ∈ U → a ∈ U
def Stab (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) : Prop := ∀ s, ∀ p ∈ H, pow_100 n (L.ρ s) *ᵥ p ∈ H
def preserves_product_and_polynomial (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) (x : Matrix ι ι ℤ) : Prop := ∀ m : ι → ℤ,
  (fun i => (m i : ZMod n)) ∈ H → ∃ m' : ι → ℤ, (fun i => (m' i : ZMod n)) ∈ H ∧ x *ᵥ m = (n : ℕ) • m'
def normalized_place_data (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, 0 < N ∧ N ≤ X ∧ ∀ x, preserves_product_and_polynomial n H x →
  ∃ y ∈ Hom L L Δ, preserves_product_and_polynomial n H y ∧ ∀ z ∈ Hom L L Δ, ((N • x - y) * z).trace = 0

def valuation_neighborhood_condition (Δ : Subgroup Γ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (R : Subring (Matrix ι ι ℤ)), Order X R ∧ IsSaturated_1 R.toAddSubgroup ∧
  ∀ a, a ∈ R ↔ γ.1 * a * γ⁻¹.1 ∈ Hom L L Δ
def ExtendedDifferentialHypotheses (j : Matrix ι ι ℝ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (j₁ : Matrix ι ι ℝ) (E : Matrix ι ι ℤ),
  local_parameter ℝ γ.1 * j₁ = j * local_parameter ℝ γ.1 ∧ is_compatible_complex_structure j₁ E ∧ ApproximateRootTranslations X (congruence_orbit_bound j₁, E)
def OrderedFamilyIso (Δ : Subgroup Γ) (X : ℕ) : Prop := (∃ a ∈ Hom L L' Δ, ∃ δ, point_set_degree_condition a δ) → ∃ a ∈ Hom L L' Δ, ∃ δ ≤ X, point_set_degree_condition a δ
def complex_polynomial_family_condition (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ (n : ℕ+) (φ : Matrix κ ι (ZMod n)),
  (∀ s, φ * pow_100 n (L.ρ s) = pow_100 n (L'.ρ s) * φ) → ∃ a ∈ Hom L L' ⊤, local_parameter (ZMod n) a = N • φ
def Sub (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, ∃ u ∈ Hom L L ⊤, 0 < N ∧ N ≤ X ∧ (∀ p, local_parameter (ZMod n) u *ᵥ p ∈ H) ∧
  ∀ p ∈ H, ∃ q, local_parameter (ZMod n) u *ᵥ q = N • p
def coefficient_degree_condition (X : ℕ) : Prop := ∀ n H, Stab L n H → (n : ℕ).Prime → X < n → ∃ u ∈ Hom L L ⊤,
  (∀ p, local_parameter (ZMod n) u *ᵥ p ∈ H) ∧ ∀ p ∈ H, local_parameter (ZMod n) u *ᵥ p = p
def labelled_configuration_relation (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : Matrix ι ι (ZMod n),
  (∀ u ∈ Hom L L ⊤, φ * local_parameter (ZMod n) u = local_parameter (ZMod n) u * φ) → ∃ l : List Γ, N • φ = (l.map fun s => pow_100 n (L.ρ s)).sum
def Gal_100 (c : Γ →* Γ) (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ p : ι → ZMod n,
  (∀ s, pow_100 n (L.ρ (c s)) *ᵥ p = pow_100 n (L.ρ s) *ᵥ p) → N • p = 0

def ThetaLevelHypotheses (k : Equ_100) : Subgroup (RingAut ℂ) := fixingSubgroup (RingAut ℂ) (k : Set ℂ)
def witt_lift_automorphism_compatible {h : ℕ} (σ : ℂ ≃+* ℂ) (τ : WittCoordinateLift h) (u : upper_half_plane_relation h compatible_residues) : Prop :=
  ∃ u', GaloisLevelCompatibility σ τ τ u' ∧ ∀ N : ℕ+, pow_100 N u = local_parameter (ZMod N) (u' N)
def CompatibleLevelCorrespondences (k : Equ_100) (L : DerivationEmbeddingInvariance (ThetaLevelHypotheses k) ι) : Prop := ∃ (h : ℕ) (τ : WittCoordinateLift h) (E : Matrix ι ι ℚ) (φ : Fin 8 → Matrix ι (power_series_order_ideal h) ℤ),
  h = 4 * Fintype.card ι ∧ τ ∈ exi_130 h ∧ Eᵀ = -E ∧ ∑ i, (local_parameter ℚ (φ i))ᵀ * E * local_parameter ℚ (φ i) = J (Fin h) ℚ ∧
    (∀ i, local_parameter ℝ (φ i) * -complex_of_rooted_direction_system τ = L.j * local_parameter ℝ (φ i)) ∧
    ∀ σ : ThetaLevelHypotheses k, ∃ u, witt_lift_automorphism_compatible σ.1 τ u ∧ ∀ i, local_parameter compatible_residues (φ i) * u = L.ρ σ * local_parameter compatible_residues (φ i)
def padic_presentation_condition {h : ℕ} (j : Matrix ι ι ℝ) (τ : WittCoordinateLift h) : Prop := ∃ (a : Matrix (power_series_order_ideal h) ι ℤ) (b : Matrix ι (power_series_order_ideal h) ℤ),
  b * a = 1 ∧ local_parameter ℝ a * j = -complex_of_rooted_direction_system τ * local_parameter ℝ a ∧ local_parameter ℝ b * -complex_of_rooted_direction_system τ = j * local_parameter ℝ b
def Over {h : ℕ} (k : Equ_100) (τ : WittCoordinateLift h) : Prop := τ ∈ exi_130 h ∧
  ∀ σ, SiegelGeometry.finite_place_chordal_distance_properties.bou_100 k σ → ∃ (τ' : WittCoordinateLift h) (u : _) (γ : SiegelGeometry.GermExpressionBound h), GaloisLevelCompatibility σ τ τ' u ∧ SiegelGeometry.arithmeticAction_1 γ.1 τ' = τ
def Core {h : ℕ} (τ : WittCoordinateLift h) (X : ℕ) : Prop := SiegelGeometry.Med_100 (1 / SiegelGeometry.N.dist_le_of_rare_residue_error h) τ ∧ MatrixSubmoduleGeometry.projective_point_field_condition (SiegelGeometry.finite_place_chordal_distance_properties.optional_place_transition (SiegelGeometry.subobject_of_weighted_submodule τ)) X
def theta_endomorphism_condition {k : Equ_100} (c : ThetaLevelHypotheses k →* ThetaLevelHypotheses k) : Prop := ∀ σ z, (c σ).1 z = starRingEnd ℂ (σ.1 (starRingEnd ℂ z))
def Sc (h R : ℕ) : Prop := ContainsSpecialLinear_1 R ∧ ∀ h' ≤ h, PolynomialMatrix_4.exists_integral_lift_of_integer (PolynomialMatrix_4.norm_kronecker_eq_mul h') ≤ R ∧ SiegelGeometry.N.dist_le_of_rare_residue_error h' ≤ R ∧ 4 * h' ≤ R

structure Num_100 (k : Equ_100) (r : ThetaLevelHypotheses k →* Γ) (χ : Γ → compatible_residues) (L : DerivationEmbeddingInvariance Γ ι) : Prop where
  cont_diff_and_polynomial_of_linear_generators : GeneratedDegreeBound χ L
  exists_spanning_field_generators : lie_subspace_compatible L L
  compatible_correspondences_of_level : CompatibleLevelCorrespondences k (L.exi_108 r)
structure EquivariantLevelComparison {k : Equ_100} (r : ThetaLevelHypotheses k →* Γ) (c : ThetaLevelHypotheses k →* ThetaLevelHypotheses k) (X : ℕ) : Prop where
  ord : ∀ Δ, valuation_neighborhood_condition L Δ X
  con_105 : ExtendedDifferentialHypotheses L.j X
  iso : ∀ Δ, OrderedFamilyIso L L' Δ X
  canonical_height_bound_1 : complex_polynomial_family_condition L L' X
  sub : Sub L X
  linear_dependence_of_minpoly_degree_bound : coefficient_degree_condition L X
  prime_degree_bounds_map_cast_int_matrix : labelled_configuration_relation L X
  tor : Gal_100 (L.exi_108 r) c X

def One (P : ∀ {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι], DerivationEmbeddingInvariance Γ ι → Prop) : Prop :=
  ∀ (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] (L : DerivationEmbeddingInvariance Γ ι), P L
def LieFactorIsomorphism (P : ∀ {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ],
    DerivationEmbeddingInvariance Γ ι → DerivationEmbeddingInvariance Γ κ → Prop) : Prop :=
  ∀ (Γ ι κ : Type) [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : DerivationEmbeddingInvariance Γ ι) (L' : DerivationEmbeddingInvariance Γ κ), P L L'

end TorsionPoints_1
