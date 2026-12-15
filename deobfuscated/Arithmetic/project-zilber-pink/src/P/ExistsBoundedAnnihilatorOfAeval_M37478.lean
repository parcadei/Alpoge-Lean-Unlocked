import P.ArithmeticAction_M57602
import P.ExistsIntermediateFieldWithIndepGenera_M07519

set_option autoImplicit false
noncomputable section
namespace finite_scale_index
open Matrix Complex MvPolynomial
open SiegelGeometry (HomogeneousEliminationData ThresholdIndexedPath complex_family_growth exists_uniform_residue_bound ex)

abbrev complex_coordinate_condition (n : ℕ) (R : Type) := Fin n → R
abbrev transform_compatible (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev RootCorootAxioms (n : ℕ) := Submodule ℚ (complex_coordinate_condition n ℚ)
abbrev matrix_transformation_group (n : ℕ) := GL (Fin n) ℤ
structure IsHypersurfacePresentation where
  n : ℕ
  L : IntegralLieBracket n
  y₀ : complex_coordinate_condition n ℝ
  mem : y₀ ∈ homogeneous_system_of_integral_extension L
section
variable {n n' : ℕ}
def cartier_operator_of_perfect_field (x : complex_coordinate_condition n ℚ) : complex_coordinate_condition n ℝ := fun i => x i
def prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (x : complex_coordinate_condition n ℤ) : complex_coordinate_condition n ℚ := fun i => x i
def block_mem_lie_algebra_iff (y : complex_coordinate_condition n ℝ) : complex_coordinate_condition n ℂ := fun i => y i
def derivation_residue_set (U : RootCorootAxioms n) : Submodule ℝ (complex_coordinate_condition n ℝ) := Submodule.span ℝ (cartier_operator_of_perfect_field '' (U : Set (complex_coordinate_condition n ℚ)))
def ConjugatePeriodLattice (N : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
def mem_of_iterate_smul_relation (Γ : Subgroup (matrix_transformation_group n)) (S : Set (complex_coordinate_condition n ℝ)) : Set (complex_coordinate_condition n ℝ) := {y | ∃ γ ∈ Γ, ∃ y' ∈ S, y = arithmeticAction_1 γ y'}
def ScaledFiltrationCompatibility (u₁ : ℕ → transform_compatible n ℤ) (finite_index_system_data : ℕ → transform_compatible n' ℤ) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (finite_index_system_data N * A) (B * u₁ N)
def FinitePrefixPermutation (u : ℕ → transform_compatible n ℤ) (U U' : RootCorootAxioms n) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → ∃ b, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∈ U' ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i
end

namespace IsHypersurfacePresentation
variable (D : IsHypersurfacePresentation)
abbrev X : Set (complex_coordinate_condition D.n ℝ) := prime_quotient_substitution_relations D.L D.y₀
def Sub (U : RootCorootAxioms D.n) : Prop := ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ U
def lie_subspace_compatible (U : RootCorootAxioms D.n) (y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x ∈ derivation_residue_set U
def SmallRangeSequence (U : RootCorootAxioms D.n) (y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ y ∈ derivation_residue_set U
def analytic_sequence_of_auxiliary_hypotheses (U : RootCorootAxioms D.n) (y : complex_coordinate_condition D.n ℝ) : Set (complex_coordinate_condition D.n ℝ) := {y' ∈ D.X | y' - y ∈ derivation_residue_set U}
def pp (y : complex_coordinate_condition D.n ℝ) : Submodule ℝ (complex_coordinate_condition D.n ℝ) := LinearMap.range (ad D.L ℝ y).mulVecLin
def dyadic_quadratic_valuation_bound (U : RootCorootAxioms D.n) (y : complex_coordinate_condition D.n ℝ) : ℕ := Module.finrank ℝ ↥(derivation_residue_set U ⊓ D.pp y) / 2
def ultrafilter_bounded (U : RootCorootAxioms D.n) (y : complex_coordinate_condition D.n ℝ) : Prop := D.lie_subspace_compatible U y ∧ ∀ U', D.Sub U' → derivation_residue_set U ⊓ D.pp y ≤ derivation_residue_set U' → U ≤ U'
def subobject_of_weighted_submodule (y : complex_coordinate_condition D.n ℝ) : RootCorootAxioms D.n := sInf {U | D.Sub U ∧ y ∈ derivation_residue_set U}
def sd (y : complex_coordinate_condition D.n ℝ) : ℕ := D.dyadic_quadratic_valuation_bound (D.subobject_of_weighted_submodule y) y
def subalgebra_compatibility (U : RootCorootAxioms D.n) (N : ℕ) : Prop := 0 < N ∧ ∀ a, ∃ b, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0
def norm_kronecker_eq_mul (M : ℕ) : Subgroup (matrix_transformation_group D.n) := Subgroup.closure {γ | real_matrix_condition D.L D.y₀ γ ∧ ConjugatePeriodLattice M γ.1 1}
def exists_exponential_summability (y : complex_coordinate_condition D.n ℝ) : transform_compatible D.n ℝ := -(scaled_mul_mem_filtration D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))
def complex_structure_intertwine (y : complex_coordinate_condition D.n ℝ) : transform_compatible D.n ℂ := ad D.L ℂ (block_mem_lie_algebra_iff y)
def pm (y : complex_coordinate_condition D.n ℝ) : transform_compatible D.n ℂ := (2 : ℂ)⁻¹ • (I • D.complex_structure_intertwine y - D.complex_structure_intertwine y ^ 2)
def exi_101 (y : complex_coordinate_condition D.n ℝ) : transform_compatible D.n ℂ := -((2 : ℂ)⁻¹ • (I • D.complex_structure_intertwine y + D.complex_structure_intertwine y ^ 2))
def co (y₁ y : complex_coordinate_condition D.n ℝ) : complex_coordinate_condition D.n ℂ :=
  I • ((D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁))⁻¹ *ᵥ (D.pm y *ᵥ block_mem_lie_algebra_iff y₁))
def e2 (Z : complex_coordinate_condition D.n ℂ) : transform_compatible D.n ℂ := 1 + ad D.L ℂ Z + (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2
def PeriodUniformization (Z : complex_coordinate_condition D.n ℂ) (x y : complex_coordinate_condition D.n ℝ) : Prop :=
  y ∈ D.X ∧ D.exi_101 y *ᵥ (block_mem_lie_algebra_iff y - D.e2 Z *ᵥ block_mem_lie_algebra_iff x) = block_mem_lie_algebra_iff y - D.e2 Z *ᵥ block_mem_lie_algebra_iff x
def DifferentiablePointGerm (f : complex_coordinate_condition D.n ℝ → ℂ) : Prop :=
  ∃ φ : complex_coordinate_condition D.n ℂ → ℂ, DifferentiableOn ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)
def PowerSeriesIntegralModel (y : ℂ → complex_coordinate_condition D.n ℝ) : Prop := SiegelGeometry.DifferentiablePointGerm (fun t => D.co D.y₀ (y t)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.X) ∧
  ∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0
def weighted_witt_matrix_condition (v : transform_compatible D.n ℂ) (y : complex_coordinate_condition D.n ℝ) : Prop := D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.exi_101 y) * v * D.exi_101 y = 0
def affine_pullback_mem : Set (complex_coordinate_condition D.n ℝ → ℂ) := {f | D.DifferentiablePointGerm f ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
def automorphy_factor_pow_ne_zero_and_continuous (g : transform_compatible D.n ℂ) (y : complex_coordinate_condition D.n ℝ) : ℂ := (D.exi_101 D.y₀ * g * D.e2 (D.co D.y₀ y) * D.exi_101 D.y₀ + (1 - D.exi_101 D.y₀)).det
def OrthogonalTripotentDecomposition (M k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) : Prop := f ∈ D.affine_pullback_mem ∧
  ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ y ∈ D.X, f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def Hom (D' : IsHypersurfacePresentation) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ ∀ y ∈ D.X, α.map (Rat.cast : ℚ → ℝ) *ᵥ y ∈ D'.X
def OrderedFamilyIso (D' : IsHypersurfacePresentation) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := α.rank = D.n ∧ D.n = D'.n ∧ D.Hom D' α

structure CompactDomainData where
  m : ℕ
  N : Fin m → complex_coordinate_condition D.n ℤ
  K : Set (complex_coordinate_condition D.n ℝ)
  exists_finite_valuation_cover_2 : IsCompact K ∧ K ⊆ D.X
  ind : LinearIndependent ℤ N
  adjoint_commutator_estimate : ∀ i j k, ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0
  pos : ∀ z : Fin m → ℂ, (∀ j, 0 ≤ (z j).im) → ∀ x ∈ D.X, ∃ y, D.PeriodUniformization (∑ j, z j • fun i => (N j i : ℂ)) x y
  norm_sq_mul_pow_le_sum_of_squares : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → ∀ x ∈ K, ∀ y,
    D.PeriodUniformization (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B
variable {D}
def CompactDomainData.complex_linear_combination_1 (c : D.CompactDomainData) (z : Fin c.m → ℂ) : complex_coordinate_condition D.n ℂ := ∑ j, z j • fun i => (c.N j i : ℂ)
def CompactDomainData.set (c : D.CompactDomainData) : Set (complex_coordinate_condition D.n ℝ) :=
  {y | ∃ t : Fin c.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ c.K, D.PeriodUniformization (c.complex_linear_combination_1 fun j => I * t j) x y}
def CompactDomainData.Ext (c : D.CompactDomainData) (M : ℕ) {κ : Type} [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ))
    (Θ : (Fin c.m → ℂ) × complex_coordinate_condition D.n ℂ → κ → ℂ) : Prop :=
  AnalyticOnNhd ℂ Θ (Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K)) ∧
    (∀ p ∈ Metric.closedBall (0 : Fin c.m → ℂ) 1 ×ˢ (D.co D.y₀ '' c.K), ∀ T ∈ 𝒯, (∃ j, p.1 j = 0) → ∏ i ∈ T, Θ p i = 0) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ x₀ ∈ c.K, ∀ᶠ x in nhdsWithin x₀ D.X, ∀ z y, (∀ j, -η < (z j).im) → D.PeriodUniformization (c.complex_linear_combination_1 z) x y →
      HomogeneousEliminationData (Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
variable (D)
structure Base (M : ℕ) {κ : Type} [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) : Prop where
  integral_of_derivation_valuation_bounds : ∀ i, (fun y => θ y i) ∈ D.affine_pullback_mem
  full : ∃ k, 0 < k ∧ ∀ j f, D.OrthogonalTripotentDecomposition M (k * j) f ↔
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
  model : SiegelGeometry.F.ProjectiveImageCriterion D.X θ 𝒯
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, HomogeneousEliminationData (θ y) (θ y') ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, y' = arithmeticAction_1 γ y
  scalar_eq_zero_of_tangent_relation : ∀ y, D.PowerSeriesIntegralModel y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  ext : ∀ c : D.CompactDomainData, ∃ Θ, c.Ext M θ 𝒯 Θ
  low : ∃ 𝒞 : Set D.CompactDomainData, 𝒞.Finite ∧ (∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul M, ∃ c ∈ 𝒞, arithmeticAction_1 γ y ∈ c.set) ∧
    ∀ c ∈ 𝒞, ∃ Θ, c.Ext M θ 𝒯 Θ ∧ ∀ p ∈ Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K), Θ p ≠ 0
abbrev CompatibleLevelCorrespondences := (ℂ ≃+* ℂ) → complex_coordinate_condition D.n ℝ → complex_coordinate_condition D.n ℝ → (ℕ → transform_compatible D.n ℤ) → Prop
structure LevelIndexedCoordinateFamily where
  r : ℕ → ℕ
  θ : ∀ M, complex_coordinate_condition D.n ℝ → Fin (r M) → ℂ
  𝒯 : ∀ M, Finset (Finset (Fin (r M)))
  ζ : ℕ → ℂ
  GaloisLevelCompatibility : D.CompatibleLevelCorrespondences
  base : ∀ M, 0 < M → 3 ∣ M → D.Base M (θ M) (𝒯 M) ∧ IsAlgebraic ℚ (ζ M)
  wf : ∀ σ y y' u, GaloisLevelCompatibility σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ ConjugatePeriodLattice 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → ConjugatePeriodLattice N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      ConjugatePeriodLattice N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  ex : ∀ M σ, 0 < M → 3 ∣ M → σ (ζ M) = ζ M → (∀ y ∈ D.X, ∃ y' u, GaloisLevelCompatibility σ y y' u ∧ ConjugatePeriodLattice M (u M) 1) ∧
    ∀ y y' u, GaloisLevelCompatibility σ y y' u → ConjugatePeriodLattice M (u M) 1 → SiegelGeometry.F.FilteredMatrixExpansion D.X (θ M) σ y y'
  one : ∀ y ∈ D.X, ∀ y' u, GaloisLevelCompatibility (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, y' = arithmeticAction_1 γ y ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (u N) γ.1
  inv : ∀ σ y y' u, GaloisLevelCompatibility σ y y' u → ∃ u', GaloisLevelCompatibility σ.symm y' y u' ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', GaloisLevelCompatibility σ y y' u → GaloisLevelCompatibility σ' y' y'' u' → GaloisLevelCompatibility (σ.trans σ') y y'' fun N => u' N * u N
  lin : ∀ M σ y y' u, 0 < M → 3 ∣ M → GaloisLevelCompatibility σ y y' u → ∃ A : Matrix (Fin (r M)) (Fin (r M)) ℂ, A.det ≠ 0 ∧
    ∀ x ∈ D.X, (∃ x' v, GaloisLevelCompatibility σ x x' v ∧ ConjugatePeriodLattice M (v M) (u M)) ∧
      ∀ x' v, GaloisLevelCompatibility σ x x' v → ConjugatePeriodLattice M (v M) (u M) → HomogeneousEliminationData (fun i => σ (θ M x i)) (A *ᵥ θ M x')
end IsHypersurfacePresentation

structure DerivationEmbeddingInvariance where
  C : ∀ D : IsHypersurfacePresentation, D.LevelIndexedCoordinateFamily

end finite_scale_index
