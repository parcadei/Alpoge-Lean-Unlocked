import P.NumberFieldCoordinateConditions_M41079
import P.AnalyticLocalSection_M91625
import P.IntegralLieBracketBasis_M19799
import P.DifferentialHeightData_M93254

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E
open Matrix Complex NumberField Filter Topology
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Eqv Ari_100)
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition has_valuation_pullback_bounds hypersurface_valuation_condition integral_matrix_candidates AnalyticLocalSection LieFactorIsomorphism BoundedAlgebraicInteger)
abbrev Equ_100 := IntermediateField ℚ ℂ

variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily)
def compatible_group_actions (k : Equ_100) (y : complex_coordinate_condition D.n ℝ) (u : ℕ → transform_compatible D.n ℤ) : Prop := ∃ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) ∧ C.GaloisLevelCompatibility σ y y u
def UnitRatioConditions (D : IsHypersurfacePresentation) : Prop := ∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field a = 0) → a = 0
def BoundedLatticePairs (D : IsHypersurfacePresentation) : Prop := valuative_differential_condition D ∧ has_valuation_pullback_bounds D ∧ hypersurface_valuation_condition D
variable (S : DerivationEmbeddingInvariance)

def number_field_valuation_property : Prop := ∀ D, Top.is_admissible_form D → ∃ c : ℕ, ∀ y k η, (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin D.n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).GaloisLevelCompatibility σ y y u → ConjugatePeriodLattice N (u N) 1
def absolute_value_extension_condition : Prop := ∀ D₁ : IsHypersurfacePresentation, valuative_differential_condition D₁ → (¬ ∃ g m, Nonempty (Sym_100.SeparatingFormFamily D₁.L D₁.y₀ g m)) →
  ∃ (D : IsHypersurfacePresentation) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ) (X : ℕ), Top.hypersurface_root_condition D (LinearMap.range ι.mulVecLin) ∧ BoundedLatticePairs D ∧ bounded_presentation_embedding D₁ D ι 1 X
def arithmetic_point_bound_under_hom : Prop := ∀ (D D' : IsHypersurfacePresentation) α, D.Hom D' α → ∃ c : ℕ, ∀ y k η, (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (S.C D').GeneratedFunctionAlgebra k' (aeval_eq_zero_iff_of_prime_relation α y) ∧
    (S.C D').arithmetic_point_condition k' (aeval_eq_zero_iff_of_prime_relation α y) ((Module.finrank ℚ k + η + 2) ^ c)
def conjugate_period_lattice_comparison : Prop := ∀ (D : IsHypersurfacePresentation) U y, Minimal (fun V => D.ultrafilter_bounded V y ∧ V ≠ ⊥) U → ∃ (D₁ : IsHypersurfacePresentation) (φ : Matrix (Fin D.n) (Fin D₁.n) ℤ),
  valuative_differential_condition D₁ ∧ Lie.TaggedMatrixPreservation D.L D₁.L φ ∧ (∀ x, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) ∧ ad D.L ℝ (y - Lie.graph_coordinates φ *ᵥ D₁.y₀) * Lie.graph_coordinates φ = 0 ∧
    ∀ k, (S.C D).GeneratedFunctionAlgebra k y → ∃ k', k ≤ k' ∧ (S.C D₁).GeneratedFunctionAlgebra k' D₁.y₀ ∧ ∀ σ u u₁, (∀ a ∈ k', σ a = a) → (S.C D).GaloisLevelCompatibility σ y y u →
      (S.C D₁).GaloisLevelCompatibility σ D₁.y₀ D₁.y₀ u₁ → ∀ N, 0 < N → ConjugatePeriodLattice N (u N * φ) (φ * u₁ N)
def measure_continuity_condition_5 : Prop := ∀ D₀ : IsHypersurfacePresentation, valuative_differential_condition D₀ → ∀ f, ∃ c : ℕ, ∀ (F : Equ_100) [NumberField F] [IsTotallyReal F] (j : transform_compatible D₀.n ℚ → F),
  Module.finrank ℚ F ≤ f → j 1 = 1 → (∀ a ∈ W.matrix_sequence_congruence D₀, ∀ b ∈ W.matrix_sequence_congruence D₀, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) →
  ∃ (D : IsHypersurfacePresentation) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (ω : F →+* transform_compatible D.n ℚ), valuative_differential_condition D ∧ D.n ≤ c ∧ bounded_presentation_embedding D₀ D ι 1 X ∧
    X ≤ ((discr F).natAbs + 2) ^ c ∧ Set.range ω = W.matrix_sequence_congruence D ∧ (∀ a ∈ W.matrix_sequence_congruence D₀, ι * a = ω (j a) * ι) ∧
    Set.range prime_dvd_of_deriv_eq_zero_of_residue_eq_zero = (Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : complex_coordinate_condition D₀.n ℤ), v = ω b *ᵥ ι *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x} : Set (complex_coordinate_condition D.n ℚ))
def FilteredValuationUnit (D : IsHypersurfacePresentation) (M w : ℕ) {r : ℕ} (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (Δ : ℕ) : Prop :=
  (∀ y ∈ D.X, ∀ y' ∈ D.X, SiegelGeometry.HomogeneousEliminationData (z y) (z y') → ∃ γ ∈ D.norm_kronecker_eq_mul M, y' = arithmeticAction_1 γ y) ∧
  (∀ M' k f, 0 < M' → D.OrthogonalTripotentDecomposition M' (w * k) f → ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) ∧ ∀ y ∈ D.X, P.eval₂ (MvPolynomial.eval (z y)) (f y) = 0) ∧
  ∀ k m (f : Fin m → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, D.OrthogonalTripotentDecomposition M k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
    m ≤ Δ * (k + 1) ^ mollify_support_and_fderiv D.L D.y₀
def bounded_integral_lie_matrix_realization : Prop := ∀ D₀, BoundedLatticePairs D₀ → ∀ n, ∃ (c : ℕ) (r : IsHypersurfacePresentation → ℕ → ℕ)
  (z : ∀ D M, complex_coordinate_condition D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, w + r D M ≤ (X + 2) ^ c ∧ FilteredValuationUnit D M w (z D M) ((X + 2) ^ c) ∧ integral_matrix_candidates D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, AnalyticLocalSection D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', valuative_differential_condition D' → bounded_presentation_embedding D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger ((X + Real.log N + 2) ^ c) d ∧ ∀ α, bounded_presentation_embedding D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.DifferentiablePointGerm j ∧ LieFactorIsomorphism D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (aeval_eq_zero_iff_of_prime_relation α y)) (z D' M')

def padic_matrix_nonvanishing_on_coset : Prop := ∀ (n l : ℕ) [Fact l.Prime], ∃ c : ℕ, ∀ (G : Type) [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l])
  (ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l]) (G₂ : Subgroup G) (s : G), G₂.Normal → (∃ g ∈ G₂, ξ (ϱ (s * g)) ≠ 0) →
  ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
    (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧ ∀ g ∈ N, ξ (ϱ (s * g₁ * g)) ≠ 0

section
variable {𝔤 𝔰 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing 𝔰] [LieAlgebra ℂ 𝔰] (f : 𝔰 →ₗ⁅ℂ⁆ 𝔤)
def commute_cast_adjoint : Submodule ℂ 𝔤 := ⨅ y : 𝔰, LinearMap.ker (LieAlgebra.ad ℂ 𝔤 (f y))
def derivation_bound_of_polynomial_system {r : ℕ} (e : Fin r → 𝔤) (𝓜 : Set 𝔤) : Set (Fin r → ℤ) := {μ | ∃ x ∈ 𝓜, ∀ i, ⁅x, e i⁆ = μ i • e i}
end
def polynomial_support_condition_2 : Prop := Lie.universal_directional_condition fun {𝔤 _ _ H _} b => Lie.universal_directional_condition fun {𝔰 _ _ H' _} b' => ∀ (f : 𝔰 →ₗ⁅ℂ⁆ 𝔤) (𝓜 : Set 𝔤), f ≠ 0 →
  H'.map f ≤ H → (∀ x ∈ 𝓜, x ∈ H ∧ LieAlgebra.ad ℂ 𝔤 x ^ 3 = LieAlgebra.ad ℂ 𝔤 x ∧ x ∈ f.range.normalizer) →
  (∃ x ∈ 𝓜, x ∉ commute_cast_adjoint f) → ¬ Lie.Ab b'.A (derivation_bound_of_polynomial_system (fun i => f (b'.e i)) 𝓜) →
  b.A.IsSymm ∧ 4 ≤ Module.finrank ℂ H' ∧ H ≤ f.range.normalizer ∧
    (∀ y, (∀ x ∈ H', ⁅f x, y⁆ = 0) → y ∈ f.range.toSubmodule ⊔ commute_cast_adjoint f) ∧ ∃ μ ∈ 𝓜, ∃ ν ∈ H, Lie.exists_base_coordinates_of_galois_stable_line ν = ⊤ ∧
      Module.finrank ℂ ↥(commute_cast_adjoint f ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 μ) 1) <
        Module.finrank ℂ ↥(f.range.toSubmodule ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 μ) 1) ∧
      ((μ ∈ f.range ∧ Lie.exists_base_coordinates_of_galois_stable_line ((2 : ℂ)⁻¹ • ν) = f.range.toSubmodule ⊔ commute_cast_adjoint f) ∨
        (LinearMap.ker (LieAlgebra.ad ℂ 𝔤 ν) = f.range.toSubmodule ⊔ H.toSubmodule ∧ Module.finrank ℂ H ≤ 7))

section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def rational_matrix_point_condition (ε : ℝ) (A B : transform_compatible n ℚ_[l]) : Prop := ∀ i j, ‖(A - B) i j‖ < ε
def complex_linear_map_of_rational (α : transform_compatible n ℚ) : transform_compatible n ℚ_[l] := α.map Rat.cast
end
def PeriodIsogenyData (D : IsHypersurfacePresentation) (l M : ℕ) : Set (transform_compatible D.n ℚ) := {α | D.Hom D α ∧ (∃ j, polynomial_ideal_point_set_condition (l ^ j) α) ∧ Eqv l M α 1}
def continuous_differential_condition_3 : Prop := ∀ (D : IsHypersurfacePresentation) (l : ℕ) [Fact l.Prime], ∀ Γ ≤ D.norm_kronecker_eq_mul 3,
  (∀ x, ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = pairing_condition_of_abs_det_le γ.1 - 1}) → ∃ ε > 0, ∀ g : transform_compatible D.n ℚ_[l], Lie.ProductFieldAutomorphism D.L g →
    rational_matrix_point_condition ε g 1 → ∀ ε' > 0, ∃ γ ∈ Γ, rational_matrix_point_condition ε' (complex_linear_map_of_rational (pairing_condition_of_abs_det_le γ.1)) g
def continuous_analytic_bound_1 : Prop := ∀ (D : IsHypersurfacePresentation) (l : ℕ) [Fact l.Prime] (M : ℕ) (s : transform_compatible D.n ℚ_[l]) (a : complex_coordinate_condition D.n ℚ_[l]), 0 < M → M.Coprime l →
  Lie.ProductFieldAutomorphism D.L s → (minpoly ℚ_[l] (ad D.L ℚ_[l] a)).Separable → (∀ b, ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧
    ∀ b', ad D.L ℚ_[l] a *ᵥ b' = 0 → ad D.L ℚ_[l] b *ᵥ b' = 0) → ∀ ε > 0, ∃ τ ∈ PeriodIsogenyData D l M, ∃ (j : ℕ) (v v' : transform_compatible D.n ℚ_[l]),
      0 < j ∧ (∃ x ∈ D.X, aeval_eq_zero_iff_of_prime_relation τ x = x) ∧ Lie.ProductFieldAutomorphism D.L v ∧ Lie.ProductFieldAutomorphism D.L v' ∧ rational_matrix_point_condition ε v 1 ∧ rational_matrix_point_condition ε v' 1 ∧ complex_linear_map_of_rational τ * v = v * s ^ j * v' ∧
        s * v' = v' * s
def graded_fraction_analytic_polynomial_bound : Prop := ∀ (D : IsHypersurfacePresentation) (l : ℕ) [Fact l.Prime] (M : ℕ) (Z : complex_coordinate_condition D.n ℚ_[l]), UnitRatioConditions D → 0 < M → M.Coprime l →
  IsNilpotent (ad D.L ℚ_[l] Z) → ∀ ε > 0, ∃ α ∈ PeriodIsogenyData D l M, rational_matrix_point_condition ε (complex_linear_map_of_rational α) (IsNilpotent.exp (ad D.L ℚ_[l] Z))

def number_field_valuation_condition_214 : Prop := growth_subalgebra.box_parametrization_principle fun {n _} H _ _ => ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) ϖ, growth_subalgebra.is_valuation_uniformizer O ϖ →
  ∃ c : ℕ, ∀ Δ ≤ growth_subalgebra.G H ⊤ (⊤ : Subring K), (∀ g ∈ Δ, g⁻¹ ∈ Δ) → (∃ j : ℕ, ∀ g ∈ Δ, ∀ a b, ϖ.1 ^ j * g a b ∈ O) →
    ∃ h ∈ growth_subalgebra.U H (⊤ : Subring K) Set.univ, ∀ g ∈ Δ, ∀ a b, ϖ.1 ^ c * (h⁻¹ * g * h : transform_compatible n K) a b ∈ O

def subfield_descent_with_bounds : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y k η, (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → ∃ (k₀ : Equ_100) (_ : NumberField k₀),
  k₀ ≤ k ∧ (S.C D).GeneratedFunctionAlgebra k₀ y ∧ (S.C D).arithmetic_point_condition k₀ y (Module.finrank ℚ k * η) ∧
    Real.log |(discr k₀ : ℝ)| ≤ (Module.finrank ℚ k + η + 2) ^ c
def matrix_sequence_congruence (D : IsHypersurfacePresentation) (U : RootCorootAxioms D.n) (z : transform_compatible D.n ℤ) : Prop := ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z *ᵥ a) ∈ U ∧
  ∀ b, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∈ U → z *ᵥ ad D.L ℤ a *ᵥ b = ad D.L ℤ a *ᵥ z *ᵥ b
def analytic_number_field_condition_1 : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y k η, (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ p (v : Pad_200 p), ¬ p ∣ r → (∀ a ∈ k, v.σ a = a) → MatrixReduction.Num_100 (S.C D) v y
def square_corner_polynomial_hypothesis : Prop := ∀ D, BoundedLatticePairs D → ∃ c : ℕ, ∀ x δ N, D.Hom D δ → polynomial_ideal_point_set_condition N δ → x ∈ D.X → (∀ y ∈ D.X, aeval_eq_zero_iff_of_prime_relation δ y = y ↔ y = x) →
  ∃ k, (S.C D).GeneratedFunctionAlgebra k x ∧ Module.finrank ℚ k ≤ (N + 2) ^ c ∧ (S.C D).arithmetic_point_condition k x ((N + 2) ^ c)
def conjugate_orbit_condition (D : IsHypersurfacePresentation) (U : RootCorootAxioms D.n) : Prop := ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U ⊔ D.exists_common_valuation_denominator U
def ComplexVectorPairData (D : IsHypersurfacePresentation) (V : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (x : complex_coordinate_condition D.n ℝ) : Prop :=
  prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ V ∧ ∀ a ∈ V, ad D.L ℚ a *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = 0 → ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field a = 0
def global_valuation_condition_1 : Prop := ∀ D, BoundedLatticePairs D → ∃ c : ℕ, ∀ y k η U t x (B : ℕ), (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → D.ultrafilter_bounded U y →
  D.subalgebra_compatibility U B → conjugate_orbit_condition D U → x ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y → ComplexVectorPairData D (D.exists_common_valuation_denominator U) t x → |t ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ t| ≤ B →
  let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ k', k ≤ k' ∧ (Module.finrank ℚ k' : ℝ) ≤ X ∧ (S.C D).GeneratedFunctionAlgebra k' x ∧ (S.C D).arithmetic_point_condition k' x X ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) →
    (S.C D).GaloisLevelCompatibility σ y y u → (S.C D).GaloisLevelCompatibility σ x x u' → ∀ N : ℕ, 0 < N → ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i

def valuation_subring_encard_bound : Prop := ∀ D, Top.is_admissible_form D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧
  ∀ p (v : Pad_200 p) y γ, MatrixReduction.WeightedIrreducibilityBounds D r₀ y → ConjugatePeriodLattice r₀ (γ r₀) 1 → c < p → v.σ ζ = ζ →
  MatrixReduction.Num_100 (S.C D) v y → (S.C D).GaloisLevelCompatibility v.σ y y γ → ∀ l : ℕ, l.Prime → ∃ (e q : ℕ) (w : ℕ → matrix_transformation_group D.n) (δ η : transform_compatible D.n ℚ),
    0 < e ∧ q ≤ p ^ c ∧ (l ∣ q → l = p) ∧
    D.Hom D η ∧ (∃ x ∈ D.X, aeval_eq_zero_iff_of_prime_relation η x = x) ∧ (∃ j, polynomial_ideal_point_set_condition (q * p ^ j) η) ∧ IsIntegral ℤ ((q : ℚ) • η) ∧ δ ∈ Algebra.adjoin ℚ {η} ∧ (minpoly ℚ η).Separable ∧
    (∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℚ, (∀ i : ℕ, MvPolynomial.eval (fun a => (δ ^ i) a.1 a.2) Q = 0) →
      MvPolynomial.eval (fun a => η a.1 a.2) Q = 0) ∧
    ∀ M, Ari_100 p M → w M ∈ D.norm_kronecker_eq_mul 3 ∧ (∀ M', Ari_100 p M' → M ∣ M' → ConjugatePeriodLattice M (w M).1 (w M').1) ∧
      Eqv p M (pairing_condition_of_abs_det_le (w M).1 * δ) (pairing_condition_of_abs_det_le (γ M ^ e * (w M).1))
def embedded_point_condition (D : IsHypersurfacePresentation) (U : RootCorootAxioms D.n) (y : complex_coordinate_condition D.n ℝ) : Prop := D.ultrafilter_bounded U y ∧ U ≤ D.subobject_of_weighted_submodule y ∧
  ∀ U' ≤ U, U' ≠ ⊥ → ∀ (g : ℕ) (ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation g ℚ) τ, ¬ Real D U' ρ y τ
def weierstrass_rational_function_3 : Prop := ∀ (D : IsHypersurfacePresentation) y k U, (S.C D).GeneratedFunctionAlgebra k y → embedded_point_condition D U y → ∀ l (v : Pad_200 l) (e : transform_compatible D.n ℂ) (Z : complex_coordinate_condition D.n ℂ),
  e * e = e → (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) → (∀ z, matrix_sequence_congruence D ⊤ z → ∃ t : ℂ, e * z.map (Int.cast : ℤ → ℂ) = t • e) →
  Z ∈ Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set U : Set (complex_coordinate_condition D.n ℝ))) → (e * ad D.L ℂ Z) ^ 3 = 0 →
  ∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℂ, (∀ u, compatible_group_actions (S.C D) k y u → Tendsto (fun j => v.ν (MvPolynomial.eval
    (fun i => (e * (u (l ^ j)).map (Int.cast : ℤ → ℂ)) i.1 i.2) Q)) atTop (𝓝 0)) →
    MvPolynomial.eval (fun i => (e * D.e2 Z) i.1 i.2) Q = 0
def analytic_family_algebra : Prop := ∀ (D : IsHypersurfacePresentation) y k U, (S.C D).GeneratedFunctionAlgebra k y → embedded_point_condition D U y → ∀ l : ℕ, l.Prime → ∀ e : ℕ → transform_compatible D.n ℤ,
  (∀ j, matrix_sequence_congruence D U (e j) ∧ ConjugatePeriodLattice (l ^ j) (e (j + 1)) (e j) ∧ ∀ z, matrix_sequence_congruence D U z → ∃ t : ℤ, ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U →
    ∀ i, (l : ℤ) ^ j ∣ (e j *ᵥ (z *ᵥ a - t • a)) i) →
  ∃ m : ℕ, ∀ j ≥ m, ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → ∃ u, compatible_group_actions (S.C D) k y u ∧ ∀ b, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∈ U →
    ∀ i, (l : ℤ) ^ (2 * j - m) ∣ (e (2 * j) *ᵥ (u (l ^ (2 * j)) - 1 - (l : ℤ) ^ j • ad D.L ℤ a) *ᵥ b) i
def polynomial_bound_in_finrank_and_height : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y k η U, (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → embedded_point_condition D U y →
  ∃ N, D.subalgebra_compatibility U N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
structure Ext : Prop where
  fr : valuation_reduction_principle ∧ unlikely_intersection_height_bound ∧ alg_of_size_of_invariant_siegel_quot ∧ bounded_relation_of_valuation_cover ∧ local_approximation_bound ∧ unlikely_intersection_height_bound_3 ∧ galois_level_hom_compatibility ∧ polynomial_family_property_1
  lie : Lie.bounded_convex_lie_chart_laws ∧ Lie.matrix_extension_property ∧ Lie.matrix_descent_1 ∧ Lie.polynomial_identity_condition_1 ∧ Lie.matrix_extension_condition_4 ∧ Lie.matrix_growth_condition_1 ∧ Lie.uniform_valuative_condition ∧ Lie.derivation_mul_period_eq_sub ∧ Lie.intermediate_field_matrix_condition_8 ∧ polynomial_support_condition_2 ∧ measure_continuity_condition_5
  complexity_select_option : absolute_value_extension_condition ∧ arithmetic_point_bound_under_hom S ∧ conjugate_period_lattice_comparison S ∧ Top.polynomial_method_hypothesis
  transcendence_basis_specialization_step : MatrixReduction.arithmetic_valuation_hypothesis_1 ∧ MatrixReduction.theta_presentation_condition S ∧ MatrixReduction.theta_presentation_condition_1 S ∧ MatrixReduction.even_theta_valuation_condition_2 S ∧ MatrixReduction.even_theta_valuation_condition S ∧ number_field_valuation_property S
  w : bounded_integral_lie_matrix_realization S ∧ W.valuation_differentiability_condition
def local_number_field_bounds : Prop := number_field_extension_condition_17 → MatrixReduction.theta_presentation_condition S → valuation_subring_encard_bound S
def differentiable_lattice_condition : Prop := Ext S → analytic_matrix_condition_17 → integral_differential_tensor_lattice → analytic_matrix_condition_5 → continuous_differential_condition_3 → continuous_analytic_bound_1 → graded_fraction_analytic_polynomial_bound → number_field_valuation_condition_214 → subfield_descent_with_bounds S → analytic_number_field_condition_1 S → square_corner_polynomial_hypothesis S → weierstrass_rational_function_3 S
def global_valuation_of_even_theta_size : Prop := Ext S → integral_differential_tensor_lattice → global_valuation_condition_1 S
def extension_valuation_condition_2 : Prop := Ext S → weierstrass_rational_function_3 S → analytic_family_algebra S
def extension_valuation_bound : Prop := Ext S → number_field_extension_condition_17 → analytic_matrix_condition_17 → polynomial_valuation_condition_9 → integral_differential_tensor_lattice → analytic_matrix_condition_5 → padic_matrix_nonvanishing_on_coset → intermediate_field_boundedness → graded_fraction_analytic_polynomial_bound → subfield_descent_with_bounds S → analytic_number_field_condition_1 S → square_corner_polynomial_hypothesis S → global_valuation_condition_1 S →
  valuation_subring_encard_bound S → weierstrass_rational_function_3 S → analytic_family_algebra S → polynomial_bound_in_finrank_and_height S
end finite_scale_index.E
