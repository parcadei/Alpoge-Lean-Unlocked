import P.LieRepresentationOfAdjointGeneration_M66637
import P.GradedFractionGenerators_M58596

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.cross_ratios_in_subfield
open Matrix

section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K]
def InvariantTensorStabilizer (g : transform_compatible n K) : Prop := IsUnit g ∧ ∀ x, g * ad L K x = ad L K (g *ᵥ x) * g
def residue_derivation_compatible (d : transform_compatible n K) : Prop := ∀ x, d * ad L K x - ad L K x * d = ad L K (d *ᵥ x)
structure MonodromySubspaceConditions (T : Finset ℤ) (P : ℤ → transform_compatible n K) : Prop where
  sum : ∑ k ∈ T, P k = 1
  off : ∀ k ∉ T, P k = 0
  mul_vec_eq_zero_iff_of_intertwining : ∀ k l, k ≠ l → P k * P l = 0
  exists_integral_commutator_expansion : ∀ k l m x, m ≠ k + l → P m * ad L K (P k *ᵥ x) * P l = 0
def Mri_100 (P : ℤ → transform_compatible n K) (g : transform_compatible n K) : Prop := ∀ k l, l < k → P l * g * P k = 0
def AlgebraicCoordinateData (P : ℤ → transform_compatible n K) (U : RootCorootAxioms n) : Prop := ∀ a ∈ U, ∀ k < 0, (P k *ᵥ fun i => (a i : K)) = 0
def transform_valuation_condition (g : transform_compatible n ℂ) : Prop := ∀ z ∈ Subgroup.closure {u : ℂˣ | g.charpoly.IsRoot u}, IsOfFinOrder z → z = 1
variable (ℓ : ℕ) [Fact ℓ.Prime]
def Isr_100 {m : ℕ} (c : ℤ) (g : Matrix (Fin m) (Fin n) ℚ_[ℓ]) : Prop := ∀ i k, ‖g i k‖ ≤ (ℓ : ℝ) ^ (-c)
def TaggedMatrixPreservation (j : ℚ_[ℓ] →+* ℂ) : Prop := ∀ z : ℂ, ∃ p : Polynomial ℚ_[ℓ], p ≠ 0 ∧ p.eval₂ j z = 0
end
def derivation_bound_principle (P : ∀ (D : IsHypersurfacePresentation) (_ : D.LevelIndexedCoordinateFamily) (ℓ : ℕ) [Fact ℓ.Prime], complex_coordinate_condition D.n ℝ → Prop) (S : DerivationEmbeddingInvariance) : Prop :=
  ∀ (D : IsHypersurfacePresentation) (ℓ : ℕ) [Fact ℓ.Prime], ∀ y ∈ D.X, P D (S.C D) ℓ y

def valuation_extension_assumption : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ j, TaggedMatrixPreservation ℓ j
def multivariate_integrality_condition : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) n (g : transform_compatible n ℚ_[ℓ]), Isr_100 ℓ 2 (g - 1) → transform_valuation_condition (g.map j)
def house_bound_condition : Prop := ∀ n (L : IntegralLieBracket n) (g : transform_compatible n ℂ), InvariantTensorStabilizer L g → transform_valuation_condition g → ∃ 𝔥 : Set (transform_compatible n ℂ),
  (∀ x ∈ 𝔥, residue_derivation_compatible L x ∧ ∀ v, g *ᵥ v = v → x *ᵥ v = 0) ∧ ∀ W, UniformTestBounds 𝔥 W ↔ UniformTestBounds {g} W
def even_theta_compatibility : Prop := ∀ n (L : IntegralLieBracket n) (p : transform_compatible n ℂ), residue_derivation_compatible L p → ⨆ t : ℝ, Module.End.eigenspace p.mulVecLin t = ⊤ →
  ∃ (T : Finset ℤ) (P : ℤ → transform_compatible n ℂ) (t : ℤ → ℝ), MonodromySubspaceConditions L T P ∧ StrictMonoOn t (insert 0 T) ∧ t 0 = 0 ∧ ∀ k, p * P k = (t k : ℂ) • P k
def ring_filtration_prime_polynomial_condition : Prop := ∀ D : IsHypersurfacePresentation, ∀ y ∈ D.X, ∀ 𝔥 : Set (transform_compatible D.n ℂ), (∀ x ∈ 𝔥, residue_derivation_compatible D.L x ∧ ∀ c ∈ exists_uniform_bound_of_small_sq_integral (D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)), x *ᵥ c = 0) →
  (∀ T P, MonodromySubspaceConditions D.L T P → (∀ x ∈ 𝔥, Mri_100 P x) → AlgebraicCoordinateData P (D.subobject_of_weighted_submodule y)) →
    (∀ a, (∀ x ∈ 𝔥, x *ᵥ a = 0) → a ∈ exists_uniform_bound_of_small_sq_integral (D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y))) ∧ ∀ W, UniformTestBounds 𝔥 W → ∃ W', IsCompl W W' ∧ UniformTestBounds 𝔥 W'
def prime_polynomial_of_even_theta : Prop := even_theta_compatibility → ring_filtration_prime_polynomial_condition
def analytic_differentiation_principle : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) n (H : Submonoid (transform_compatible n ℚ_[ℓ])), (∀ g ∈ H, Isr_100 ℓ 0 g ∧ ∃ g' ∈ H, g' * g = 1) →
  (∀ W, UniformTestBounds ((·.map j) '' {g ∈ H | Isr_100 ℓ 2 (g - 1)}) W → ∃ W', IsCompl W W' ∧ UniformTestBounds ((·.map j) '' {g ∈ H | Isr_100 ℓ 2 (g - 1)}) W') →
    ∀ W, UniformTestBounds (H : Set (transform_compatible n ℚ_[ℓ])) W → ∃ W', IsCompl W W' ∧ UniformTestBounds (H : Set (transform_compatible n ℚ_[ℓ])) W'
def hypersurface_size_condition : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] j, TaggedMatrixPreservation ℓ j → ∀ Z : Finset ℂ, ∃ (f : Polynomial ℤ) (θ : ℂ), f.Monic ∧
  (f.aroots ℝ).toFinset.card = f.natDegree ∧ Polynomial.aeval θ f = 0 ∧ Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) ∧
    ∀ z ∈ Z, ∃ q : Polynomial ℚ_[ℓ], q.eval₂ j θ = z
structure Int_101 (D D₁ : IsHypersurfacePresentation) (f : Polynomial ℤ) (ι : Matrix (Fin D₁.n) (Fin D.n) ℤ) (Ω : transform_compatible D₁.n ℤ) : Prop where
  hom : D.Hom D₁ (ι.map (Int.cast : ℤ → ℚ))
  exists_common_valuation_denominator : ∀ x, Ω * ad D₁.L ℤ x = ad D₁.L ℤ x * Ω
  rel : f.Monic ∧ Polynomial.aeval Ω f = 0
  bas : Function.Bijective fun a : Fin f.natDegree → complex_coordinate_condition D.n ℤ => ∑ k : Fin f.natDegree, Ω ^ (k : ℕ) *ᵥ ι *ᵥ a k
def measure_continuity_condition_5 : Prop := ∀ (D : IsHypersurfacePresentation) (f : Polynomial ℤ), f.Monic → 0 < f.natDegree → (f.aroots ℝ).toFinset.card = f.natDegree →
  ∃ D₁ ι Ω, Int_101 D D₁ f ι Ω
def analytic_map_differential_bound : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) (D D₁ : IsHypersurfacePresentation) f ι Ω (θ : ℂ) T P, Int_101 D D₁ f ι Ω →
  Polynomial.aeval θ f = 0 → Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) → MonodromySubspaceConditions D.L T P →
  (∀ k a b, ∃ q : Polynomial ℚ_[ℓ], q.eval₂ j θ = P k a b) → ∃ P₁ : ℤ → transform_compatible D₁.n ℚ_[ℓ], MonodromySubspaceConditions D₁.L T P₁ ∧
    (∀ U, AlgebraicCoordinateData P₁ (U.map (ι.map (Int.cast : ℤ → ℚ)).mulVecLin) → AlgebraicCoordinateData P U) ∧ ∀ (g : transform_compatible D.n ℚ_[ℓ]) (g₁ : transform_compatible D₁.n ℚ_[ℓ]),
      g₁ * ι.map Int.cast = ι.map Int.cast * g → g₁ * Ω.map Int.cast = Ω.map Int.cast * g₁ → Mri_100 P (g.map j) → Mri_100 P₁ g₁
def polynomial_coefficient_condition_5 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (D : IsHypersurfacePresentation) (g : transform_compatible D.n ℚ_[ℓ]), InvariantTensorStabilizer D.L g → ∃ (L' : IntegralLieBracket D.n) (J : complex_coordinate_condition D.n ℝ) (h : J ∈ homogeneous_system_of_integral_extension L')
  (e : ℕ) (A A' : transform_compatible D.n ℤ) (α : transform_compatible D.n ℚ), D.OrderedFamilyIso ⟨_, L', J, h⟩ α ∧ (scaled_mul_mem_filtration L' ℤ).det = (scaled_mul_mem_filtration D.L ℤ).det ∧
    A.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α ∧ A'.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α⁻¹ ∧
    Isr_100 ℓ 0 (α.map Rat.cast * g⁻¹) ∧ Isr_100 ℓ 0 (g * α⁻¹.map Rat.cast)
def polynomial_method_condition : Prop := ∀ (n : ℕ) (Δ : ℤ), ∃ 𝒟 : Set (IntegralLieBracket n × complex_coordinate_condition n ℝ), 𝒟.Finite ∧ ∀ (L : IntegralLieBracket n) J (h : J ∈ homogeneous_system_of_integral_extension L), (scaled_mul_mem_filtration L ℤ).det = Δ →
  ∃ p ∈ 𝒟, ∃ (h' : p.2 ∈ homogeneous_system_of_integral_extension p.1) (κ : matrix_transformation_group n), IsHypersurfacePresentation.OrderedFamilyIso ⟨n, L, J, h⟩ ⟨n, p.1, p.2, h'⟩ (inv_height_bound_iff_mul_mem κ)

def prime_polynomial_condition_25 : Prop := ∀ D : IsHypersurfacePresentation, (∀ g : transform_compatible D.n ℤ, InvariantTensorStabilizer D.L (g.map (Int.cast : ℤ → ℚ)) → ∀ y ∈ D.X, exists_positive_trace_ratio (g.map Int.cast) *ᵥ y ∈ D.X →
  ∃ γ ∈ D.norm_kronecker_eq_mul 1, γ.1 = g) ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ y ∈ D.X, arithmeticAction_1 γ y = y → γ = 1
def even_theta_relations_condition_5 (S : DerivationEmbeddingInvariance) : Prop := derivation_bound_principle (S := S) fun D C ℓ _ y => (∀ σ u, C.GaloisLevelCompatibility σ y y u → (∃! g, TwoPointTestFunction ℓ u g) ∧
    ∀ u', C.GaloisLevelCompatibility σ y y u' → ∀ N, 0 < N → ConjugatePeriodLattice N (u N) (u' N)) ∧
  (∀ M, 0 < M → ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ u, C.GaloisLevelCompatibility σ y y u ∧ ConjugatePeriodLattice M (u M) 1) ∧
  ∀ s, ∃ H : Submonoid (transform_compatible D.n ℚ_[ℓ]), C.lie_representation_of_adjoint_generation ℓ s y = H ∧ ∀ g ∈ H, InvariantTensorStabilizer D.L g ∧ Isr_100 ℓ 0 g ∧ (∃ g' ∈ H, g' * g = 1) ∧
    ∀ b, fib_100.centralizes_rational_vector D y b → (g *ᵥ fun i => (b i : ℚ_[ℓ])) = fun i => (b i : ℚ_[ℓ])
def prime_polynomial_condition_7 : Prop := ∀ (D D₁ : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (C₁ : D₁.LevelIndexedCoordinateFamily) f ι Ω σ y u v, Int_101 D D₁ f ι Ω → C.GaloisLevelCompatibility σ y y u →
  C₁.GaloisLevelCompatibility σ (exists_positive_trace_ratio (ι.map Int.cast) *ᵥ y) (exists_positive_trace_ratio (ι.map Int.cast) *ᵥ y) v → ∀ N, 0 < N → ConjugatePeriodLattice N (v N * ι) (ι * u N) ∧ ConjugatePeriodLattice N (v N * Ω) (Ω * v N)
def filtration_even_theta_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D : IsHypersurfacePresentation, ∀ y ∈ D.X, ∀ (s : Finset ℂ) (L' : IntegralLieBracket D.n) J (h : J ∈ homogeneous_system_of_integral_extension L'), ∃ N : ℕ, 0 < N ∧
  ∀ (d : ℕ) (A A' : transform_compatible D.n ℤ) (α : transform_compatible D.n ℚ), 0 < d → D.OrderedFamilyIso ⟨_, L', J, h⟩ α → A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α →
    A'.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α⁻¹ →
    (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ u, (S.C D).GaloisLevelCompatibility σ y y u ∧ ConjugatePeriodLattice (d ^ 2) (A * u (d ^ 2) * A') 0) →
      ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ D.subobject_of_weighted_submodule y → ∃ b, (N : ℚ) • α *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b
def theta_stabilizer_action_norm_bound (S : DerivationEmbeddingInvariance) : Prop := derivation_bound_principle (S := S) fun D C ℓ _ y => ∀ s (c : ℕ), ∃ B : ℝ, ∀ g, InvariantTensorStabilizer D.L g →
  (∀ h ∈ C.lie_representation_of_adjoint_generation ℓ s y, Isr_100 ℓ c (h - 1) → Isr_100 ℓ 0 (g * h * g⁻¹)) → ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ D.subobject_of_weighted_submodule y → ‖g *ᵥ fun i => (a i : ℚ_[ℓ])‖ ≤ B
def even_theta_compatibility_of_general_position : Prop := polynomial_coefficient_condition_5 → polynomial_method_condition → ∀ S, even_theta_relations_condition_5 S → filtration_even_theta_condition S → theta_stabilizer_action_norm_bound S
def even_theta_prime_condition (S : DerivationEmbeddingInvariance) : Prop := derivation_bound_principle (S := S) fun D C ℓ _ y => ∀ s T (P : ℤ → transform_compatible D.n ℚ_[ℓ]), MonodromySubspaceConditions D.L T P →
  (∀ g ∈ C.lie_representation_of_adjoint_generation ℓ s y, Mri_100 P g) → AlgebraicCoordinateData P (D.subobject_of_weighted_submodule y)
def polynomial_reduction_condition_28 : Prop := ∀ S, theta_stabilizer_action_norm_bound S → even_theta_prime_condition S
def modular_divisibility (S : DerivationEmbeddingInvariance) : Prop := derivation_bound_principle (S := S) fun D C ℓ _ y => ∀ j, TaggedMatrixPreservation ℓ j → ∀ s T (P : ℤ → transform_compatible D.n ℂ), MonodromySubspaceConditions D.L T P →
  (∀ g ∈ C.lie_representation_of_adjoint_generation ℓ s y, Isr_100 ℓ 2 (g - 1) → Mri_100 P (g.map j)) → AlgebraicCoordinateData P (D.subobject_of_weighted_submodule y)
def number_field_local_bound_4 : Prop := hypersurface_size_condition → measure_continuity_condition_5 → analytic_map_differential_bound → prime_polynomial_condition_7 → ∀ S, even_theta_relations_condition_5 S → even_theta_prime_condition S → modular_divisibility S
def polynomial_filtration_condition_2 : Prop := valuation_extension_assumption → multivariate_integrality_condition → house_bound_condition → ring_filtration_prime_polynomial_condition → analytic_differentiation_principle → Nonempty DerivationEmbeddingInvariance → (∀ S, even_theta_relations_condition_5 S ∧ modular_divisibility S) → torsion_map_lifting

end finite_scale_index.cross_ratios_in_subfield
