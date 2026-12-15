import P.ExistsUniformValuationBoundOfIsAlgebra_M55917
import P.CommonFormallyEtaleHypersurfaceChart_M43593

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.MatrixReduction
open Matrix Complex IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Eqv Ari_100 sum_sq_norm_inner_matrix_mul_vec_eq SiegelGeneratorStep matrix_sequence_congruence exists_monic_division_degree_bound WeightedLieBasis)

variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {p n : ℕ} (v : Pad_200 p)
def Num_100 (y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧ (∃ T ∈ C.𝒯 3, v.ν (∏ i ∈ T, C.θ 3 y i) = sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ T.card) ∧
  ∀ i j (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (C.θ 3 y i / C.θ 3 y j - q) < ε
structure ProjectiveBoxChart (r₀ : ℕ) (y : complex_coordinate_condition D.n ℝ) (γ : ℕ → transform_compatible D.n ℤ) (c E e : ℕ) (x : complex_coordinate_condition D.n ℝ) (w : ℕ → matrix_transformation_group D.n) (𝔱 : RootCorootAxioms D.n)
    (δ₀ δ : transform_compatible D.n ℚ) : Prop where
  tor : D.SmallRangeSequence 𝔱 x ∧ (∀ b, b ∈ 𝔱 ↔ ∀ a ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧ ∀ a, a ∈ 𝔱 ↔ δ₀ *ᵥ a = a
  reg : D.Hom D δ₀ ∧ ∃ N ≤ E, polynomial_ideal_point_set_condition N δ₀
  sep : (minpoly ℚ δ₀).Separable ∧ D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱
  cyclotomic_exponents_compatible : ∀ M, Ari_100 p M → w M ∈ D.norm_kronecker_eq_mul 3 ∧ ∀ M', Ari_100 p M' → M ∣ M' → ConjugatePeriodLattice M (w M).1 (w M').1
  frob : 0 < e ∧ e ≤ E ∧ D.Hom D δ ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧ (∃ N ≤ E, polynomial_ideal_point_set_condition N δ) ∧ polynomial_ideal_point_set_condition (p ^ E) (δ ^ e) ∧
    IsIntegral ℤ ((p : ℚ) ^ c • δ) ∧ ∀ M, Ari_100 p M → Eqv p M (pairing_condition_of_abs_det_le (w M).1 * δ ^ e) (pairing_condition_of_abs_det_le (γ M ^ (c * e) * (w M).1))
  one : ∀ j : ℕ, ∃ (d : ℕ) (A : transform_compatible D.n ℤ), d.Coprime (3 * r₀) ∧ let M := (3 * r₀) ^ (j + 1)
    (d : ℚ) • (pairing_condition_of_abs_det_le (w M).1 * δ - pairing_condition_of_abs_det_le (γ M ^ c * (w M).1)) = (M : ℚ) • pairing_condition_of_abs_det_le A
  step : ∀ M, Ari_100 p M → SiegelGeneratorStep C v E M y (arithmeticAction_1 (w M) x) ∧ SiegelGeneratorStep C v E M (arithmeticAction_1 (w M) x) y
  fix : ∀ M, Ari_100 p M → ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ 𝔱 → ∀ i, (M : ℤ) ∣ (γ M *ᵥ (w M).1 *ᵥ a - (w M).1 *ᵥ a) i
section
variable (D : IsHypersurfacePresentation) (r₀ : ℕ) [Fact r₀.Prime]
def IntegralMatrixRealization (h : complex_coordinate_condition D.n ℚ_[r₀]) : Prop :=
  ∃ s : Finset ℤ, Polynomial.aeval (ad D.L ℚ_[r₀] h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0
def ContainsSpecialLinear_1 (U₀ : RootCorootAxioms D.n) : Prop := ∀ a : complex_coordinate_condition D.n ℚ_[r₀], (minpoly ℚ_[r₀] (ad D.L ℚ_[r₀] a)).Separable →
  (∀ x ∈ U₀, ad D.L ℚ_[r₀] a *ᵥ (fun i => (x i : ℚ_[r₀])) ∈
    Submodule.span ℚ_[r₀] ((fun (x : complex_coordinate_condition D.n ℚ) i => (x i : ℚ_[r₀])) '' (U₀ : Set (complex_coordinate_condition D.n ℚ)))) →
  ∃ h h', IntegralMatrixRealization D r₀ h ∧ IntegralMatrixRealization D r₀ h' ∧ ad D.L ℚ_[r₀] h *ᵥ a = 0 ∧
    (∀ b b', ad D.L ℚ_[r₀] h *ᵥ b = 0 → ad D.L ℚ_[r₀] h *ᵥ b' = 0 → ad D.L ℚ_[r₀] b *ᵥ b' = 0) ∧
    ∀ b, ad D.L ℚ_[r₀] a *ᵥ b = 0 ↔ ad D.L ℚ_[r₀] h' *ᵥ b = 0
def WeightedIrreducibilityBounds (y : complex_coordinate_condition D.n ℝ) : Prop := ∃ U₀, D.SmallRangeSequence U₀ y ∧ ContainsSpecialLinear_1 D r₀ U₀
end
def arithmetic_valuation_hypothesis_1 : Prop := ∀ D U₀, Top.hypersurface_root_condition D U₀ → ∃ (r₀ : ℕ) (_ : Fact r₀.Prime), 2 < r₀ ∧ ∀ y ∈ D.X, y ∈ derivation_residue_set U₀ → WeightedIrreducibilityBounds D r₀ y
def EquivariantDomainMap (r₀ : ℕ) (γ : ℕ → transform_compatible D.n ℤ) (t : complex_coordinate_condition D.n ℤ) : Prop := ∃ m : ℕ, ∀ a b : complex_coordinate_condition D.n ℤ, ∀ j : ℕ, ad D.L ℤ t *ᵥ a = 0 →
  ad D.L ℤ t *ᵥ b = 0 → (∀ i, (r₀ : ℤ) ^ (j + m) ∣ (γ (r₀ ^ (j + m)) *ᵥ a - a) i ∧
    (r₀ : ℤ) ^ (j + m) ∣ (γ (r₀ ^ (j + m)) *ᵥ b - b) i) → ∀ i, (r₀ : ℤ) ^ j ∣ (ad D.L ℤ a *ᵥ b) i
def even_theta_valuation_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ (D : IsHypersurfacePresentation) σ y u U, (S.C D).GaloisLevelCompatibility σ y y u → D.SmallRangeSequence U y → FinitePrefixPermutation u U U
def theta_presentation_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c c' : ℕ) (ζ : ℂ), 0 < c ∧ IsAlgebraic ℚ ζ ∧
  ∀ p (v : Pad_200 p) y γ, WeightedIrreducibilityBounds D r₀ y → ConjugatePeriodLattice r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → Num_100 (S.C D) v y → (S.C D).GaloisLevelCompatibility v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, ProjectiveBoxChart (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ exists_monic_division_degree_bound c p ∧ matrix_sequence_congruence p (p ^ c') γ w δ
def theta_presentation_condition_1 (S : DerivationEmbeddingInvariance) : Prop := number_field_extension_condition_17 → ∀ D, Top.is_admissible_form D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : complex_coordinate_condition D.n ℤ) (B : ℕ), WeightedIrreducibilityBounds D r₀ y → (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → D.SmallRangeSequence U y → D.subalgebra_compatibility U B →
  (∀ i, |t i| ≤ B) → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ U → (∀ a ∈ U, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ a = 0) →
  (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ k₁ ≤ c' * Module.finrank ℚ k ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧
    ∀ p (v : Pad_200 p) γ, ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).GaloisLevelCompatibility v.σ y y γ → ConjugatePeriodLattice r₀ (γ r₀) 1 → EquivariantDomainMap r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, ProjectiveBoxChart (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ exists_monic_division_degree_bound c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        multivariate_polynomial_analytic_hypothesis.Sub p E U t y x γ w 𝔱
def even_theta_valuation_condition_2 (S : DerivationEmbeddingInvariance) : Prop := ∀ D y k, (S.C D).GeneratedFunctionAlgebra k y → ∀ l (v : Pad_200 l), ∃ (s : ℕ) (Z : Fin s → complex_coordinate_condition D.n ℂ) (g : transform_compatible D.n ℂ),
  (∀ i, Z i ∈ Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set (D.subobject_of_weighted_submodule y) : Set (complex_coordinate_condition D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ (A : transform_compatible D.n ℚ) (Q : MvPolynomial (Fin D.n × Fin D.n) ℂ),
    (∀ a, A *ᵥ a ∈ Submodule.span ℚ {b | ∃ x ∈ D.subobject_of_weighted_submodule y, ∃ x' ∈ D.subobject_of_weighted_submodule y, b = ad D.L ℚ x *ᵥ x'}) →
    (∀ σ u, (∀ a ∈ k, σ a = a) → (S.C D).GaloisLevelCompatibility σ y y u → Filter.Tendsto (fun j => v.ν (MvPolynomial.eval
      (fun i => ((pairing_condition_of_abs_det_le (u (l ^ j)) * A) i.1 i.2 : ℂ)) Q)) Filter.atTop (nhds 0)) →
    ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval (fun i =>
      (g * (1 + (z - 1) • D.exi_101 y + (z⁻¹ - 1) • D.pm y) * g⁻¹ * A.map (Rat.cast : ℚ → ℂ)) i.1 i.2) Q = 0

variable {l : ℕ} (H : WeightedLieBasis n l) (Ψ : Set (Fin l → ℤ)) {R : Type} [CommRing R]
def matrices_over_subring (A : Subring R) : Submonoid (transform_compatible n R) := Submonoid.closure {g | (∃ (lam : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧
  u⁻¹.1 ∈ A ∧ g = H.exists_uniform_valuation_bound_of_is_algebraic lam u) ∨ ∃ i, H.wt i ≠ 0 ∧ H.wt i ∈ Ψ ∧ ∃ a ∈ A, ∃ h, 2 * h = 1 ∧
    g = 1 + a • ad H.L R (Pi.single i 1) + (h * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2}
def NumberFieldApproximationData (A : Subring R) (μ : Fin l → ℤ) (ϖ : Rˣ) (b : transform_compatible n R) : Prop :=
  ∃ k ∈ matrices_over_subring H Ψ A, ∃ k' ∈ matrices_over_subring H Ψ A, b = k * H.exists_uniform_valuation_bound_of_is_algebraic μ ϖ * k'
def weighted_integrality_condition (A : Subring R) (ϖ : Rˣ) (lam : Fin l → ℤ) (k : transform_compatible n R) : Prop :=
  k ∈ matrices_over_subring H Ψ A ∧ H.exists_uniform_valuation_bound_of_is_algebraic (-lam) ϖ * k * H.exists_uniform_valuation_bound_of_is_algebraic lam ϖ ∈ matrices_over_subring H Ψ A
def Loc (Q : ∀ {n l : ℕ} (_ : WeightedLieBasis n l) (_ : Set (Fin l → ℤ)) (_ : ℕ) (F : Type) [Field F], ValuationSubring F → Fˣ → Prop) :
    Prop := ∀ n l (H : WeightedLieBasis n l) (Ψ : AddSubgroup (Fin l → ℤ)),
  (∀ i, ad H.L ℤ (Pi.single i 1) ^ 3 = 0 ∨ H.wt i = 0) → (scaled_mul_mem_filtration H.L ℚ).det ≠ 0 →
  (∀ f : Fin n → ℤ, (∀ i j k, H.L.c i k j ≠ 0 → f k = f i + f j) → ∃ lam, ∀ i, f i = H.wt i ⬝ᵥ lam) →
  ∃ c : ℕ, ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ) (hϖ : ϖ.1 ∈ O),
    IsLocalRing.maximalIdeal O = Ideal.span {⟨ϖ.1, hϖ⟩} → IsNoetherianRing O → IsUnit (c.factorial : O) →
    Q H Ψ c F O ϖ
def analytic_estimate_condition : Prop := Loc fun H Ψ _ _ _ O ϖ => ∀ μ lam b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → NumberFieldApproximationData H Ψ O.toSubring μ ϖ b →
  NumberFieldApproximationData H Ψ O.toSubring μ ϖ (H.exists_uniform_valuation_bound_of_is_algebraic (-lam) ϖ * b * H.exists_uniform_valuation_bound_of_is_algebraic lam ϖ) → ∃ μ' k₀ k k',
    (∃ w ∈ matrices_over_subring H Ψ O.toSubring, ∀ u, w * H.exists_uniform_valuation_bound_of_is_algebraic μ u = H.exists_uniform_valuation_bound_of_is_algebraic μ' u * w) ∧ weighted_integrality_condition H Ψ O.toSubring ϖ lam k₀ ∧
    weighted_integrality_condition H Ψ O.toSubring ϖ (lam + μ') k ∧ weighted_integrality_condition H Ψ O.toSubring ϖ lam k' ∧ b = k₀ * k * H.exists_uniform_valuation_bound_of_is_algebraic μ' ϖ * k'
def weighted_integrality_over_valuation_subring : Prop := Loc fun H Ψ c F _ O ϖ => ∀ lam k, weighted_integrality_condition H Ψ O.toSubring ϖ lam k → ∃ B : transform_compatible _ (Polynomial F),
  (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ (B.map (Polynomial.eval 1)).IsDiag ∧
    weighted_integrality_condition H Ψ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) lam B
def valuation_extension_condition_10 : Prop := ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → ∀ G : Subgroup (GL (Fin 2) (ZMod p)),
  (∀ g : GL (Fin 2) (ZMod p), g.1.IsDiag → g ∈ G) →
  (∃ h ∈ G, h.1.trace ≠ 0 ∧ ∀ a : ZMod p, (h.1 - a • (1 : transform_compatible 2 (ZMod p))).det ≠ 0) → G = ⊤

end finite_scale_index.MatrixReduction
