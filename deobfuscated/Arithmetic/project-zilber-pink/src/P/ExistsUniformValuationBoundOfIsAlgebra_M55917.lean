import P.BoundedCoefficientFamily_M75164

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.multivariate_polynomial_analytic_hypothesis
open Matrix Complex IsHypersurfacePresentation

structure Pad_200 (p : ℕ) where
  ν : AbsoluteValue ℂ ℝ
  σ : ℂ ≃+* ℂ
  nonarchimedean_sum_le_one_mul : IsNonarchimedean ν
  hp : p.Prime ∧ ν p = (p : ℝ)⁻¹
  fr : ∀ a, ν (σ a) = ν a ∧ (ν a ≤ 1 → ν (σ a - a ^ p) < 1)
variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {p n : ℕ} (v : Pad_200 p)
def exists_positive_trace_ratio (α : transform_compatible n ℚ) : transform_compatible n ℝ := α.map Rat.cast
def pairing_condition_of_abs_det_le (A : transform_compatible n ℤ) : transform_compatible n ℚ := A.map Int.cast
def polynomial_ideal_point_set_condition (N : ℕ) (α : transform_compatible n ℚ) : Prop := 0 < N ∧ α.det ≠ 0 ∧ ∃ A B, pairing_condition_of_abs_det_le A = (N : ℚ) • α ∧ pairing_condition_of_abs_det_le B = (N : ℚ) • α⁻¹
def Eqv (p M : ℕ) (α β : transform_compatible n ℚ) : Prop := ∃ (j : ℕ) (A : transform_compatible n ℤ), (p : ℚ) ^ j • (α - β) = (M : ℚ) • pairing_condition_of_abs_det_le A
def Ari_100 (p M : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ M.Coprime p
def sum_sq_norm_inner_matrix_mul_vec_eq (y : complex_coordinate_condition D.n ℝ) : ℝ := ⨆ i, v.ν (C.θ 3 y i)
def Num_100 (y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧ (∃ T ∈ C.𝒯 3, v.ν (∏ i ∈ T, C.θ 3 y i) = sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ T.card) ∧
  ∀ τ : ℂ ≃+* ℂ, (∀ a, v.ν (τ a) = v.ν a) → ∀ i j, τ (C.θ 3 y i / C.θ 3 y j) = C.θ 3 y i / C.θ 3 y j
def CommonFormallyEtaleHypersurfaceChart (M κ : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) : Prop := f ∈ D.affine_pullback_mem ∧ (∀ y ∈ D.X, v.ν (f y) ≤ sum_sq_norm_inner_matrix_mul_vec_eq C v y ^ κ) ∧
  ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ y ∈ D.X, ∀ s : ℂ, C.θ 3 (arithmeticAction_1 γ y) = s • C.θ 3 y → f (arithmeticAction_1 γ y) = s ^ κ * f y
def valuation_neighborhood_condition (D : IsHypersurfacePresentation) (f : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) (m : ℕ) : Prop :=
  Asymptotics.IsBigO (nhdsWithin y D.X) f fun x => ‖x - y‖ ^ m
def SiegelGeneratorStep (E M : ℕ) (y₀ y₁ : complex_coordinate_condition D.n ℝ) : Prop := ∀ κ m f, CommonFormallyEtaleHypersurfaceChart C v M κ f → valuation_neighborhood_condition D f y₀ m → ∃ (α : transform_compatible D.n ℚ) (j : ℕ),
  D.Hom D α ∧ p ^ j ≤ E ∧ polynomial_ideal_point_set_condition (p ^ j) α ∧ Eqv p M α 1 ∧
    v.ν (f (exists_positive_trace_ratio α *ᵥ y₁)) ≤ sum_sq_norm_inner_matrix_mul_vec_eq C v (exists_positive_trace_ratio α *ᵥ y₁) ^ κ * (p : ℝ) ^ ((E * κ : ℝ) - m / E)
structure ProjectiveBoxChart (y : complex_coordinate_condition D.n ℝ) (γ : ℕ → transform_compatible D.n ℤ) (c E e : ℕ) (x : complex_coordinate_condition D.n ℝ) (w : ℕ → matrix_transformation_group D.n) (𝔱 : RootCorootAxioms D.n)
    (δ₀ δ : transform_compatible D.n ℚ) : Prop where
  tor : D.SmallRangeSequence 𝔱 x ∧ (∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧ ∀ a, a ∈ 𝔱 ↔ δ₀ *ᵥ a = a
  reg : D.Hom D δ₀ ∧ ∃ N ≤ E, polynomial_ideal_point_set_condition N δ₀
  cyclotomic_exponents_compatible : ∀ M, Ari_100 p M → w M ∈ D.norm_kronecker_eq_mul 3 ∧ ∀ M', Ari_100 p M' → M ∣ M' → ConjugatePeriodLattice M (w M).1 (w M').1
  frob : 0 < e ∧ e ≤ E ∧ D.Hom D δ ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧ (∃ N ≤ E, polynomial_ideal_point_set_condition N δ) ∧ polynomial_ideal_point_set_condition (p ^ E) (δ ^ e) ∧
    ∀ M, Ari_100 p M → Eqv p M (pairing_condition_of_abs_det_le (w M).1 * δ ^ e) (pairing_condition_of_abs_det_le (γ M ^ (c * e) * (w M).1))
  step : ∀ M, Ari_100 p M → SiegelGeneratorStep C v E M y (arithmeticAction_1 (w M) x) ∧ SiegelGeneratorStep C v E M (arithmeticAction_1 (w M) x) y
  fix : ∀ M, Ari_100 p M → ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ 𝔱 → ∀ i, (M : ℤ) ∣ (γ M *ᵥ (w M).1 *ᵥ a - (w M).1 *ᵥ a) i
def Sub (p E : ℕ) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (y x : complex_coordinate_condition D.n ℝ) (γ : ℕ → transform_compatible D.n ℤ) (w : ℕ → matrix_transformation_group D.n) (𝔱 : RootCorootAxioms D.n) : Prop :=
  x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y ∧ 𝔱 ≤ U ∧ (∀ M, Ari_100 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, pairing_condition_of_abs_det_le (w M).1 *ᵥ a ∈ U) ∧
  ∀ (N : ℕ) (g : transform_compatible D.n ℚ), Ari_100 p N → D.Hom D g → g *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t → polynomial_ideal_point_set_condition N g → (∃ A, pairing_condition_of_abs_det_le (γ (N ^ 2)) * g = g * pairing_condition_of_abs_det_le A) →
    Set.encard {Λ : Set (transform_compatible D.n ℚ) | ∃ (s : transform_compatible D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ polynomial_ideal_point_set_condition d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : transform_compatible D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * pairing_condition_of_abs_det_le (w (N ^ 2))⁻¹.1 * g * pairing_condition_of_abs_det_le A}} ≤ E
def EquivariantDomainMap (γ : ℕ → transform_compatible D.n ℤ) (t : complex_coordinate_condition D.n ℤ) : Prop := ∃ m : ℕ, ∀ a b : complex_coordinate_condition D.n ℤ, ∀ j : ℕ, ad D.L ℤ t *ᵥ a = 0 →
  ad D.L ℤ t *ᵥ b = 0 → (∀ i, (3 : ℤ) ^ (j + m) ∣ (γ (3 ^ (j + m)) *ᵥ a - a) i ∧ (3 : ℤ) ^ (j + m) ∣ (γ (3 ^ (j + m)) *ᵥ b - b) i) →
    ∀ i, (3 : ℤ) ^ j ∣ (ad D.L ℤ a *ᵥ b) i
def matrix_sequence_congruence (p E : ℕ) (γ : ℕ → transform_compatible D.n ℤ) (w : ℕ → matrix_transformation_group D.n) (δ : transform_compatible D.n ℚ) : Prop :=
  (number_field_extension_condition_17 → ∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, polynomial_ideal_point_set_condition (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧
  ∀ (N : ℕ) (g : transform_compatible D.n ℚ), Ari_100 p N → D.Hom D g → polynomial_ideal_point_set_condition N g → (∃ A, pairing_condition_of_abs_det_le (γ (N ^ 2)) * g = g * pairing_condition_of_abs_det_le A) →
    Set.encard {Λ : Set (transform_compatible D.n ℚ) | ∃ s ∈ Algebra.adjoin ℚ {δ}, ∃ d : ℕ, D.Hom D s ∧ d.Coprime N ∧ polynomial_ideal_point_set_condition d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : transform_compatible D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * pairing_condition_of_abs_det_le (w (N ^ 2))⁻¹.1 * g * pairing_condition_of_abs_det_le A}} ≤ E
def exists_monic_division_degree_bound (c p : ℕ) : ℕ := c * p ^ c * ∏ i ∈ Finset.Icc 1 c, (p ^ i - 1) ^ c
def theta_presentation_condition (P : IsHypersurfacePresentation → Prop) (S : DerivationEmbeddingInvariance) : Prop := ∀ D, P D → ∃ (c : ℕ) (ζ : ℂ), 0 < c ∧ IsAlgebraic ℚ ζ ∧
  ∀ p (v : Pad_200 p) y γ, c < p → v.σ ζ = ζ → Num_100 (S.C D) v y → (S.C D).GaloisLevelCompatibility v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, ProjectiveBoxChart (S.C D) v y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ exists_monic_division_degree_bound c p ∧ matrix_sequence_congruence p (p ^ c) γ w δ
def theta_presentation_condition_1 (P : IsHypersurfacePresentation → Prop) (S : DerivationEmbeddingInvariance) : Prop := number_field_extension_condition_17 → ∀ D, P D → ∃ c : ℕ, 0 < c ∧ ∀ y k η U (t : complex_coordinate_condition D.n ℤ) (B : ℕ), (S.C D).GeneratedFunctionAlgebra k y →
  (S.C D).arithmetic_point_condition k y η → D.SmallRangeSequence U y → D.subalgebra_compatibility U B → (∀ i, |t i| ≤ B) → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ U → (∀ a ∈ U, ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) *ᵥ a = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c ∧ Module.finrank ℚ k₁ ≤ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧
    ∀ p (v : Pad_200 p) γ, ¬ p ∣ r → (∀ a ∈ k ⊔ k₁, v.σ a = a) → (S.C D).GaloisLevelCompatibility v.σ y y γ → EquivariantDomainMap γ t →
      ∃ E e x w 𝔱 δ₀ δ, ProjectiveBoxChart (S.C D) v y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ exists_monic_division_degree_bound c p ∧ (E : ℝ) ≤ (X + p) ^ c ∧ Sub p E U t y x γ w 𝔱
def even_theta_valuation_condition_2 (S : DerivationEmbeddingInvariance) : Prop := ∀ D y k, (S.C D).GeneratedFunctionAlgebra k y → ∀ l (v : Pad_200 l), ∃ (s : ℕ) (Z : Fin s → complex_coordinate_condition D.n ℂ) (g : transform_compatible D.n ℂ),
  (∀ i, Z i ∈ Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set (D.subobject_of_weighted_submodule y) : Set (complex_coordinate_condition D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℂ,
    (∀ σ u, (∀ a ∈ k, σ a = a) → (S.C D).GaloisLevelCompatibility σ y y u → Filter.Tendsto
      (fun j => v.ν (MvPolynomial.eval (fun i => (u (l ^ j) i.1 i.2 : ℂ)) Q)) Filter.atTop (nhds 0)) →
    ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval
      (fun i => (g * (1 + (z - 1) • D.exi_101 y + (z⁻¹ - 1) • D.pm y) * g⁻¹) i.1 i.2) Q = 0

structure WeightedLieBasis (n l : ℕ) where
  L : IntegralLieBracket n
  wt : Fin n → Fin l → ℤ
  transfer_invariant_valuation_predicate : ∀ i j k, L.c i k j ≠ 0 → wt k = wt i + wt j
  one : ∀ i j, wt i = wt j → wt i ≠ 0 → i = j
  is_cartan_of_double_bracket : ∀ i j, wt i = 0 → ad L ℤ (Pi.single i 1) *ᵥ Pi.single j 1 ∈ Submodule.span ℤ {Pi.single j (1 : ℤ)}
variable {l : ℕ} (H : WeightedLieBasis n l) {R : Type} [CommRing R]
def WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic (lam : Fin l → ℤ) (ϖ : Rˣ) : transform_compatible n R := diagonal fun i => ((ϖ ^ (H.wt i ⬝ᵥ lam) : Rˣ) : R)
def WeightedLieBasis.K (A : Subring R) : Submonoid (transform_compatible n R) := Submonoid.closure {g | (∃ (lam : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧ u⁻¹.1 ∈ A ∧
  g = H.exists_uniform_valuation_bound_of_is_algebraic lam u) ∨ ∃ i, H.wt i ≠ 0 ∧ ∃ a ∈ A, ∃ h, 2 * h = 1 ∧
    g = 1 + a • ad H.L R (Pi.single i 1) + (h * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2}
def WeightedLieBasis.NumberFieldApproximationData (A : Subring R) (μ : Fin l → ℤ) (ϖ : Rˣ) (b : transform_compatible n R) : Prop :=
  ∃ k ∈ H.K A, ∃ k' ∈ H.K A, b = k * H.exists_uniform_valuation_bound_of_is_algebraic μ ϖ * k'
def paired_principal_open_realization : Prop := ∀ n l (H : WeightedLieBasis n l) (μ : Fin l → ℤ), (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → (∀ i, ad H.L ℤ (Pi.single i 1) ^ 3 = 0 ∨
    H.wt i = 0) → (scaled_mul_mem_filtration H.L ℚ).det ≠ 0 → ∃ c : ℕ, ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ) (hϖ : ϖ.1 ∈ O),
  IsLocalRing.maximalIdeal O = Ideal.span {⟨ϖ.1, hϖ⟩} → IsNoetherianRing O → IsUnit (c.factorial : O) →
  ∀ lam b, H.NumberFieldApproximationData O.toSubring μ ϖ b → H.NumberFieldApproximationData O.toSubring μ ϖ (H.exists_uniform_valuation_bound_of_is_algebraic (-lam) ϖ * b * H.exists_uniform_valuation_bound_of_is_algebraic lam ϖ) →
    ∃ B : transform_compatible n (Polynomial F), (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = b ∧
      (B.map (Polynomial.eval 1)).IsDiag ∧ let A := (Polynomial.mapRingHom O.subtype).range
      let π := Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ
      H.NumberFieldApproximationData A μ π B ∧ H.NumberFieldApproximationData A μ π (H.exists_uniform_valuation_bound_of_is_algebraic (-lam) π * B * H.exists_uniform_valuation_bound_of_is_algebraic lam π)

end finite_scale_index.multivariate_polynomial_analytic_hypothesis
