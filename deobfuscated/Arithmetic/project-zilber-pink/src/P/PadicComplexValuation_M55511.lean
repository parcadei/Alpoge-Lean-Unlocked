import P.SquareCornerBounds_M61624
import P.MapAevalEqZeroOfKerLe_M21020

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix NumberField
open L (SurjectiveParabolicLieEndomorphism)
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
open E (Equ_100 embedded_point_condition)
open indexed_polynomial_row (satisfies_polynomial_system_1 BoundedCentralizerWitness padic_presentation_condition Gal_100 LieFactorIsomorphism MonodromySubspaceConditions map_aeval_eq_zero_of_ker_le scaled_matrix_product_expansion)
open polynomial_differentiation_condition_1 (com_124)
open W (valuative_differential_condition)

section
variable {n n' : ℕ} (L : IntegralLieBracket n) (L' : IntegralLieBracket n') {K : Type} [Field K]
structure EquivariantProjection (T : Submodule K (complex_coordinate_condition n K)) where
  m : ℕ
  z : Fin m → complex_coordinate_condition n K
  π : Fin m → transform_compatible n K
  α : Fin m → complex_coordinate_condition n K →ₗ[K] K
  polynomial_family_relation_of_det_bound : Fin m → Fin m
  A : Fin m → Fin m → ℤ
  dec : ∀ y, y - ∑ i, π i *ᵥ y ∈ T ∧ ∀ i, π i *ᵥ y ∈ Submodule.span K {z i}
  proj_comp_smul_add : ∀ i, z i ≠ 0 ∧ π i *ᵥ z i = z i ∧ (∀ j, j ≠ i → π j *ᵥ z i = 0) ∧ ∀ s ∈ T, π i *ᵥ s = 0
  isolate_weight_component : ∀ s ∈ T, (∀ s' ∈ T, ad L K s *ᵥ s' = 0) ∧ ∀ i, ad L K s *ᵥ z i = α i s • z i ∧ α (polynomial_family_relation_of_det_bound i) s = -α i s
  inj : ∀ i j, (∀ s ∈ T, α i s = α j s) → i = j
  co : ∀ i, ad L K (z i) *ᵥ z (polynomial_family_relation_of_det_bound i) ∈ T ∧ A i i = 2 ∧ ∀ j, α j (ad L K (z i) *ᵥ z (polynomial_family_relation_of_det_bound i)) = A i j ∧ |A i j| ≤ n
def WeightedIrreducibilityBounds (e : transform_compatible n K) : Prop := e * e = e ∧ eᵀ * scaled_mul_mem_filtration L K = scaled_mul_mem_filtration L K * e ∧ (∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) ∧
  (∃ a, ad L K (e *ᵥ a) * e ≠ 0) ∧ ∀ V ≤ LinearMap.range e.mulVecLin, (∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V) →
    V = ⊥ ∨ V = LinearMap.range e.mulVecLin
def ZeroFreePolydisc (e : transform_compatible n K) (e' : transform_compatible n' K) (ψ : Matrix (Fin n') (Fin n) K) : Prop := WeightedIrreducibilityBounds L e ∧ WeightedIrreducibilityBounds L' e' ∧ ψ * e = ψ ∧
  LinearMap.range ψ.mulVecLin = LinearMap.range e'.mulVecLin ∧ ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ
variable {L} {T T' : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T) (v : Val K)
def EquivariantProjection.c (i : Fin R.m) : complex_coordinate_condition n K := ad L K (R.z i) *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)
def EquivariantProjection.EvenHeightInequalities (e : transform_compatible n K) : Prop := (∀ s ∈ T, ad L K s * e = e * ad L K s) ∧ (∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.polynomial_family_relation_of_det_bound i →
  ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0) ∧ 2 ≤ Module.finrank K ↥(LinearMap.range e.mulVecLin ⊓ T)
def EquivariantProjection.PairedRepresentationBounds (φ : Matrix (Fin n') (Fin n) K) (b : ℝ) : Prop := ∀ i y s, 0 ≤ s → Ari_100 v s (φ *ᵥ y) → Ari_100 v (b * s) (φ *ᵥ R.π i *ᵥ y)
def EquivariantProjection.PlaneCurveParametrizationData (e : transform_compatible n K) (φ : Matrix (Fin n') (Fin n) K) (b : ℝ) : Prop := (∀ i, e *ᵥ R.z i = R.z i → ∀ j k,
  v.ν ((φ *ᵥ R.z i) j) * v.ν ((φ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) k) ≤ b) ∧
  ∀ s ∈ T, ∀ r, 0 ≤ r → (∀ i, e *ᵥ R.z i = R.z i → v.ν (R.α i s) ≤ r) → Ari_100 v (b * r) (φ *ᵥ e *ᵥ s)
variable (L)
def Is (e : transform_compatible n K) (ψ : Matrix (Fin n') (Fin n) K) (𝒜 : Subgroup (GL (Fin n) K)) : Prop := 𝒜 ≤ bounded_linear_family L v 1 ⊓ smooth_mollifier_commutator_deriv_bound {e} ∧
  ∀ g ∈ 𝒜, ∀ y s, Ari_100 v s (ψ *ᵥ y) → Ari_100 v s (ψ *ᵥ g.1 *ᵥ y)
def WeightFiltrationSplitting (c : ℕ) (e : transform_compatible n K) (ψ : Matrix (Fin n') (Fin n) K) (T : Submodule K (complex_coordinate_condition n K)) (a : complex_coordinate_condition n K) : Prop :=
  a ∈ T ∧ a ≠ 0 ∧ e *ᵥ a = a ∧ IntegralMatrixRealization L c a ∧ ∀ σ : K ≃+* K, (∀ x, v.ν (σ x) = v.ν x) → e.map σ = e → ψ.map σ = ψ →
    (∀ s, σ ∘ s ∈ T ↔ s ∈ T) → σ ∘ a = a
variable {L} [CharZero K] (R' : EquivariantProjection L T')
structure BoundedMatrixComparison (c : ℕ) (b : ℝ) (e : transform_compatible n K) (e' : transform_compatible n' K) (ψ : Matrix (Fin n') (Fin n) K) : Prop where
  ok : AffineRelationSystem L v c b ∧ AffineRelationSystem L' v c b
  zero_free_polydisc_iff_ring_bifiltration : ZeroFreePolydisc L L' e e' ψ ∧ R.EvenHeightInequalities e ∧ R'.EvenHeightInequalities e
  norm_sq_mul_pow_le_sum_of_squares : SeparatingLevelCoordinates v b e ∧ SeparatingLevelCoordinates v b e' ∧ (∀ i, SeparatingLevelCoordinates v b (R.π i)) ∧ (∀ i, SeparatingLevelCoordinates v b (R'.π i)) ∧ R.PairedRepresentationBounds v ψ b ∧ R'.PairedRepresentationBounds v ψ b
structure LocalConjugateCompatibility (T' : Submodule K (complex_coordinate_condition n K)) (c : ℕ) (e : transform_compatible n K) (μ h x E F hw : complex_coordinate_condition n K) (B : Prop) : Prop where
  ty : SelfAdjointLieProjection L c e h x E F B
  mem : h ∈ T ∧ x ∈ T ∧ E ∈ Set.range R.z ∧ F ∈ Set.range R.z ∧ (x - e *ᵥ x = μ - e *ᵥ μ ∨ e *ᵥ x = x)
  w : hw ∈ T' ∧ e *ᵥ hw = hw ∧ hw ≠ 0 ∧ IntegralMatrixRealization L c hw
variable (L) in
def EtaleSolution (T : Submodule K (complex_coordinate_condition n K)) (c : ℕ) (e : transform_compatible n K) (ψ : Matrix (Fin n') (Fin n) K) (h hw : complex_coordinate_condition n K) (r : ℝ) : Prop :=
  (∀ i, SquareCornerBounds v r (lo L hw i) (lo L h i) ∧ SquareCornerBounds v r (lo L h i) (lo L hw i)) ∧ (∃ a, WeightFiltrationSplitting L v c e ψ T a) ∧
  ∀ 𝒜, Is L v e ψ 𝒜 → (preserves_product_and_polynomial L v h r).relIndex 𝒜 ≠ 0 ∧ (preserves_product_and_polynomial L v h r).relIndex 𝒜 ≤ (2 * c + 1) ^ n
end

def differential_regularity : Prop := ∀ n n' (L : IntegralLieBracket n) (L' : IntegralLieBracket n') (K : Type) [Field K] [CharZero K] T (R : EquivariantProjection L T) (e : transform_compatible n K) e' ψ,
  (scaled_mul_mem_filtration L K).det ≠ 0 → (scaled_mul_mem_filtration L' K).det ≠ 0 → ZeroFreePolydisc L L' e e' ψ → R.EvenHeightInequalities e → (∀ a, e *ᵥ a = a → ψ *ᵥ a = 0 → a = 0) ∧
  (∃ q q' : ℕ, 0 < q ∧ q ≤ 4 * n ∧ 0 < q' ∧ q' ≤ n' ^ 3 ∧ ∀ a b, (q : K) * (ψ *ᵥ a) ⬝ᵥ scaled_mul_mem_filtration L' K *ᵥ ψ *ᵥ b =
    q' * (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace) ∧ (∀ s ∈ T, e *ᵥ s ∈ T) ∧ ∀ i, (e *ᵥ R.z i = R.z i ∨ e *ᵥ R.z i = 0) ∧
    ((∀ s ∈ T, R.α i (e *ᵥ s) = 0) → ad L K (R.z i) * e = 0) ∧ (e *ᵥ R.z i = R.z i → e *ᵥ R.z (R.polynomial_family_relation_of_det_bound i) = R.z (R.polynomial_family_relation_of_det_bound i) ∧
      IntegralMatrixRealization L 2 (R.c i) ∧ ∀ j, j ≠ i → j ≠ R.polynomial_family_relation_of_det_bound i → |R.A i j| ≤ 1)
def derivation_bound_principle (P : ℕ → ℕ → ∀ {n n' : ℕ} {L : IntegralLieBracket n} (_ : IntegralLieBracket n') {K : Type} [Field K] [CharZero K] {T T' : Submodule K (complex_coordinate_condition n K)},
    EquivariantProjection L T → EquivariantProjection L T' → Val K → ℝ → transform_compatible n K → Matrix (Fin n') (Fin n) K → Prop) : Prop := ∀ n n', ∃ c₀, ∀ c, c₀ ≤ c → ∃ C,
  ∀ (L : IntegralLieBracket n) (L' : IntegralLieBracket n') (K : Type) [Field K] [CharZero K] T T' (R : EquivariantProjection L T) (R' : EquivariantProjection L T') (v : Val K) b e e' ψ,
    BoundedMatrixComparison L' R v R' c b e e' ψ → P c C L' R R' v b e ψ
def uniform_transform_bound_3 : Prop := derivation_bound_principle fun c C _ _ L _ _ _ _ T _ R _ v b e ψ => R.PlaneCurveParametrizationData v e ψ (b ^ C) ∧ R.PlaneCurveParametrizationData v e e (b ^ C) ∧
  ∀ a ∈ T, IntegralMatrixRealization L c a → Ari_100 v (b ^ C) a
def number_field_scalar_condition_1 : Prop := derivation_bound_principle fun c C _ _ L _ _ _ _ T T' _ _ v b e ψ => ∀ i j, b ^ C < v.ν (ψ i j) → ∃ a r, WeightFiltrationSplitting L v c e ψ T a ∧ 0 < r ∧
  r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ let V := LinearMap.range e.mulVecLin
  let Q := fun a' => ∃ u u', PeriodIsogenyData L v c V a r u ∧ PeriodIsogenyData L v c V (-a) (b ^ C) u' ∧ a' = (u * u').1 *ᵥ a
  (∃ a' ∈ T', Q a') ∧ ∀ 𝒜, Is L v e ψ 𝒜 → ∀ g ∈ 𝒜, Q (g.1 *ᵥ a)
def local_conjugate_weight_compatibility : Prop := ∀ n, ∃ c₀, ∀ c, c₀ ≤ c → ∀ (L : IntegralLieBracket n) (K : Type) [Field K] [CharZero K] T (R : EquivariantProjection L T) (e : transform_compatible n K) μ a,
  (scaled_mul_mem_filtration L K).det ≠ 0 → WeightedIrreducibilityBounds L e → R.EvenHeightInequalities e → μ ∈ T → IntegralMatrixRealization L 1 μ → e *ᵥ μ ≠ 0 → a ∈ T → a ≠ 0 → e *ᵥ a = a → IntegralMatrixRealization L c a →
  ∃ h x E F B, LocalConjugateCompatibility R T c e μ h x E F h B ∧ ∀ i, ∀ y ∈ wt L a i, e *ᵥ y = y → (i = 0 → y ∈ wt L h 0) ∧ (i ≤ 0 → y ∈ lo L h 0)
def field_valuation_hypothesis : Prop := derivation_bound_principle fun c C _ _ L _ _ _ _ T T' R _ v b e ψ => ∀ μ ∈ T, IntegralMatrixRealization L 1 μ → e *ᵥ μ ≠ 0 → ∀ i j, b ^ C < v.ν (ψ i j) →
  ∃ h x E F hw B r, LocalConjugateCompatibility R T' c e μ h x E F hw B ∧ 0 < r ∧ r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ EtaleSolution L v T c e ψ h hw r

structure PadicComplexValuation (l : ℕ) [Fact l.Prime] extends Val ℂ where
  κ : ℚ_[l] →+* ℂ
  nm : ∀ a, ν (κ a) = ‖a‖
  iso : ∀ σ : ℂ ≃+* ℂ, (∀ a, σ (κ a) = κ a) → ∀ z, ν (σ z) = ν z
  fix : ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ a, σ (κ a) = κ a) → σ z = z) → z ∈ κ.range
  exists_alg_equiv_of_fixed_values : ∀ (σ : ℂ ≃+* ℂ) (F : Equ_100), FiniteDimensional ℚ F → (∀ z ∈ F, ν (σ z) < 1 ↔ ν z < 1) →
    ∃ ρ : ℂ ≃+* ℂ, (∀ a, ρ (κ a) = κ a) ∧ ∀ z ∈ F, ρ z = σ z
def PadicComplexValuation.DirectSumDecomposition {l : ℕ} [Fact l.Prime] (v : PadicComplexValuation l) (σ : ℂ ≃+* ℂ) : Prop := ∀ a, σ (v.κ a) = v.κ a
def characters_agree_on_domain (F : Equ_100) (σ τ : ℂ ≃+* ℂ) : Prop := ∀ z ∈ F, σ z = τ z
def kernel_generator_valuation_condition_1 : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (PadicComplexValuation l) ∧ (∀ (v : Val ℂ) z, IsIntegral ℤ z → v.ν z ≤ 1) ∧
  ∀ (d a : ℕ) (z : ℂ), (minpoly ℚ z).natDegree ≤ d → IsIntegral ℤ ((l : ℂ) ^ (a + 1) * z) → ¬ IsIntegral ℤ ((l : ℂ) ^ a * z) →
    ∃ v : PadicComplexValuation l, (l : ℝ) ^ (a + 1) ≤ v.ν z ^ (2 * d)
def intermediate_field_comparison_2 : Prop := ∀ (F : Equ_100) [NumberField F] (ξ : F) (s : ℚ) (R : ℝ), ξ ≠ 0 → s ≠ 0 → (∀ τ : F →+* ℂ, ‖τ ξ‖ ≤ R) →
  (∀ (l : ℕ) [Fact l.Prime], ∃ v : PadicComplexValuation l, ∏ τ : F →+* ℂ, v.ν (τ ξ) ≤ ‖(s : ℚ_[l])‖) → |(s : ℝ)| ≤ R ^ Module.finrank ℚ F
def encard_unit_conjugates_le_divisor_bound : Prop := ∀ d, ∃ c : ℕ, ∀ (F : Equ_100) [NumberField F] (N : ℕ), Module.finrank ℚ F ≤ d → 0 < N →
  {χ : ℂ | χ ∈ F ∧ IsIntegral ℤ (N * χ) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ χ‖ = 1}.encard ≤ (c * N.divisors.card ^ c : ℕ)
def scalar_extension_property : Prop := ∃ c : ℕ, ∀ f, ∃ F : Equ_100, FiniteDimensional ℚ F ∧ f ≤ Module.finrank ℚ F ∧
  (∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z) ∧ ∀ (l : ℕ) [Fact l.Prime] (v : PadicComplexValuation l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧
    ∀ σ, v.DirectSumDecomposition σ → ∃ τ ∈ s, characters_agree_on_domain F σ τ
def scalar_extension_hypothesis : Prop := ∀ d, ∃ c : ℕ, ∀ (F K : Equ_100) [NumberField F] [NumberField K] (S : Set ℂ) (H : ℕ), Module.finrank ℚ F ≤ d →
  F = IntermediateField.adjoin ℚ S → K ≤ F → (∀ z ∈ S, IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H) → (discr K).natAbs ≤ (H + 2) ^ c
def polynomial_method_condition : Prop := ∀ d, ∃ c : ℕ, ∀ (F : Equ_100) [NumberField F] (q : ℕ) (𝓛 : Finset Nat.Primes) (a : Nat.Primes → ℕ)
  (v : ∀ l : Nat.Primes, PadicComplexValuation l), Module.finrank ℚ F ≤ d → 0 < q → (∀ l ∈ 𝓛, ¬ l.1 ∣ q) → ∃ (π : ℂ) (m : ℕ), π ∈ F ∧ 0 < m ∧
    m ≤ (q + (discr F).natAbs + 2) ^ c ∧ m.Coprime q ∧ IsIntegral ℤ ((π - 1) / q) ∧ ∀ l (σ : ℂ ≃+* ℂ) (k : ℕ),
      (k = a l ∧ l ∈ 𝓛 ∧ ∃ ρ, (v l).DirectSumDecomposition ρ ∧ characters_agree_on_domain F σ ρ) ∨ (k = 0 ∧ ¬ (l ∈ 𝓛 ∧ ∃ ρ, (v l).DirectSumDecomposition ρ ∧ characters_agree_on_domain F σ ρ)) →
        (v l).ν m ≤ (v l).ν (σ π) * l.1 ^ k ∧ (v l).ν (σ π) * l.1 ^ k ≤ 1
def polynomial_scale_condition : Prop := ∀ k : ℕ, ∃ c : ℕ, ∀ N : ℕ, 0 < N → N.divisors.card ^ k ≤ c * N ∧ 2 ^ N.primeFactors.card ≤ N.divisors.card

def inv_smul_labelled_row_array {a b : Type} (q : ℕ) (A : Matrix a b ℂ) : Prop := ∀ i, satisfies_polynomial_system_1 (((q : ℂ) • A) i)
def matrix_defined_over_coordinates {a b : Type} (F : Equ_100) (A : Matrix a b ℂ) : Prop := ∀ i j, A i j ∈ F
structure ArithmeticProjectorData {D : IsHypersurfacePresentation} (x : complex_coordinate_condition D.n ℝ) {𝔱 : RootCorootAxioms D.n} (δ : transform_compatible D.n ℚ) (R : EquivariantProjection D.L (exists_uniform_bound_of_small_sq_integral 𝔱)) (F : Equ_100) (q : ℕ) : Prop where
  pt : D.SmallRangeSequence 𝔱 x ∧ 0 < q ∧ Lie.complex_matrix_function_condition F
  pr : ∀ i, R.π i ∈ Algebra.adjoin ℂ {com_124 δ} ∧ inv_smul_labelled_row_array q (R.π i) ∧ matrix_defined_over_coordinates F (R.π i) ∧ (∀ j, R.z i j ∈ F) ∧
    (R.π i).map star = R.π (R.polynomial_family_relation_of_det_bound i) ∧ ∀ σ : ℂ ≃+* ℂ, ∃ j, (R.π i).map σ = R.π j
  transfer_invariant_valuation_predicate : ∀ c, ∀ a ∈ exists_uniform_bound_of_small_sq_integral 𝔱, IntegralMatrixRealization D.L c a → star a = -a ∧ ∀ j, a j ∈ F
def hypersurface_size_condition : Prop := ∀ D : IsHypersurfacePresentation, valuative_differential_condition D → ∃ c : ℕ, ∀ y U t (E : ℕ) x 𝔱 δ, Gal_100 D y U t E x 𝔱 δ → ∃ (R : EquivariantProjection D.L (exists_uniform_bound_of_small_sq_integral 𝔱)) (q : ℕ),
  q ≤ (E + 2) ^ c ∧ ArithmeticProjectorData x δ R (.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) q ∧ (minpoly ℚ δ).natDegree ≤ D.n ∧
    ∀ χ ∈ (minpoly ℚ δ).rootSet ℂ, IsIntegral ℤ (q * χ) ∧ ‖χ‖ = 1
structure PrimitiveIdempotentData (D : IsHypersurfacePresentation) (U 𝔱 : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (e ε : transform_compatible D.n ℂ) (μ : complex_coordinate_condition D.n ℂ) (w : GL (Fin D.n) ℂ) (q : ℕ) : Prop where
  fa : ε * ε = ε ∧ ε * e = e ∧ ε ∈ exists_common_valuation_denominator D.L ℂ ∧ ∀ ω ∈ exists_common_valuation_denominator D.L ℂ, ∃ z : ℂ, ε * ω = z • ε
  mu : μ ∈ exists_uniform_bound_of_small_sq_integral 𝔱 ∧ ε *ᵥ μ = μ ∧ IntegralMatrixRealization D.L 1 μ ∧ e *ᵥ μ ≠ 0 ∧ μ - e *ᵥ μ ∈ exists_uniform_bound_of_small_sq_integral (scaled_matrix_product_expansion D U t) ∧ scaled_matrix_product_expansion D U t ≤ 𝔱
  ww : w ∈ G D.L ℂ ∧ w.1 * e = e ∧ (∀ a ∈ exists_uniform_bound_of_small_sq_integral 𝔱, w ∈ projection_sum_smul_eq_self a) ∧ 0 < q ∧ inv_smul_labelled_row_array q w.1 ∧ inv_smul_labelled_row_array q w⁻¹.1 ∧
    (∀ σ : ℂ ≃+* ℂ, e.map σ = e → w.1.map σ = w.1) ∧ ∀ k ∈ G D.L ℂ, (k ∈ smooth_mollifier_commutator_deriv_bound {e} → (∀ a ∈ exists_uniform_bound_of_small_sq_integral (scaled_matrix_product_expansion D U t), k ∈ projection_sum_smul_eq_self a) → k ∈ smooth_mollifier_commutator_deriv_bound {w.1}) ∧
      ∀ a, a ≠ 0 → e *ᵥ a = a → k ∈ smooth_mollifier_commutator_deriv_bound {w.1} ⊓ projection_sum_smul_eq_self a → k ∈ smooth_mollifier_commutator_deriv_bound {e}
def sized_field_descent_condition : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y U t (B E q : ℕ) e x 𝔱 δ (R : EquivariantProjection D.L (exists_uniform_bound_of_small_sq_integral 𝔱)) F, BoundedCentralizerWitness D y U t B → padic_presentation_condition D U e →
  Gal_100 D y U t E x 𝔱 δ → ArithmeticProjectorData x δ R F q → R.EvenHeightInequalities e ∧ matrix_defined_over_coordinates F e ∧ e.map star = e ∧ ∃ ε μ w q', q' ≤ (B + q + 2) ^ c ∧ PrimitiveIdempotentData D U 𝔱 t e ε μ w q'
def sized_presentation_condition : Prop := ∀ D D' : IsHypersurfacePresentation, ∃ (c : ℕ) (F₀ : Equ_100), FiniteDimensional ℚ F₀ ∧ (∀ z ∈ F₀, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F₀ ∧ star z = z) ∧
  ∀ y y' U U' β e e' ψ (N N' : ℕ), D.ultrafilter_bounded U y → D'.ultrafilter_bounded U' y' → LieFactorIsomorphism ψ U U' β e e' → D.subalgebra_compatibility (map_aeval_eq_zero_of_ker_le D U) N → D'.subalgebra_compatibility (map_aeval_eq_zero_of_ker_le D' U') N' →
    ZeroFreePolydisc D.L D'.L e e' ψ ∧ (∀ σ : ℂ ≃+* ℂ, characters_agree_on_domain F₀ σ (.refl ℂ) → e.map σ = e → ψ.map σ = ψ) ∧ ∀ T (R : EquivariantProjection D.L T), R.EvenHeightInequalities e →
      0 < c ∧ inv_smul_labelled_row_array (c * N ^ 2) e ∧ inv_smul_labelled_row_array (c * N' ^ 2) e'
end finite_scale_index.finitary_prime_condition
