import P.WittCoordinateLift_M30652

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralValuations
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators

section
variable {Ω : Type} [Field Ω] (K L : Subfield Ω) (w : ValuationSubring Ω)
def PolynomialGrowthFiltration (N : ℕ) : Prop := K ≤ L ∧ ∃ b : Fin N → Ω, ∀ y ∈ L, y ∈ Submodule.span K (Set.range b)
def satisfies_local_ideal_condition (π : Ω) : Prop := π ∈ K ∧ π ≠ 0 ∧ w.valuation π < 1 ∧ (∀ a ∈ K, w.valuation a < 1 → w.valuation a ≤ w.valuation π) ∧
  ∀ y, ∃ j : ℕ, π ^ j * y ∈ w
def compatible_level_coordinates {f : ℕ} (x : Fin f → Ω) : Prop := (∀ i, x i ∈ L ∧ x i ∈ w) ∧ ∀ c : Fin f → Ω, (∀ i, c i ∈ K ∧ c i ∈ w) →
  w.valuation (∑ i, c i * x i) < 1 → ∀ i, w.valuation (c i) < 1
def measure_regular_on (p : ℕ) (π : Ω) {ι : Type} (t : ι → Ω) : Prop := (∀ y ∈ L, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
  (∀ y ∈ L, y ∈ w → ∃ a ∈ K, w.valuation (y ^ p - a) < 1) ∧ ∃ b, ∀ a ∈ K, 1 ≤ w.valuation (t b - a)
end
def signed_level_compact_cover_criterion : Prop := ∀ (Ω : Type) [Field Ω] (S : Subring Ω) (w : ValuationSubring Ω) (P : Polynomial Ω) y, (∀ i, P.coeff i ∈ S ∧
  P.coeff i ∈ w) → (∃ i, w.valuation (P.coeff i) = 1) → P.eval y = 0 → y ∈ w → ∃ s ∈ Subring.closure (insert y (S : Set Ω)),
    w.valuation s = 1 ∧ ∀ O : ValuationSubring Ω, (∀ i, P.coeff i ∈ O) → s ∈ O ∧ s * y ∈ O
def ControlledDifferentialFactorization : Prop := ∀ (Ω : Type) [Field Ω] (K L : Subfield Ω) N, PolynomialGrowthFiltration K L N → ∀ (r : ℕ) (w : Fin r → ValuationSubring Ω)
  (f : Fin r → ℕ) (x : ∀ i, Fin (f i) → Ω), (∀ i j, ∀ a ∈ K, a ∈ w i → a ∈ w j) →
  (∀ i j, (∀ y ∈ L, y ∈ w i ↔ y ∈ w j) → i = j) → (∀ i, compatible_level_coordinates K L (w i) (x i)) → ∑ i, f i ≤ N
def bounded_integer_quantification_condition : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (K L : Subfield Ω) w π N, PolynomialGrowthFiltration K L N → satisfies_local_ideal_condition K w π → ∀ θ : Ω →+ Ω,
  (∀ a ∈ L, ∀ b ∈ L, a ∈ w → b ∈ w → θ (a * b) - a * θ b - b * θ a ∈ w) → (∀ a ∈ K, a ∈ w → θ a ∈ w) →
    ∃ C : ℕ, ∀ y ∈ L, y ∈ w → π ^ C * θ y ∈ w
def valued_field_tower_condition_1 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (K L : Subfield Ω) w π (p : ℕ), p.Prime → PolynomialGrowthFiltration K L (p + 1) → satisfies_local_ideal_condition K w π →
  w.valuation p < 1 → ∀ (r : ℕ) (D : Fin r → Derivation ℤ Ω Ω) (t : Fin r → Ω), (∀ i, D i π = 0 ∧ t i ∈ L ∧ t i ∈ w ∧
    ∀ a ∈ K, a ∈ w → D i a ∈ w) → w.valuation (p * (of fun i b => D i (t b)).det) ≤ 1 ∧
  (w.valuation (p * (of fun i b => D i (t b)).det) = 1 → measure_regular_on K L w p π t ∧ ∀ P : MvPolynomial (Fin r) ℤ,
    w.valuation (MvPolynomial.aeval t P) < 1 → ∀ μ, (p : ℤ) ∣ P.coeff μ)

variable {T : CompatibleLevelOperators} (m m' : T.PadicComplexRealization) (V : ValuationSubring ℂ)
abbrev FiniteRelationWitnesses := Fin (T.n + 1) → m.κ
abbrev ZeroFreePolydisc (T : CompatibleLevelOperators) (R : Type) := MvPowerSeries (Fin (T.n + 1)) R
def PairedRepresentationBounds (p : ℕ) : Prop := p.Prime ∧ ∃ K π s, m.matrix_abs_value K ∧ m.Num_100 V K π s p
def transfer_derivation_bounds (c : m.κ →₀ ℕ) (I : FiniteRelationWitnesses m) : T.R := m.compare_compatible_matrix_images c * (m.z (I 0) * m.J I)
def relation_witness_compatible (x : T.X) (I : FiniteRelationWitnesses m) (τ : T.R →ₐ[Alg_100] ZeroFreePolydisc T ℂ) : Prop :=
  (∀ f, constantCoeff (τ f) = T.ev x f) ∧ ∀ b, τ (m.z (I b)) = C (T.ev x (m.z (I b))) + X b
def CompatibleRingLift {σ : Type} (F : MvPowerSeries σ ℂ) : Prop := ∀ a, coeff a F ∈ V
def WeightedIrreducibilityBounds {σ : Type} (F : MvPowerSeries σ ℂ) : Prop := ∀ a, V.valuation (coeff a F) < 1
def valuation_relation_condition (x : T.X) (I : FiniteRelationWitnesses m) (τ : T.R →ₐ[Alg_100] ZeroFreePolydisc T ℂ) : Prop :=
  m.WittCoordinateLift V x ∧ (∃ c ∈ m.χ, V.valuation (T.ev x (transfer_derivation_bounds m c I)) = 1) ∧ relation_witness_compatible m x I τ
def Int_100 (s : ℂˣ) (g : T.G) (Φ : T.R ≃ₐ[Alg_100] T.R) : Prop := ∀ x f, T.ev x (Φ f) = T.ev (s • g • x) f
def bilinear_operation_bound (Φ : T.R ≃ₐ[Alg_100] T.R) (w : ValuationSubring T.Ω) : ValuationSubring T.Ω := w.comap (T.ext Φ.toRingEquiv).toRingHom
def AffineLieMorphism (T : CompatibleLevelOperators) (K : IntermediateField ℚ ℂ) (u : Set T.R) : Subfield T.Ω := .closure (T.ι '' ((T.algebraic_relation_of_cofinite_specializations ⊤ K : Set T.R) ∪ u))
abbrev common_zero_iff_of_span_eq (T : CompatibleLevelOperators) (a : Alg_100) : T.Ω := T.ι (algebraMap Alg_100 T.R a)
def RationalMatrixFamilyBounds (P : IntermediateField ℚ ℂ → Alg_100 → Prop) : Prop := ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
  FiniteDimensional ℚ K → ∀ π : Alg_100, π.1 ∈ K → π ≠ 0 → V.valuation π.1 < 1 → (∀ a ∈ K, V.valuation a < 1 → a / π.1 ∈ V) → P K π
def bounded_product_principle (P : ∀ (T : CompatibleLevelOperators) (_ : T.PadicComplexRealization), ValuationSubring ℂ → ℕ → Prop) : Prop := ∀ T m V p, PairedRepresentationBounds m V p → P T m V p

def exists_adjoint_weight_projector : Prop := ∀ T : CompatibleLevelOperators, (∀ f, (∀ x, T.ev x f = 0) → f = 0) ∧ (∃ γ : T.R →ₐ[Alg_100] Polynomial T.R,
  ∀ f x (s : ℂˣ), (γ f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f) ∧ ∀ (s : ℂˣ) (g : T.G), s.1 ∈ Alg_100 → ∃ Φ, Int_100 s g Φ
def weighted_residue_transform : Prop := bounded_product_principle fun T m V p => (∃ w, m.ValuationIntegralityCriterion V w) ∧ (∀ f : T.R, (∃ j : ℕ, IsIntegral (m.A V ⊤) (p ^ j * f)) ∧
    ((∀ w, m.ValuationIntegralityCriterion V w → T.ι f ∈ w) → IsIntegral (m.A V ⊤) f) ∧ (IsIntegral (m.A V ⊤) f → ∃ N : ℕ,
      ∀ w, m.ValuationIntegralityCriterion V w → w.valuation (T.ι f) < 1 → w.valuation (T.ι f) ^ N ≤ w.valuation p)) ∧
  ∀ w, m.ValuationIntegralityCriterion V w → ∀ y, ∃ c : Alg_100, w.valuation y = w.valuation (common_zero_iff_of_span_eq T c)
def product_locus_dimension_bound_1 : Prop := bounded_product_principle fun _ m V p => ∀ (L : Type) [Field L] (χ : m.A V ⊤ →+* L) (y : Fin (_ + 1) → m.A V ⊤) (I : FiniteRelationWitnesses m),
  (∀ b, (y b).1 = m.z (I b)) → (∀ a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤, χ a = 0) → (∀ P : MvPolynomial _ ℤ, χ (MvPolynomial.aeval y P) = 0 →
    ∀ μ, (p : ℤ) ∣ P.coeff μ) → ∀ a, χ a = 0 → a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤
def threshold_subspace_1 : Prop := bounded_product_principle fun T m V _ => ∀ c ∈ m.χ, ∀ I (M : Type) [AddCommGroup M],
  (∀ [Module T.R M] (δ : T.R →+ M), (∀ f g, δ (f * g) = f • δ g + g • δ f) → (∀ a, δ (algebraMap Alg_100 T.R a) = 0) →
    (∀ b, δ (m.z (I b)) = 0) → ∀ f, ∃ N : ℕ, transfer_derivation_bounds m c I ^ N • δ f = 0) ∧
  ∀ [Module (m.A V ⊤) M] (δ : m.A V ⊤ →+ M), (∀ f g, δ (f * g) = f • δ g + g • δ f) →
    (∀ a, a.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤ ∨ a.1 ∈ Set.range (m.z ∘ I) → δ a = 0) → ∀ f h : m.A V ⊤, h.1 = transfer_derivation_bounds m c I → ∃ N : ℕ, h ^ N • δ f = 0
structure EvenAutomorphicFunctionConditions (c : m.κ →₀ ℕ) (I : FiniteRelationWitnesses m) (Θ : T.Ω →+* ZeroFreePolydisc T T.Ω) : Prop where
  c0 : ∀ y, constantCoeff (Θ y) = y
  cs : ∀ a, Θ (common_zero_iff_of_span_eq T a) = C (common_zero_iff_of_span_eq T a)
  co : ∀ b, Θ (T.ι (m.z (I b))) = C (T.ι (m.z (I b))) + X b
  reg : ∀ f a, ∃ (N : ℕ) (g : T.R), T.ι (transfer_derivation_bounds m c I ^ N) * coeff a (Θ (T.ι f)) = T.ι g ∧ (f ∈ m.A V ⊤ → g ∈ m.A V ⊤)
  ev : ∀ x, T.ev x (transfer_derivation_bounds m c I) ≠ 0 → ∃ τ, relation_witness_compatible m x I τ ∧ ∀ f a h g, T.ι h * coeff a (Θ (T.ι f)) = T.ι g →
    T.ev x h * coeff a (τ f) = T.ev x g
def polynomial_group_condition : Prop := bounded_product_principle fun _ m V _ => ∀ c ∈ m.χ, ∀ I, transfer_derivation_bounds m c I ≠ 0 → ∃ Θ, EvenAutomorphicFunctionConditions m V c I Θ
def parabolic_automorphism_condition : Prop := bounded_product_principle fun T m _ _ => ∀ c ∈ m.χ, ∀ x I τ, T.ev x (transfer_derivation_bounds m c I) ≠ 0 → relation_witness_compatible m x I τ → ∀ (r : ℕ)
  (σ : T.R →ₐ[Alg_100] MvPowerSeries (Fin r) ℂ), (∀ f, constantCoeff (σ f) = T.ev x f) →
    ∀ f, σ f = subst (fun b => σ (m.z (I b)) - C (T.ev x (m.z (I b)))) (τ f)
def ratio_data_of_finite_fiber_images : Prop := bounded_product_principle fun _ m V _ => ∀ x, (m.WittCoordinateLift V x → ∃ I τ, valuation_relation_condition m V x I τ) ∧ ∀ I τ, valuation_relation_condition m V x I τ →
  ∀ a : m.A V ⊤, CompatibleRingLift V (τ a.1) ∧ (WeightedIrreducibilityBounds V (τ a.1) ↔ a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤)
def polynomial_boundedness : Prop := ∀ (T : CompatibleLevelOperators) (m m' : T.PadicComplexRealization) s g Φ s' g' Φ' (a a' : Alg_100), T.measure_compatibility → Int_100 s g Φ → Int_100 s' g' Φ' → a.1 = s.1 → a'.1 = s'.1 →
  ∀ (I : FiniteRelationWitnesses m) (I' : FiniteRelationWitnesses m') (D : Fin (T.n + 1) → Derivation ℤ T.Ω T.Ω), (of fun i b => D i (T.ι (Φ (m.z (I b))))) = 1 →
    common_zero_iff_of_span_eq T a * T.ι (Φ' (m'.J I')) = common_zero_iff_of_span_eq T a' * T.ι (Φ (m.J I)) * (of fun i b => D i (T.ι (Φ' (m'.z (I' b))))).det ^ T.k
def multivariate_polynomial_condition_14 : Prop := (∀ (T : CompatibleLevelOperators) V (p : ℕ) P, p.Prime → V.valuation p < 1 → RationalMatrixFamilyBounds V P → ∀ (r : ℕ) (u : Fin r → Set T.R) (y : Fin r → T.Ω),
    (∀ i, y i ∈ AffineLieMorphism T ⊤ (u i)) → ∃ K π, P K π ∧ ∀ i, y i ∈ AffineLieMorphism T K (u i)) ∧
  bounded_product_principle fun T m V _ => ∀ A ∈ T.Op, ∀ u ⊆ T.exists_base_coordinates_of_galois_stable_line A, u.Finite → RationalMatrixFamilyBounds V fun K π =>
    PolynomialGrowthFiltration (AffineLieMorphism T K (.range m.z)) (AffineLieMorphism T K (.range m.z ∪ u)) (A.relIndex m.Γ) ∧
      ∀ w, m.ValuationIntegralityCriterion V w → satisfies_local_ideal_condition (AffineLieMorphism T K (.range m.z)) w (common_zero_iff_of_span_eq T π) ∧ ∀ y ∈ AffineLieMorphism T K (.range m.z), y ∈ w →
        ∃ a b : m.A V ⊤, b ∉ m.map_aeval_eq_zero_of_ker_le V ⊤ ∧ y * T.ι b.1 = T.ι a.1

end finite_scale_index.IntegralValuations
