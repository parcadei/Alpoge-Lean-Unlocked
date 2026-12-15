import P.AnalyticParametrization_M78877
import P.LocalModelCompatibility_M34731
import P.EquivariantDomainMap_M94474

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.C
open Matrix MvPolynomial NumberField finite_scale_index finite_scale_index.valuation_matrix_subring
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is Alg_100)
open integral_matrix_polynomial_bound (ValuativeRankOneBounds IntegerRingDomain IsFiniteOrbitCover intermediate_field_of_polynomial_hypotheses)
open analytic_matrix_data (ScaledLaurentMonomialData)
open extended_lie_algebra (LocalEvaluationField BoundedLieFiltration LocalModelCompatibility SelfAdjointLieProjection BoundedThetaHom)
open M (exists_germ_in_orbit smul_mixed_monomial_inl GermExpressionBound integer_exponent_data entrywise_finite_place_sum sequence_index_bound IndependentResidueFamily GeneralPosition_1)

section
variable (R : ℕ) {σ B : Type} [Fintype σ] [CommRing B] (ρ : σ → B)
def HasComplexityBound (a : B) : Prop := ∃ P, PolynomialExpressionBound R P ∧ a = aeval ρ P
def compatible_residue_maps : Prop := Fintype.card σ ≤ R ∧ Subring.closure (Set.range ρ) = ⊤ ∧ bounded_automorphy_condition R fun ξ : σ → ℂ => ∃ x : B →+* ℂ, ξ = x ∘ ρ
def bounded_polynomial_comparison {N n : ℕ} (P : BoundedMatrixComparison B N n) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) : Prop := compatible_residue_maps R ρ ∧
  (∀ b, HasComplexityBound R ρ (P.t b) ∧ (∀ i, HasComplexityBound R ρ (P.d b (ρ i))) ∧ ∀ i, HasComplexityBound R ρ (P.l b i) ∧ ∀ j, HasComplexityBound R ρ (P.Γ b i j)) ∧
  (∀ i, HasComplexityBound R ρ (P.h i) ∧ ∀ j k, HasComplexityBound R ρ (P.c i j k)) ∧ ∀ Q ∈ 𝒬, (P.τ Q).totalDegree ≤ R ∧ ∀ e, HasComplexityBound R ρ ((P.τ Q).coeff e)
end
def polynomial_system_valuation_divisibility (N R : ℕ) {s : ValuativeRankOneBounds} {σ B : Type} [CommRing B] (ρ : σ → B) (P : BoundedMatrixComparison B s.N s.m) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop :=
  ∀ 𝔪 : Ideal B, 𝔪.IsMaximal → (N : B) ∉ 𝔪 → ∃ (U : Type) (_ : CommRing U) (_ : IsDomain U) (ι : B →+* U) (g : transform_compatible s.N U) (n : ℕ)
    (υ : Fin n → U) (q : Ideal U), IsUnit (N : U) ∧ ι.Etale ∧ OrderedFamilyIso P 𝒬 ι g ∧ q.IsPrime ∧ q.comap ι = 𝔪 ∧ compatible_residue_maps R υ ∧ (∀ i, HasComplexityBound R υ (ι (ρ i))) ∧
      ∀ b d a, (∀ j, d (ι (P.t j)) = if b = j then 1 else 0) → PeriodGrowthBounds P ι g d a → (∀ i, HasComplexityBound R υ (d (υ i))) ∧ ∀ i, HasComplexityBound R υ (a i)
def valuative_polynomial_comparison (N₀ : ℕ) {s : ValuativeRankOneBounds} {B : Type} [CommRing B] (P : BoundedMatrixComparison B s.N s.m) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop :=
  ∀ p e : ℕ, p.Prime → ¬ p ∣ N₀ → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (x : B →+* k), (∀ a, x a ^ p ^ e = x a) →
    ∃ (U : Type) (_ : CommRing U) (ι : B →+* U) (g : transform_compatible s.N U) (y : U →+* k), ι.Etale ∧ OrderedFamilyIso P 𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
structure BoundedHomogeneousMonomialCircuit (R : ℕ) (s : ValuativeRankOneBounds) {l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop
    extends HomogeneousMonomialCircuit s H μ 𝒬 where
  sz : projective_point_field_condition s.L R ∧ l ≤ R ∧ (∀ i a, |H.wt i a| ≤ R) ∧ (∀ a, |μ a| ≤ R) ∧ ∀ Q ∈ 𝒬, PolynomialExpressionBound R Q
  out : ∃ S : Finset (transform_compatible s.N ℚ), (∀ δ ∈ S, ∀ i j, is_dependent_over_set R (δ i j)) ∧ ∀ g, Lie.ProductFieldAutomorphism H.L g → ∃ δ ∈ S, ∃ k ∈ growth_subalgebra.G H ⊤ ⊤, g = k * intermediate_field_of_polynomial_hypotheses δ
  lang : ∀ (p e : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → R < p → 0 < e → ∀ g : transform_compatible s.N k, Lie.ProductFieldAutomorphism H.L g →
    Commute g (parabolic_conjugation_integrality s k) → (∀ Q ∈ 𝒬, exists_subst_hom_preserving_constant (Int.castRingHom k) g Q = map (Int.castRingHom k) Q) → ∃ u : transform_compatible s.N k, Lie.ProductFieldAutomorphism H.L u ∧
      Commute u (parabolic_conjugation_integrality s k) ∧ (∀ Q ∈ 𝒬, exists_subst_hom_preserving_constant (Int.castRingHom k) u Q = map (Int.castRingHom k) Q) ∧ u.map (· ^ p ^ e) * g = u
variable (F : ℕ → ℕ)
def representation_family_condition (Q : ∀ (_ : ℕ) {σ B : Type} [Fintype σ] [CommRing B], (σ → B) → Prop) : Prop :=
  ∀ R (σ B : Type) [Fintype σ] [CommRing B] [IsDomain B] [CharZero B] (ρ : σ → B), ContainsSpecialLinear_1 R → compatible_residue_maps R ρ → Q R ρ
def local_valuation_bound_17 : Prop := representation_family_condition fun R _ B _ _ ρ => ∀ (ι : Type) [Fintype ι] (a : ι → B) b, Fintype.card ι ≤ R → (∀ i, HasComplexityBound R ρ (a i)) → HasComplexityBound R ρ b →
  (∀ x : B →+* ℂ, (∀ i, x (a i) = 0) → x b = 0) → ∃ N e : ℕ, 0 < N ∧ N ≤ F R ∧ e ≤ F R ∧ ∃ c : ι → B, (∀ i, HasComplexityBound (F R) ρ (c i)) ∧
    N * b ^ e = ∑ i, c i * a i
def arithmetic_valuation_hypothesis_2 : Prop := representation_family_condition fun R _ B _ _ ρ => ∀ n (t : Fin n → B) (N : ℕ), (∀ b, HasComplexityBound R ρ (t b)) → 0 < N →
  BoundedThetaHom (algebraMap B (Localization.Away (N : B)) ∘ t) → BoundedThetaHom (algebraMap B (Localization.Away ((F R).factorial : B)) ∘ t)
def field_valuation_compatibility : Prop := representation_family_condition fun R _ B _ _ ρ => ∀ (s : ValuativeRankOneBounds) l (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) μ 𝒬 (P : BoundedMatrixComparison B s.N s.m), BoundedHomogeneousMonomialCircuit R s H μ 𝒬 → P.AffineRelationSystem → bounded_polynomial_comparison R ρ P 𝒬 →
  (∀ ε : B →+* ℂ, ∃ g, OrderedFamilyIso P 𝒬 ε g) → BoundedThetaHom (algebraMap B (Localization.Away (R.factorial : B)) ∘ P.t) →
    ∀ N, 0 < N → (F R).factorial ∣ N → valuative_polynomial_comparison N P 𝒬 ∧ polynomial_system_valuation_divisibility N (F N) ρ P 𝒬
def polynomial_system_localization_away : Prop := ∀ R N (s : ValuativeRankOneBounds) (σ B B' : Type) [CommRing B] [CommRing B'] [Algebra B B'] [IsLocalization.Away (N : B) B'] (ρ : σ → B)
  (P : BoundedMatrixComparison B s.N s.m) P' 𝒬, P.bounded_lattice_pairs_of_mem (algebraMap B B') 𝒬 P' → polynomial_system_valuation_divisibility N R ρ P 𝒬 →
    polynomial_system_valuation_divisibility 1 R (algebraMap B B' ∘ ρ) P' 𝒬
def PlaneCurveParametrizationData (R : ℕ) {K : BoundedLieFiltration} (ζ : 𝓞 K) : Prop := is_dependent_over_set R ζ ∧ K = .adjoin ℚ {((ζ : K) : ℂ)}
def number_field_realization_condition : Prop := ∀ R, ContainsSpecialLinear_1 R → ∃ (ζ : 𝓞 (exists_germ_in_orbit R)) (N : ℕ), 0 < N ∧ N ≤ F R ∧ PlaneCurveParametrizationData (F R) ζ ∧
  (∀ z, is_dependent_over_set R z → HasComplexityBound (F R) ![((ζ : exists_germ_in_orbit R) : ℂ), (N : ℂ)⁻¹] z) ∧ (∀ a : 𝓞 (exists_germ_in_orbit R), ((a : exists_germ_in_orbit R) : ℂ) ∈ Subring.closure {((ζ : exists_germ_in_orbit R) : ℂ), (N : ℂ)⁻¹}) ∧
    Ab (F R) fun p V => ∀ a ∈ exists_germ_in_orbit R, V.valuation a < 1 → a / p ∈ V

def rational_matrix_point_condition (D : IsHypersurfacePresentation) (α : transform_compatible D.n ℚ) (y : complex_coordinate_condition D.n ℝ) : Prop := exists_positive_trace_ratio α *ᵥ y = y ∧ ∃ (V : ValuationSubring ℂ) (e : ℂ), e ≠ 0 ∧ V.valuation e < 1 ∧
  LinearMap.range (D.pm y).mulVecLin ≤ ⨆ l, ⨆ _ : V.valuation l = V.valuation e, Module.End.eigenspace (intermediate_field_of_polynomial_hypotheses α).mulVecLin l
section
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {n : ℕ} (c : valuation_matrix_subring.WeightedAutomorphyFactor μ n)
def sum_100 (w : List (Fin n)) (b : Fin n) (w' : List (Fin n)) (b' : Fin n) : μ.M := c.row w b ⬝ᵥ (scaled_mul_mem_filtration D.L μ.M)⁻¹ *ᵥ c.row w' b'
def local_membership_condition (a : μ.M) : Prop := ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ π, μ.ring_lift_compatible (inv_height_bound_iff_mul_mem γ) π → π a = a
end
def ad_invariance_of_arithmetic_invariance : Prop := ∀ (D : IsHypersurfacePresentation) (W : Submodule ℂ (complex_coordinate_condition D.n ℂ)), (∀ x, is_admissible_complex_vector D x → x ∈ W) → (∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ x ∈ W, intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) *ᵥ x ∈ W) →
  ∀ z, ∀ x ∈ W, ad D.L ℂ z *ᵥ x ∈ W
def intermediate_field_continuity_condition_3 : Prop := field_tower_derivation_property fun {D _} μ {n} c => ∀ N α π y (P : BoundedMatrixComparison μ.M N n) (e Z : transform_compatible N μ.M) (w : Fin N → List (Fin n)) (b : Fin N → Fin n),
  D.OrderedFamilyIso D α → rational_matrix_point_condition D α y → μ.ring_lift_compatible α π → c.EquivariantDomainMap y → (∀ i, P.t i = c.t i ∧ local_membership_condition (c.t i) ∧ ∀ a, P.d i a = c.δ i a) →
  (∀ i j, (P.l i j ∈ μ.O y ∧ local_membership_condition (P.l i j)) ∧ ∀ k, P.Γ i j k ∈ μ.O y ∧ local_membership_condition (P.Γ i j k) ∧ e j k ∈ μ.O y ∧ Z j k ∈ μ.O y ∧ local_membership_condition (Z j k)) →
  Z * (of fun i => P.exists_glued_residue_data (w i) (b i)) = 1 → (P.l.map (μ.val y)).rank = n →
  (∀ i, e.map (P.d i) + e * P.Γ i = P.estimate_of_single_depth_weight π.toRingHom (P.d i) * e) → P.l.map π * e = (of fun b i => P.d i (π (P.t b))) * P.l →
    ∀ u a, c.row u a = (P.exists_glued_residue_data u a ᵥ* Z) ᵥ* of fun i => c.row (w i) (b i)
def exists_full_rank_short_word_system : Prop := tagged_matrix_family_condition fun {_ D} o _ {_} μ ψ {n} a c x L => ∀ s E₀, ProductCoordinateModel D s E₀ → ∃ (P : BoundedMatrixComparison L s.N n) (w : Fin s.N → List (Fin n)) (b : Fin s.N → Fin n),
  P.AffineRelationSystem ∧ a.BaseChangeCompatibility P ∧ Real c P (ψ.comp L.subtype) (of fun i => c.row (w i) (b i)) ∧ ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr x))).rank = s.N ∧
    ∀ i, (w i).length ≤ 2 ∧ P.exists_glued_residue_data (w i) (b i) = Pi.single i 1 ∧ (P.h i = 0 ∨ P.h i = -1)
def trace_determinant_and_coordinate_identities : Prop := field_tower_derivation_property fun {D _} μ {n} c => ∀ N (A : Type) [CommRing A] (P : BoundedMatrixComparison A N n) (φ : A →+* μ.M) 𝓔, Real c P φ 𝓔 →
  𝓔 * (scaled_mul_mem_filtration D.L μ.M)⁻¹ * 𝓔ᵀ * (of fun i j => φ (P.c i * P.c j).trace) = 1 ∧
    ∀ b j k, φ ((P.l b ᵥ* P.c j) k) = φ (∑ i, (P.l i k * P.exists_glued_residue_data [i] b j - P.l i j * P.exists_glued_residue_data [i] b k))
def section_evaluation_eq_scaled_power : Prop := derivation_tower_condition_1 fun {T D} o m => ∀ (K : ScaledLaurentMonomialData D) (h : K.N = T.n), ∃ t : ℂ, t ≠ 0 ∧ ∀ I, ∀ y ∈ D.X, T.ev (o.sec y) (m.J I) =
  t * fib_100.exists_auxiliary_polynomial_degree_bound K.toHomogeneousConePresentation (fun i x => T.ev (o.sec x) (m.z (I (i.cast (congrArg (· + 1) h))))) y ^ T.k
abbrev BoundedLatticePairs (n : ℕ) := (Fin 3 → Option (Fin n)) × Fin n
def det_scaled_evaluations_eq_smul {n : ℕ} (u : BoundedLatticePairs n) : List (Fin n) := (List.ofFn u.1).reduceOption
section
variable (R : ℕ) {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (o : ProjectiveRealization T D) (m : T.PadicComplexRealization)
def WeightedIrreducibilityBounds : Prop := D.n ≤ R ∧ entrywise_finite_place_sum m R ∧ ∃ x g, rational_matrix_point_condition D (o.mat g) (o.pr x) ∧ sequence_index_bound m R x ∧ IndependentResidueFamily m R m g
def BoundedCentralizerWitness (ξ : T.X) (ε : T.F →+* ℂ) : Prop := GeneralPosition_1 ξ ∧ ∀ f, Val ⊥ ξ f (ε f)
def LocalAutomorphismCompatibility {n : ℕ} (a : ConvexCoordinateChart m n) (S : T.R → Prop) (f : T.F) : Prop := ∃ e ≤ R, ∃ Φ ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, S Φ ∧
  T.ideal_tuple_condition (e * (T.k * (T.n + 1) + 2)) Φ ∧ T.φ f * T.ι (m.z (a.I 0) * m.J a.I) ^ e = T.ι Φ
end
def bounded_product_principle (Q : ∀ {T : CompatibleLevelOperators} (_ : T.PadicComplexRealization) (_ : ℕ), T.X → (T.F →+* ℂ) → Prop) : Prop := M.differential_certificate_induction fun _ m R => ∀ ξ ε, BoundedCentralizerWitness ξ ε → Q m R ξ ε
def bounded_degree_rational_representation : Prop := bounded_product_principle fun {_} m R ξ ε => ∀ n (a : ConvexCoordinateChart m n) i f, a.GeneratedFunctionAlgebra ξ → ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (ε f) → ArithmeticProjectorData ℂ (F R) (smul_mixed_monomial_inl m ξ) (ε (a.d i f))
def bounded_automorphy_valuation_locus : Prop := bounded_product_principle fun {T} m R ξ ε => ∀ (ι : Type) [Fintype ι] (f : ι → T.F), Fintype.card ι ≤ R → ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (ε ∘ f) →
  ∃ S : (ι → ℂ) → Prop, bounded_automorphy_condition (F R) S ∧ S (ε ∘ f) ∧ ∀ v, S v → ∃ x, ∀ i, Val ⊥ x (f i) (v i)
def witt_weighted_submodule_membership_condition : Prop := bounded_product_principle fun {T} m R ξ ε => ∀ D (o : ProjectiveRealization T D) (K : ScaledLaurentMonomialData D) (μ : HolomorphicCoordinatePair K) ψ n (a a' : ConvexCoordinateChart m n) (c c' : valuation_matrix_subring.WeightedAutomorphyFactor μ n) g π, ValuationPreservingRealization μ o m ψ →
  (∀ b, ψ (a.t b) = c.t b ∧ ψ (a'.t b) = c'.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f) ∧ ψ (a'.d b f) = c'.δ b (ψ f)) → μ.ring_lift_compatible (o.mat g) π →
  IndependentResidueFamily m R m g → a.GeneratedFunctionAlgebra ξ → a'.GeneratedFunctionAlgebra ξ → ∃ κ : BoundedLatticePairs n → BoundedLatticePairs n → T.F, ArithmeticProjectorData ℂ (F R) (smul_mixed_monomial_inl m ξ) (fun u v => ε (κ u v)) ∧
    (∀ x, a.GeneratedFunctionAlgebra x → a'.GeneratedFunctionAlgebra (g • x) → ∀ u v, ∃ z, Val ⊥ x (κ u v) z) ∧ ∀ u, (π ∘ c'.row (det_scaled_evaluations_eq_smul u) u.2) ᵥ* (intermediate_field_of_polynomial_hypotheses (o.mat g)).map (algebraMap ℂ μ.M) =
      ∑ v, ψ (κ u v) • c.row (det_scaled_evaluations_eq_smul v) v.2
def valuative_chart_principle (Q : ∀ {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (_ : ProjectiveRealization T D) (m : T.PadicComplexRealization) (_ : ℕ) (s : ValuativeRankOneBounds) (_ : Matrix (Fin s.N) (Fin D.n) ℂ) {K : ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K}
    (_ : T.F →+* μ.M), ConvexCoordinateChart m s.m → valuation_matrix_subring.WeightedAutomorphyFactor μ s.m → Prop) : Prop := derivation_tower_condition_1 fun {_ D} o m => ∀ R s E₀ (K : ScaledLaurentMonomialData D) (μ : HolomorphicCoordinatePair K) ψ (a : ConvexCoordinateChart m s.m)
  (c : valuation_matrix_subring.WeightedAutomorphyFactor μ s.m), WeightedIrreducibilityBounds R o m → ProductCoordinateModel D s E₀ → ValuationPreservingRealization μ o m ψ → (∃ x, a.GeneratedFunctionAlgebra x) → (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) →
    (∀ x, a.GeneratedFunctionAlgebra x → c.EquivariantDomainMap (o.pr x)) → Q o m R s E₀ ψ a c
def extend_with_witnesses (S : ∀ {T : CompatibleLevelOperators}, T.PadicComplexRealization → ℕ → T.R → Prop) : Prop := valuative_chart_principle fun {_ _} _ m R _ _ _ _ ψ a c => ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 →
  ∃ f, ψ f = sum_100 c w b w' b' ∧ LocalAutomorphismCompatibility (F R) m a (S m (F R)) f
def weierstrass_series_ideal (S : ∀ {T : CompatibleLevelOperators}, T.PadicComplexRealization → ℕ → T.R → Prop) : Prop := valuative_chart_principle fun {_ D} _ m R s E₀ _ μ ψ a c => ∀ l (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) ν 𝒬, BoundedHomogeneousMonomialCircuit R s H ν 𝒬 →
  ∀ (w : Fin s.N → List (Fin s.m)) (b : Fin s.N → Fin s.m), (∀ i, (w i).length ≤ 2) → ∀ Q ∈ 𝒬, ∀ e, ∃ f, LocalAutomorphismCompatibility (F R) m a (S m (F R)) f ∧
    ψ f = (exists_subst_hom_preserving_constant (Int.castRingHom μ.M) (E₀.map (algebraMap ℂ μ.M) * (scaled_mul_mem_filtration D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ) Q).coeff e
def modular_matrix_property_1 : Prop := extend_with_witnesses F (fun _ _ _ => True) ∧ weierstrass_series_ideal F fun _ _ _ => True
def germ_expression_extension_with_witnesses : Prop := extend_with_witnesses F GermExpressionBound
def weierstrass_series_ideal_condition_1 : Prop := weierstrass_series_ideal F GermExpressionBound
def weighted_basis_coordinate_comparison : Prop := derivation_tower_condition_1 fun {T D} o m => ∀ R s l (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) ν 𝒬 E₀ R' (q : Fin 2 → Alg_100), WeightedIrreducibilityBounds R o m → BoundedHomogeneousMonomialCircuit R s H ν 𝒬 → ProductCoordinateModel D s E₀ →
  F R ≤ R' → (∀ i, is_dependent_over_set R' (q i)) → (∀ z, is_dependent_over_set (F R) z → HasComplexityBound R' q z) → ∃ (r : ℕ) (a : Fin r → FermionicVacuumRelations o m H 𝒬 E₀), (∀ x, D.complex_matrix_function_condition (o.pr x) → NaturalScalarFamilyCondition x) ∧
    (∀ i j, WeightedPullbackData (a i) (a j)) ∧ (∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, GermExpressionBound m (F R) (b j)) ∧ m.compare_compatible_matrix_images c ^ k = ∑ j, b j * (a j).u) ∧
    ∀ j, ↑(a j).cs = Set.range q ∧ ∃ ρ : Fin 2 ⊕ Option m.κ → (a j).A, bounded_polynomial_comparison (F R') ρ (a j).P 𝒬 ∧
      (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap Alg_100 T.R (q i))) ∧ ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z ((a j).I 0))

section
variable (R : ℕ) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration}
def FiniteMatrixPresentation {N : ℕ} (g : IntegerRingDomain C s K N) : Prop := ∃ (n : ℕ) (υ : Fin n → g.R) (ζ : 𝓞 K), compatible_residue_maps R υ ∧ PlaneCurveParametrizationData R ζ ∧ HasComplexityBound R υ (g.o ζ) ∧ (∀ l, HasComplexityBound R υ (g.f l)) ∧
  ∀ b, g.t b ∈ Set.range g.f ∧ (∀ i, HasComplexityBound R υ (g.d b (υ i))) ∧ ∀ i, HasComplexityBound R υ (g.A b i)
def local_field_valuation_condition_1 (W : LocalEvaluationField D C s K) : Prop := W.k ≤ R ∧ ∃ ζ, PlaneCurveParametrizationData R ζ ∧ ∀ j, (∀ b, ((W.P j).t b).1 ∈ Set.range (W.f (W.i j))) ∧
  ∃ ρ : Option (Fin (C.r 3)) → W.S j, (∀ i, (ρ i).1 = i.elim (W.κ ζ) (W.f (W.i j))) ∧ polynomial_system_valuation_divisibility 1 R ρ (W.P j) W.𝒬
end
def local_arithmetic_projection_conditions : Prop := derivation_tower_condition_1 fun {T D} o m => ∀ (C : D.LevelIndexedCoordinateFamily) ε R s l (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) ν 𝒬 E₀, Is o 1 C 3 m → scaled_measure_family.ParameterIdentities C o m ε →
  WeightedIrreducibilityBounds R o m → BoundedHomogeneousMonomialCircuit R s H ν 𝒬 → ProductCoordinateModel D s E₀ → is_dependent_over_set R (C.ζ 3) → ∃ R' ≤ F R, ∃ N₀ ≤ F R, R ≤ R' ∧ 0 < N₀ ∧ R.factorial ∣ N₀ ∧
    ∃ (W : LocalEvaluationField D C s (exists_germ_in_orbit R')) (ψ : W.F ≃+* T.F), local_field_valuation_condition_1 (F R) W ∧ LocalModelCompatibility o m ε W ψ ∧
    (∀ p (v : integral_matrix_polynomial_bound.PadicComplexValuation p), p.Prime → ¬ p ∣ N₀ → ∀ a ∈ exists_germ_in_orbit R', v.V.valuation a < 1 → a / p ∈ v.V) ∧
    ∀ G : W.LocalArithmeticCompatibility H N₀ → W.LocalArithmeticCompatibility H N₀, SelfAdjointLieProjection (G · |>.fin) ∧ SelfAdjointLieProjection (G · |>.gen) ∧ SelfAdjointLieProjection (G · |>.local_orbit_comparison) ∧ SelfAdjointLieProjection (G · |>.exists_unique_adic_variable_lift) ∧
      SelfAdjointLieProjection (G · |>.scalar_tower_of_partial_relations) ∧ SelfAdjointLieProjection (G · |>.fr) ∧ SelfAdjointLieProjection (G · |>.analytic_at_orbit_coordinates) ∧ SelfAdjointLieProjection (G · |>.hk)
def exists_finite_orbit_cover_with_presentations : Prop := extended_lie_algebra.uniform_hypersurface_condition fun {_ C s _} W _ _ N => ∀ R, local_field_valuation_condition_1 R W → W.valuation_embedding_condition_2 N → ∃ 𝒢, W.integer_domain_family_condition N 𝒢 ∧ IsFiniteOrbitCover C s 𝒢 ∧ ∀ g ∈ 𝒢, FiniteMatrixPresentation R g

end PolynomialMethods.C
