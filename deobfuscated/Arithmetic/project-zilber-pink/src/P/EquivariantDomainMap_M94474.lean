import P.AffineRelationSystem_M94191

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring
open Matrix MvPolynomial Filter Topology Complex
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is Alg_100)
open integral_matrix_polynomial_bound (ValuativeRankOneBounds Frame intermediate_field_of_polynomial_hypotheses)
open analytic_matrix_data (ScaledLaurentMonomialData analytic_at_point)

structure HolomorphicCoordinatePair {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) where
  M : Type
  [exists_bounded_conjugate_fields : Field M]
  [alg : Algebra ℂ M]
  O : complex_coordinate_condition D.n ℝ → Subalgebra ℂ M
  val : complex_coordinate_condition D.n ℝ → M → ℂ
  ξ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] Derivation ℂ M M
  v : Fin K.N → M
  exists_integral_commutator_expansion : ∀ x z a, ξ x (ξ z a) - ξ z (ξ x a) = -ξ (ad D.L ℂ x *ᵥ z) a
  ch : ∀ x a, ξ x a = ∑ p, ξ x (v p) * ξ (K.Bᵀ p) a
  definable_exists_coordinates : ∀ x, let Z := ad D.L M (K.B.map (algebraMap ℂ M) *ᵥ v)
    (fun p => ξ x (v p)) = K.A.map (algebraMap ℂ M) *ᵥ ((1 - Z + (2 : M)⁻¹ • Z ^ 2) *ᵥ (algebraMap ℂ M ∘ x))
  hom : ∀ y ∈ D.X, (∃ ε : O y →ₐ[ℂ] ℂ, ∀ a, ε a = val y a) ∧ (∀ p, v p ∈ O y ∧ val y (v p) = K.cd y p) ∧
    (∀ a, ∃ b ∈ O y, b ≠ 0 ∧ b * a ∈ O y) ∧ ∀ a ∈ O y, (val y a ≠ 0 → a⁻¹ ∈ O y) ∧ (∀ x, ξ x a ∈ O y) ∧
      (∀ᶠ x in 𝓝[D.X] y, a ∈ O x) ∧ analytic_at_point D (val · a) y ∧ ((val · a) =ᶠ[𝓝[D.X] y] 0 → a = 0) ∧
      ∀ w, fderiv ℂ (fun u => val (K.pt u) a) (K.cd y) w = val y (ξ (K.B *ᵥ w) a)
  pull : ∀ g, analytic_on_complex_ball.differential_height_family_condition D g → ∃ π : M ≃ₐ[ℂ] M, ∀ a, (∀ x, ξ x (π a) = π (ξ (g.map ofReal *ᵥ x) a)) ∧
    ∀ y ∈ D.X, (π a ∈ O y ↔ a ∈ O (g *ᵥ y)) ∧ (π a ∈ O y → val y (π a) = val (g *ᵥ y) a)
  valuation_eval_degree_bound : ∀ f ∈ D.affine_pullback_mem, ∀ g ∈ D.affine_pullback_mem, ∃ a, ∀ y ∈ D.X, g y ≠ 0 → a ∈ O y ∧ val y a * g y = f y
  exists_homogeneous_of_bounded_polynomial : ∀ N k, 0 < N → 3 ∣ N → 0 < k → ∀ y ∈ D.X, ∀ a ∈ O y,
    (∀ γ ∈ D.norm_kronecker_eq_mul N, ∀ x ∈ D.X, a ∈ O x → a ∈ O (arithmeticAction_1 γ x) → val (arithmeticAction_1 γ x) a = val x a) → ∃ j f g, D.OrthogonalTripotentDecomposition N (k * j) f ∧
      D.OrthogonalTripotentDecomposition N (k * j) g ∧ g y ≠ 0 ∧ ∀ x ∈ D.X, a ∈ O x → val x a * g x = f x
attribute [instance] HolomorphicCoordinatePair.exists_bounded_conjugate_fields HolomorphicCoordinatePair.alg
def is_admissible_complex_vector (D : IsHypersurfacePresentation) (x : complex_coordinate_condition D.n ℂ) : Prop := ∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ x = 0
section
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} (μ : HolomorphicCoordinatePair K) {n N : ℕ}
def HolomorphicCoordinatePair.ring_lift_compatible (g : transform_compatible D.n ℚ) (π : μ.M ≃ₐ[ℂ] μ.M) : Prop := ∀ a, (∀ x, μ.ξ x (π a) = π (μ.ξ (intermediate_field_of_polynomial_hypotheses g *ᵥ x) a)) ∧
  ∀ y ∈ D.X, (π a ∈ μ.O y ↔ a ∈ μ.O (exists_positive_trace_ratio g *ᵥ y)) ∧ (π a ∈ μ.O y → μ.val y (π a) = μ.val (exists_positive_trace_ratio g *ᵥ y) a)
variable (n) in
structure WeightedAutomorphyFactor where
  t : Fin n → μ.M
  δ : Fin n → Derivation ℂ μ.M μ.M
  dt : ∀ i j, δ i (t j) = if i = j then 1 else 0
  ch : ∀ x a, μ.ξ x a = ∑ b, μ.ξ x (t b) * δ b a
  sp : ∀ b a, δ b a = ∑ p, δ b (μ.v p) * μ.ξ (K.Bᵀ p) a
variable {μ} (c : WeightedAutomorphyFactor μ n)
def WeightedAutomorphyFactor.EquivariantDomainMap (y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧ ∀ b, c.t b ∈ μ.O y ∧ ∀ a ∈ μ.O y, c.δ b a ∈ μ.O y
def WeightedAutomorphyFactor.row (w : List (Fin n)) (b : Fin n) : complex_coordinate_condition D.n μ.M := fun k => w.foldr (c.δ · ·) (μ.ξ (Pi.single k 1) (c.t b))
def WeightedAutomorphyFactor.complex_coordinate_relation_1 (y : complex_coordinate_condition D.n ℝ) (k : ℕ) (x : complex_coordinate_condition D.n ℂ) : Prop := ∀ w b, w.length ≤ k → (μ.val y ∘ c.row w b) ⬝ᵥ x = 0
structure Real {A : Type} [CommRing A] (P : BoundedMatrixComparison A N n) (φ : A →+* μ.M) (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) : Prop where
  co : ∀ b, φ (P.t b) = c.t b ∧ (∀ a, φ (P.d b a) = c.δ b (φ a)) ∧ (φ ∘ P.l b) ᵥ* 𝓔 = c.row [] b ∧
    𝓔.map (c.δ b) = (P.Γ b).map φ * 𝓔
  lie : 𝓔.rank = N ∧ ∀ x, 𝓔 * ad D.L μ.M x = P.ad φ (𝓔 *ᵥ x) * 𝓔
def polynomial_matrix_compatibility {A : Type} [CommRing A] (τ : MvPolynomial (Fin N) ℤ → MvPolynomial (Fin N) A) (φ : A →+* μ.M)
    (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) (E₀ : Matrix (Fin N) (Fin D.n) ℂ) : Prop :=
  ∀ Q ∈ 𝒬, exists_subst_hom_preserving_constant φ 𝓔 (τ Q) = exists_subst_hom_preserving_constant (Int.castRingHom μ.M) (E₀.map (algebraMap ℂ μ.M)) Q
variable (μ) {T : CompatibleLevelOperators} (o : ProjectiveRealization T D) (m : T.PadicComplexRealization)
structure ValuationPreservingRealization (ψ : T.F →+* μ.M) : Prop where
  val : ∀ x a z, Val ⊥ x a z ↔ ψ a ∈ μ.O (o.pr x) ∧ μ.val (o.pr x) (ψ a) = z
  geometric_reduction_of_scalar_tower : ∀ (ι : Type) [Fintype ι] (z : ι → ℂ) (a : ι → T.F), LinearIndependent Alg_100 z → ∑ i, z i • ψ (a i) = 0 → a = 0
  pull : ∀ g π, Int_100 g π → ∃ π', μ.ring_lift_compatible (o.mat g) π' ∧ ∀ a, ψ (π a) = π' (ψ a)
  inv : ∀ x, ∀ a ∈ μ.O (o.pr x), (∀ γ ∈ m.Γ, ∀ π, μ.ring_lift_compatible (o.mat γ) π → π a = a) →
    let S := Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}); ∃ g ∈ S, μ.val (o.pr x) g ≠ 0 ∧ a * g ∈ S
  co : ∀ n (a : ConvexCoordinateChart m n), ∃ c : WeightedAutomorphyFactor μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.GeneratedFunctionAlgebra x → c.EquivariantDomainMap (o.pr x)
  cm : ∀ x, D.complex_matrix_function_condition (o.pr x) → NaturalScalarFamilyCondition x
  norm_kronecker_eq_mul : ∀ γ ∈ m.Γ, ∃ β ∈ D.norm_kronecker_eq_mul 3, o.mat γ = inv_height_bound_iff_mul_mem β
end
def ProductCoordinateModel (D : IsHypersurfacePresentation) (s : ValuativeRankOneBounds) (E₀ : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop :=
  s.m = mollify_support_and_fderiv D.L D.y₀ ∧ Frame s D.y₀ E₀ ∧ E₀ * (-I • D.complex_structure_intertwine D.y₀) = parabolic_conjugation_integrality s ℂ * E₀
def field_tower_derivation_property (Q : ∀ {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} (μ : HolomorphicCoordinatePair K) {n : ℕ}, WeightedAutomorphyFactor μ n → Prop) : Prop := ∀ D K μ n c, @Q D K μ n c
def tagged_matrix_family_condition (Q : ∀ {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (_ : ProjectiveRealization T D) (m : T.PadicComplexRealization) {K : ScaledLaurentMonomialData D} (μ : HolomorphicCoordinatePair K) (_ : T.F →+* μ.M) {n : ℕ} (_ : ConvexCoordinateChart m n),
    WeightedAutomorphyFactor μ n → T.X → Subring T.F → Prop) : Prop := ∀ T D o m K μ ψ n (a : ConvexCoordinateChart m n) (c : WeightedAutomorphyFactor μ n) x L, ValuationPreservingRealization μ o m ψ →
  (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) → (∀ x, a.GeneratedFunctionAlgebra x → c.EquivariantDomainMap (o.pr x)) → a.GeneratedFunctionAlgebra x →
    (∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z) → @Q T D o m K μ ψ n a c x L

def auxiliary_polynomial_data_condition : Prop := ∀ (D : IsHypersurfacePresentation) (K : ScaledLaurentMonomialData D), Nonempty (HolomorphicCoordinatePair K)
def multivariate_polynomial_valuation_condition : Prop := derivation_tower_condition_1 fun {_ D} o m => ∀ (K : ScaledLaurentMonomialData D) (μ : HolomorphicCoordinatePair K), ∃ ψ, ValuationPreservingRealization μ o m ψ
def polynomial_relation_condition_16 : Prop := ∀ (D : IsHypersurfacePresentation) x, (∀ y ∈ D.X, D.pm y *ᵥ x = 0) ∨ (∀ y ∈ D.X, D.exi_101 y *ᵥ x = 0) → is_admissible_complex_vector D x
def absolute_value_bound_statement : Prop := field_tower_derivation_property fun {_ _} μ {n} c => (∀ i j a, c.δ i (c.δ j a) = c.δ j (c.δ i a)) ∧ ∀ n' (c' : WeightedAutomorphyFactor μ n') (B : Subring μ.M),
  (∀ i, (∀ a ∈ B, c.δ i a ∈ B) ∧ ∀ j, c.δ i (c'.t j) ∈ B ∧ c'.δ j (c.t i) ∈ B) → ∀ k (w : Fin k → Fin n') b,
    c'.row (List.ofFn w) b - ∑ u : Fin k → Fin n, ∑ a, ((∏ j, c'.δ (w j) (c.t (u j))) * c.δ a (c'.t b)) • c.row (List.ofFn u) a ∈
      Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a}
def dedekind_ideal_property : Prop := field_tower_derivation_property fun {D _} μ {_} c => (∀ x, is_admissible_complex_vector D x → ∀ w b, c.row w b ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0) ∧ ∀ y, c.EquivariantDomainMap y →
  (∀ x, (c.complex_coordinate_relation_1 y 0 x ↔ D.pm y *ᵥ x = 0) ∧ (c.complex_coordinate_relation_1 y 1 x ↔ is_admissible_complex_vector D (x - D.exi_101 y *ᵥ x)) ∧ (c.complex_coordinate_relation_1 y 2 x ↔ is_admissible_complex_vector D x)) ∧
    ∀ i b, (μ.val y ∘ c.row [i] b) ⬝ᵥ block_mem_lie_algebra_iff y = if i = b then -I else 0
def derivation_stable_subring_condition : Prop := field_tower_derivation_property fun {D _} μ {n} c => ∀ y (B : Subring μ.M), D.complex_matrix_function_condition y → c.EquivariantDomainMap y →
  (∀ a ∈ B, a ∈ μ.O y ∧ IsAlgebraic ℚ (μ.val y a) ∧ (μ.val y a ≠ 0 → a⁻¹ ∈ B) ∧ ∀ i, c.δ i a ∈ B) →
  (∀ α, D.OrderedFamilyIso D α → exists_positive_trace_ratio α *ᵥ y = y → ∃ π, μ.ring_lift_compatible α π ∧ ∀ b, π (c.t b) ∈ B) → ∃ (Ξ : Matrix (Fin D.n) (Fin n) ℂ)
    (G : Matrix (Fin n) (Fin D.n) ℂ), Ξ * G = D.pm y ∧ ∀ w b a, IsAlgebraic ℚ (((μ.val y ∘ c.row w b) ᵥ* Ξ) a)
def eq_zero_of_eventually_vec_mul_eq_zero : Prop := ∀ (D : IsHypersurfacePresentation) (K : ScaledLaurentMonomialData D) (μ : HolomorphicCoordinatePair K) (r : complex_coordinate_condition D.n μ.M), (∀ x, is_admissible_complex_vector D x → r ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0) →
  ∀ y ∈ D.X, (∀ k, r k ∈ μ.O y) → (∀ᶠ x in 𝓝[D.X] y, D.complex_matrix_function_condition x → (μ.val x ∘ r) ᵥ* D.pm x = 0) → r = 0
def theta_valuation_condition : Prop := tagged_matrix_family_condition fun {_ _} _ _ {_} _ ψ {n} _ c _ L => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → ℂ) (f : ι → κ → L)
  (w : κ → List (Fin n)) (b : κ → Fin n), LinearIndependent Alg_100 z → ∑ i, z i • ∑ j, ψ (f i j) • c.row (w j) (b j) = 0 →
    ∀ i, ∑ j, ψ (f i j) • c.row (w j) (b j) = 0
def field_valuation_condition_2 : Prop := tagged_matrix_family_condition fun {_ D} o _ {_} μ ψ {n} _ c x L => ∀ s E₀, ProductCoordinateModel D s E₀ → ∃ (w : Fin s.N → List (Fin n)) (b : Fin s.N → Fin n)
  (r : List (Fin n) → Fin n → complex_coordinate_condition s.N L), ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr x))).rank = s.N ∧ ∀ u a,
    c.row u a = (fun i => ψ (r u a i)) ᵥ* (of fun i => c.row (w i) (b i)) ∧ ∀ i, u.length < (w i).length → r u a i = 0
def product_locus_dimension_bound_1 : Prop := tagged_matrix_family_condition fun {_ D} _ _ {_} _ ψ {n} a c _ L => ∀ s E₀, ProductCoordinateModel D s E₀ → ∃ (P : BoundedMatrixComparison L s.N n), ∃ 𝓔,
  P.AffineRelationSystem ∧ a.BaseChangeCompatibility P ∧ Real c P (ψ.comp L.subtype) 𝓔
def coefficient_data_finite_prime_condition : Prop := ∀ D : IsHypersurfacePresentation, ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l), ∃ ν 𝒬 E₀, HomogeneousMonomialCircuit s H ν 𝒬 ∧ ProductCoordinateModel D s E₀
def universal_height_condition (Q : ∀ (D : IsHypersurfacePresentation) (s : ValuativeRankOneBounds) {l : ℕ}, multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l → Finset (MvPolynomial (Fin s.N) ℤ) → Matrix (Fin s.N) (Fin D.n) ℂ → Prop) :
    Prop := ∀ D s l H ν 𝒬 E₀, HomogeneousMonomialCircuit s H ν 𝒬 → ProductCoordinateModel D s E₀ → @Q D s l H 𝒬 E₀
def differential_integrality_property : Prop := universal_height_condition fun D _ {_} _ 𝒬 E₀ => ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ Q ∈ 𝒬,
  exists_subst_hom_preserving_constant (Int.castRingHom ℂ) (E₀ * analytic_on_complex_ball.local_parameter D γ) Q = exists_subst_hom_preserving_constant (Int.castRingHom ℂ) E₀ Q
def weighted_irreducibility_automorphism_condition : Prop := universal_height_condition fun D s {_} H 𝒬 E₀ => ∀ (K : ScaledLaurentMonomialData D) (μ : HolomorphicCoordinatePair K) (c : WeightedAutomorphyFactor μ s.m) (A : Type) [CommRing A] (P : BoundedMatrixComparison A s.N s.m) φ 𝓔 y
  (ε : A →+* ℂ), P.AffineRelationSystem → Real c P φ 𝓔 → c.EquivariantDomainMap y → (∀ a, φ a ∈ μ.O y ∧ μ.val y (φ a) = ε a) → (∀ i k, 𝓔 i k ∈ μ.O y) ∧
    (∃ g, ∃ k ∈ growth_subalgebra.G H ⊤ (⊤ : Subring ℂ), rational_matrix_algebra_extension_condition P ε g ∧ g * 𝓔.map (μ.val y) = k * E₀) ∧ ∀ g, rational_matrix_algebra_extension_condition P ε g →
      Frame s y (g * 𝓔.map (μ.val y)) ∧ (polynomial_matrix_compatibility P.τ φ 𝓔 𝒬 E₀ →
        (OrderedFamilyIso P 𝒬 ε g ↔ ∃ k ∈ growth_subalgebra.G H ⊤ (⊤ : Subring ℂ), g * 𝓔.map (μ.val y) = k * E₀))
def continuous_analytic_bound_1 : Prop := universal_height_condition fun D s {_} _ 𝒬 E₀ => ∀ T (o : ProjectiveRealization T D) m (K : ScaledLaurentMonomialData D) (μ : HolomorphicCoordinatePair K) ψ (a : ConvexCoordinateChart m s.m) (c : WeightedAutomorphyFactor μ s.m) x
  (L : Subring T.F) (P : BoundedMatrixComparison L s.N s.m) 𝓔, ValuationPreservingRealization μ o m ψ → (∀ x, a.GeneratedFunctionAlgebra x → c.EquivariantDomainMap (o.pr x)) → a.GeneratedFunctionAlgebra x →
    (∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z) → P.AffineRelationSystem → Real c P (ψ.comp L.subtype) 𝓔 → ∃ τ, polynomial_matrix_compatibility τ (ψ.comp L.subtype) 𝓔 𝒬 E₀
def differential_lie_comparison_factorization : Prop := ∀ T D (o : ProjectiveRealization T D) m (K : ScaledLaurentMonomialData D) (μ : HolomorphicCoordinatePair K) ψ N n (a a' : ConvexCoordinateChart m n) (c c' : WeightedAutomorphyFactor μ n) (A A' : Subring T.F)
  (P : BoundedMatrixComparison A N n) (P' : BoundedMatrixComparison A' N n) 𝓔 h_arg_10157 g π π', ValuationPreservingRealization μ o m ψ → P.AffineRelationSystem → P'.AffineRelationSystem → a.BaseChangeCompatibility P → a'.BaseChangeCompatibility P' →
    (∀ b f, ψ (a.d b f) = c.δ b (ψ f) ∧ ψ (a'.d b f) = c'.δ b (ψ f)) → Real c P (ψ.comp A.subtype) 𝓔 →
    Real c' P' (ψ.comp A'.subtype) h_arg_10157 → Int_100 g π → μ.ring_lift_compatible (o.mat g) π' → (∀ f, ψ (π f) = π' (ψ f)) → ∃ e,
      P.DifferentialLieComparison A.subtype P' (π.comp A'.subtype) a.d e ∧ h_arg_10157.map π' * (intermediate_field_of_polynomial_hypotheses (o.mat g)).map (algebraMap ℂ μ.M) = e.map ψ * 𝓔
def multivariate_polynomial_condition_86 : Prop := analytic_matrix_data.monic_division_continuity_condition → fib_100.number_field_elimination_condition → intermediate_field_valuation_bound_6 → intermediate_field_boundedness → finite_matrix_bound → prime_field_principle → affine_relation_differential_bound → etale_solution_specialization_lift → auxiliary_polynomial_data_condition → multivariate_polynomial_valuation_condition → product_locus_dimension_bound_1 → coefficient_data_finite_prime_condition → weighted_irreducibility_automorphism_condition → continuous_analytic_bound_1 → differential_lie_comparison_factorization → fiber_reduction_term

end finite_scale_index.valuation_matrix_subring
