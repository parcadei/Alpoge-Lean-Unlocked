import P.WittCoordinateLift_M30652
import P.InvariantPolynomialCorrespondence_M99124
import P.OrthogonalMatrixSplitting_M54230

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring
open Matrix MvPolynomial Filter Topology
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is Alg_100)
open integral_matrix_polynomial_bound (ValuativeRankOneBounds Frame scaled_matrix_condition RingBifiltration intermediate_field_of_polynomial_hypotheses)

section
variable {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] {N N' n : ℕ}
def matrix_relation_combine (c : Fin N → transform_compatible N A) (x : complex_coordinate_condition N A) : transform_compatible N A := ∑ i, x i • c i
def Lie (c : Fin N → transform_compatible N A) : Prop := (∀ i j k, c i k j = -c j k i) ∧ ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k
def exists_subst_hom_preserving_constant (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) : MvPolynomial (Fin N') B :=
  eval₂ (C.comp φ) (g.map C *ᵥ X) Q
variable (A N n) in
structure BoundedMatrixComparison where
  t : Fin n → A
  d : Fin n → Derivation ℤ A A
  c : Fin N → transform_compatible N A
  h : complex_coordinate_condition N A
  Γ : Fin n → transform_compatible N A
  l : Matrix (Fin n) (Fin N) A
  τ : MvPolynomial (Fin N) ℤ → MvPolynomial (Fin N) A
namespace BoundedMatrixComparison
variable (P : BoundedMatrixComparison A N n) (φ : A →+* B)
def ad (x : complex_coordinate_condition N B) : transform_compatible N B := matrix_relation_combine (fun i => (P.c i).map φ) x
def exists_glued_residue_data (w : List (Fin n)) (b : Fin n) : complex_coordinate_condition N A := w.foldr (fun i r => P.d i ∘ r + r ᵥ* P.Γ i) (P.l b)
def estimate_of_single_depth_weight (d : Derivation ℤ B B) : transform_compatible N B := ∑ j, d (φ (P.t j)) • (P.Γ j).map φ
def val_166 (d : Derivation ℤ B B) : Prop := ∀ a, d (φ a) = ∑ j, d (φ (P.t j)) * φ (P.d j a)
structure AffineRelationSystem : Prop where
  dt : ∀ i j, P.d i (P.t j) = (if i = j then 1 else 0) ∧ ∀ a, P.d i (P.d j a) = P.d j (P.d i a)
  lie : Lie P.c
  transfer_invariant_valuation_predicate : matrix_relation_combine P.c P.h ^ 3 = matrix_relation_combine P.c P.h ∧ P.l * matrix_relation_combine P.c P.h = -P.l
  aev_100 : ∀ i j, P.Γ i * P.c j - P.c j * P.Γ i = (P.c j).map (P.d i) + matrix_relation_combine P.c ((P.Γ i)ᵀ j)
  is_algebraic_of_forall_valuation_subrings : ∀ i j, (P.Γ j).map (P.d i) - (P.Γ i).map (P.d j) = P.Γ i * P.Γ j - P.Γ j * P.Γ i
  translated_coordinate_estimate : ∀ i b, P.exists_glued_residue_data [i] b ⬝ᵥ P.h = if i = b then -1 else 0
  gen : Submodule.span A {r | ∃ w b, r = P.exists_glued_residue_data w b} = ⊤
structure DifferentialLieComparison (P' : BoundedMatrixComparison A' N n) (φ' : A' →+* B) (D : Fin n → Derivation ℤ B B) (c : transform_compatible N B) : Prop where
  ext : ∀ i, (∀ a, D i (φ a) = φ (P.d i a)) ∧ P'.val_166 φ' (D i)
  lie : IsUnit c ∧ ∀ x, c * P.ad φ x = P'.ad φ' (c *ᵥ x) * c
  adjoint_sub_eq_smul_imaginary_unit : P'.ad φ' (φ' ∘ P'.h) *ᵥ (c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h
  flat : ∀ i, c.map (D i) + c * (P.Γ i).map φ = P'.estimate_of_single_depth_weight φ' (D i) * c
  jac : P'.l.map φ' * c = (of fun b i => D i (φ' (P'.t b))) * P.l.map φ
def bounded_lattice_pairs_of_mem (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) (P' : BoundedMatrixComparison B N n) : Prop := P'.h = φ ∘ P.h ∧ P'.l = P.l.map φ ∧
  (∀ i, P'.c i = (P.c i).map φ) ∧ (∀ Q ∈ 𝒬, P'.τ Q = MvPolynomial.map φ (P.τ Q)) ∧
    ∀ i, P'.t i = φ (P.t i) ∧ P'.Γ i = (P.Γ i).map φ ∧ ∀ a, P'.d i (φ a) = φ (P.d i a)
end BoundedMatrixComparison
def parabolic_conjugation_integrality (s : ValuativeRankOneBounds) (B : Type) [CommRing B] : transform_compatible s.N B := diagonal fun a => ((s.w a : ℕ) : B) - 1
variable {s : ValuativeRankOneBounds} (P : BoundedMatrixComparison A s.N n) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (φ : A →+* B) (g : transform_compatible s.N B)
def rational_matrix_algebra_extension_condition : Prop := IsUnit g ∧ (∀ x, g * P.ad φ x = ad s.L B (g *ᵥ x) * g) ∧ g * P.ad φ (φ ∘ P.h) = parabolic_conjugation_integrality s B * g
def OrderedFamilyIso : Prop := rational_matrix_algebra_extension_condition P φ g ∧ ∀ Q ∈ 𝒬, exists_subst_hom_preserving_constant (Int.castRingHom B) g Q = MvPolynomial.map φ (P.τ Q)
def PeriodGrowthBounds (d : Derivation ℤ B B) (a : complex_coordinate_condition s.N B) : Prop := P.val_166 φ d ∧ g.map d + g * P.estimate_of_single_depth_weight φ d = ad s.L B a * g
def analytic_differential_condition_99 : Prop := ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p e : ℕ, p.Prime → ¬ p ∣ N₀ → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
  (x : A →+* k), (∀ a, x a ^ p ^ e = x a) → ∃ (R : Type) (_ : CommRing R) (ι : A →+* R) (g : transform_compatible s.N R) (y : R →+* k),
    ι.Etale ∧ OrderedFamilyIso P 𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
end
def PeriodIsogenyData (s : ValuativeRankOneBounds) (B : Type) [CommRing B] : Prop := IsUnit (2 : B) ∧ IsUnit (scaled_mul_mem_filtration s.L B).det
def derivation_bound_principle (Q : ∀ (s : ValuativeRankOneBounds) {A B : Type} [CommRing A] [CommRing B], BoundedMatrixComparison A s.N s.m → (A →+* B) → Prop) : Prop :=
  ∀ (s : ValuativeRankOneBounds) (A B : Type) [CommRing A] [CommRing B] (P : BoundedMatrixComparison A s.N s.m) (φ : A →+* B), P.AffineRelationSystem → PeriodIsogenyData s B → Q s P φ
def affine_relation_analytic_derivative_condition : Prop := derivation_bound_principle fun s {_ B} _ _ P φ => ∀ (I : Ideal B) (g : transform_compatible s.N B), I * I = ⊥ →
  rational_matrix_algebra_extension_condition P ((Ideal.Quotient.mk I).comp φ) (g.map (Ideal.Quotient.mk I)) → ∃ g', rational_matrix_algebra_extension_condition P φ g' ∧ ∀ i j, (g' - g) i j ∈ I
def cocharacter_continuation_condition : Prop := derivation_bound_principle fun s {_ B} _ _ P φ => ∀ g, rational_matrix_algebra_extension_condition P φ g → (∀ d, P.val_166 φ d → ∃! a, PeriodGrowthBounds P φ g d a) ∧
  (∀ d d' a a', PeriodGrowthBounds P φ g d a → PeriodGrowthBounds P φ g d' a' → (∀ b, d (d' b) = d' (d b)) → d ∘ a' - d' ∘ a = ad s.L B a *ᵥ a') ∧
  ∀ (d : Fin s.m → Derivation ℤ B B) (a : Fin s.m → complex_coordinate_condition s.N B), (∀ i, PeriodGrowthBounds P φ g (d i) (a i)) →
    IsUnit (of fun i j => d i (φ (P.t j))).det → IsUnit (of fun i j => a i (s.low j).1).det
def analytic_differential_condition_17 : Prop := ∀ (s : ValuativeRankOneBounds) (A A' B R : Type) [CommRing A] [CommRing A'] [CommRing B] [CommRing R] (P : BoundedMatrixComparison A s.N s.m)
  (P' : BoundedMatrixComparison A' s.N s.m) φ φ' D (c : transform_compatible s.N B) (β : B →+* R) g g', PeriodIsogenyData s R → P.DifferentialLieComparison φ P' φ' D c → rational_matrix_algebra_extension_condition P (β.comp φ) g →
    rational_matrix_algebra_extension_condition P' (β.comp φ') g' → RingBifiltration (g' * c.map β * g⁻¹) ∧ scaled_matrix_condition s 1 (g' * c.map β * g⁻¹) ∧ ∀ d a a', PeriodGrowthBounds P (β.comp φ) g d a →
      PeriodGrowthBounds P' (β.comp φ') g' d a' → (∀ b, d (β b) = ∑ j, d (β (φ (P.t j))) * β (D j b)) →
        (g' * c.map β * g⁻¹).map d + g' * c.map β * g⁻¹ * ad s.L R a = ad s.L R a' * (g' * c.map β * g⁻¹)
def intermediate_field_valuation_bound_6 : Prop := ∀ (N n : ℕ) (A A' B : Type) [CommRing A] [CommRing A'] [CommRing B] (P : BoundedMatrixComparison A N n) (P' : BoundedMatrixComparison A' N n) φ φ' D
  (c : transform_compatible N B) (J : transform_compatible n B), P.AffineRelationSystem → P'.AffineRelationSystem → P.DifferentialLieComparison φ P' φ' D c → (of fun b i => D i (φ' (P'.t b))) * J = 1 →
    (∀ c', P.DifferentialLieComparison φ P' φ' D c' → c' = c) ∧ ∀ S : Subring B, φ.range ≤ S → φ'.range ≤ S → (∀ i, ∀ a ∈ S, D i a ∈ S) →
      (∀ i j, J i j ∈ S) → ∀ i j, c i j ∈ S ∧ c⁻¹ i j ∈ S
def intermediate_field_boundedness : Prop := ∀ (N n : ℕ) (B : Type) [CommRing B] (P' : BoundedMatrixComparison B N n) 𝒬, P'.AffineRelationSystem → ∃ S : Finset B, ∀ (A : Type) [CommRing A]
  (φ : A →+* B), Function.Injective φ → (∀ a ∈ S, a ∈ φ.range) → (∀ i a, P'.d i (φ a) ∈ φ.range) → ∃ P : BoundedMatrixComparison A N n, P.AffineRelationSystem ∧ P.bounded_lattice_pairs_of_mem φ 𝒬 P'
def PositiveTraceInvolution {N l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) : Prop := (∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k],
    growth_subalgebra.AffineRelationSystem c (⊤ : Subring k) → ∀ g : transform_compatible N k, (g ∈ growth_subalgebra.G H ⊤ ⊤ ↔ Lie.ProductFieldAutomorphism H.L g ∧
      ∀ Q ∈ 𝒬, exists_subst_hom_preserving_constant (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) ∧ ∀ μ, g ∈ growth_subalgebra.G H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) ⊤ ↔
        g ∈ growth_subalgebra.G H ⊤ ⊤ ∧ ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ) ∧
  (∃ S : Finset (transform_compatible N ℚ), ∀ g, Lie.ProductFieldAutomorphism H.L g → ∃ δ ∈ S, ∃ k ∈ growth_subalgebra.G H ⊤ ⊤, g = k * intermediate_field_of_polynomial_hypotheses δ) ∧
  ∀ Z, ad H.L ℂ Z ^ 3 = 0 → Lie.analytic_matrix_criterion H.L Z ∈ growth_subalgebra.G H ⊤ ⊤
def analytic_differential_condition_21 : Prop := ∀ N l (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l), growth_subalgebra.Std H → ∃ 𝒬, PositiveTraceInvolution H 𝒬
structure HomogeneousMonomialCircuit (s : ValuativeRankOneBounds) {l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop where
  exists_uniformization_lattice : s.L = H.L ∧ growth_subalgebra.Std H ∧ ∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ
  inv : PositiveTraceInvolution H 𝒬
def uniform_hypersurface_condition (Q : ∀ (s : ValuativeRankOneBounds) {A : Type} [CommRing A], BoundedMatrixComparison A s.N s.m → Finset (MvPolynomial (Fin s.N) ℤ) → Prop) : Prop :=
  ∀ (s : ValuativeRankOneBounds) l (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) μ 𝒬 (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (P : BoundedMatrixComparison A s.N s.m), HomogeneousMonomialCircuit s H μ 𝒬 → P.AffineRelationSystem → (∀ ε : A →+* ℂ, ∃ g, OrderedFamilyIso P 𝒬 ε g) → Q s P 𝒬
def analytic_continuation_hypothesis_3 : Prop := ∀ (A R : Type) [CommRing A] [IsDomain A] [CommRing R] [Algebra A R], Algebra.Smooth A R → IsReduced R
def rational_box_arithmetic_condition : Prop := uniform_hypersurface_condition fun s {A} _ P 𝒬 => ∃ (N₀ : ℕ) (R : Type) (_ : CommRing R) (ι : A →+* R) (g₀ : transform_compatible s.N R), 0 < N₀ ∧ ι.Smooth ∧
  OrderedFamilyIso P 𝒬 ι g₀ ∧ ∀ (k : Type) [Field k] (x : A →+* k), (N₀ : k) ≠ 0 → (IsAlgClosed k → ∃ g, OrderedFamilyIso P 𝒬 x g) ∧
    ∀ g, OrderedFamilyIso P 𝒬 x g → ∃! y : R →+* k, y.comp ι = x ∧ g₀.map y = g
def smooth_frobenius_fixed_point_lift : Prop := ∀ (A R k : Type) [CommRing A] [CommRing R] [Field k] (ι : A →+* R) (y : R →+* k) (p e : ℕ) [CharP k p], p.Prime →
  0 < e → ι.Smooth → (∀ r, y r ^ p ^ e = y r) → ∃ (R' : Type) (_ : CommRing R') (ψ : R →+* R') (y' : R' →+* k),
    (ψ.comp ι).Etale ∧ y'.comp ψ = y ∧ ∀ r, y' r ^ p ^ e = y' r
def finite_matrix_bound : Prop := uniform_hypersurface_condition fun _ {_} _ P 𝒬 => analytic_differential_condition_99 P 𝒬
def analytic_differential_condition_31 : Prop := growth_subalgebra.polynomial_valuation_condition_9 → rational_box_arithmetic_condition → smooth_frobenius_fixed_point_lift → finite_matrix_bound
def dot_product_vanishing_of_local_star : Prop := ∀ N (c : Fin N → transform_compatible N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 → matrix_relation_combine c h ^ 3 = matrix_relation_combine c h →
  (∀ z, matrix_relation_combine c z * matrix_relation_combine c h = 0 → z = 0) → ∃ (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l) (μ : Fin l → ℤ) (g : transform_compatible N ℂ), growth_subalgebra.Std H ∧ IsUnit g ∧
    (∀ x, g * matrix_relation_combine c x = ad H.L ℂ (g *ᵥ x) * g) ∧ g * matrix_relation_combine c h = (diagonal fun i => ((-(H.wt i ⬝ᵥ μ) : ℤ) : ℂ)) * g
def field_valuation_hypothesis : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E] [StarModule ℂ E] (n : ℕ)
  (ρ Q : E → Fin n → ℂ) v, AnalyticAt ℂ ρ v → Differentiable ℂ Q → (∀ᶠ u in 𝓝 v, ρ u ⬝ᵥ Q (star u) = 0) → ∀ u, ρ v ⬝ᵥ Q u = 0

section
variable {T : CompatibleLevelOperators} (m : T.PadicComplexRealization)
def Val (A : Subgroup T.G) (x : T.X) (a : T.F) (c : ℂ) : Prop := ∃ j, ∃ f ∈ T.exists_base_coordinates_of_galois_stable_line A, ∃ g ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ideal_tuple_condition j f ∧ T.ideal_tuple_condition j g ∧
  T.ev x g ≠ 0 ∧ T.φ a * T.ι g = T.ι f ∧ c * T.ev x g = T.ev x f
def Int_100 (g : T.G) (π : T.F →+* T.F) : Prop := ∀ a, T.φ (π a) = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ a)
def NaturalScalarFamilyCondition (x : T.X) : Prop := ∀ a c, Val ⊥ x a c → IsAlgebraic ℚ c
structure ConvexCoordinateChart (n : ℕ) where
  I : Fin (T.n + 1) → m.κ
  hn : n = T.n
  t : Fin n → T.F
  d : Fin n → Derivation ℤ T.F T.F
  ht : ∀ b, T.φ (t b) = T.ι (m.z (I (b.cast hn).succ)) / T.ι (m.z (I 0)) ∧ ∀ i, d i (t b) = if i = b then 1 else 0
structure ArithmeticConvexChart (n : ℕ) extends ConvexCoordinateChart m n where
  e : ℕ
  u : T.R
  cs : Finset Alg_100
  A : Subring T.F
  hu : T.ideal_tuple_condition e u ∧ ∃ c ∈ m.χ, ∃ u', u = m.z (I 0) * m.J I * m.compare_compatible_matrix_images c * u' ∧
    {u', m.J I} ⊆ (Subring.closure (algebraMap Alg_100 T.R '' cs ∪ Set.range m.z) : Set T.R)
  hA : A.map T.φ = .closure (insert (T.ι (m.z (I 0)) ^ e / T.ι u)
    ((fun q => T.ι (algebraMap Alg_100 T.R q)) '' cs ∪ Set.range fun i => T.ι (m.z i) / T.ι (m.z (I 0))))
  st : ∀ i, ∀ a ∈ A, d i a ∈ A
variable {m} {n : ℕ}
def ConvexCoordinateChart.GeneratedFunctionAlgebra (c : ConvexCoordinateChart m n) (x : T.X) : Prop := T.ev x (m.z (c.I 0) * m.J c.I) ≠ 0
def ConvexCoordinateChart.BaseChangeCompatibility (c : ConvexCoordinateChart m n) {A : Subring T.F} {N : ℕ} (P : BoundedMatrixComparison A N n) : Prop := ∀ b, P.t b = c.t b ∧ ∀ a, P.d b a = c.d b a
def ArithmeticConvexChart.EtaleSolution (a : ArithmeticConvexChart m n) (x : T.X) (ε : a.A →+* ℂ) : Prop := T.ev x a.u ≠ 0 ∧ ∀ f : a.A, Val m.Γ x f (ε f)
end
def prime_field_principle : Prop := ∀ T : CompatibleLevelOperators, (∀ A x, ∃ (L : Subring T.F) (ε : L →+* ℂ), (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧
    ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L) ∧ (∀ g : T.G, ∃ π, Int_100 g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c) ∧ ∀ (m : T.PadicComplexRealization) n,
  (n = T.n → ∀ x, ∃ c : ConvexCoordinateChart m n, c.GeneratedFunctionAlgebra x) ∧ ∀ c : ConvexCoordinateChart m n, (∀ (d : Derivation ℤ T.F T.F) a, d a = ∑ j, d (c.t j) * c.d j a) ∧
    ∀ x, c.GeneratedFunctionAlgebra x → ∀ i a z, Val m.Γ x a z → ∃ z', Val m.Γ x (c.d i a) z'
def affine_relation_differential_bound : Prop := ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization) n (c : ConvexCoordinateChart m n) x (S : Finset T.F), c.GeneratedFunctionAlgebra x → (∀ a ∈ S, ∃ z, Val m.Γ x a z) →
  ∃ a : ArithmeticConvexChart m n, a.toConvexCoordinateChart = c ∧ T.ev x a.u ≠ 0 ∧ ∀ f ∈ S, f ∈ a.A
def etale_solution_specialization_lift : Prop := ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization) n, (∀ a : ArithmeticConvexChart m n, Algebra.FiniteType ℤ a.A ∧ (∀ x, T.ev x a.u ≠ 0 → ∃ ε, a.EtaleSolution x ε) ∧
    (a.u ≠ 0 → ∀ ε : a.A →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (x : T.X), a.EtaleSolution x (σ.toRingHom.comp ε))) ∧
  ∀ u : T.X → T.R, (∀ x, u x ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ ∧ T.ev x (u x) ≠ 0) → ∃ (r : ℕ) (x : Fin r → T.X), ∀ c ∈ m.χ,
    ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) ∧ m.compare_compatible_matrix_images c ^ k = ∑ j, b j * u (x j)

section
variable {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (o : ProjectiveRealization T D) (m : T.PadicComplexRealization) {s : ValuativeRankOneBounds} {l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l)
  (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (E₀ : Matrix (Fin s.N) (Fin D.n) ℂ)
structure FermionicVacuumRelations extends ArithmeticConvexChart m s.m where
  P : BoundedMatrixComparison A s.N s.m
  ok : P.AffineRelationSystem ∧ toConvexCoordinateChart.BaseChangeCompatibility P ∧ analytic_differential_condition_99 P 𝒬
  E : complex_coordinate_condition D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ
  fr : ∀ x ε, toArithmeticConvexChart.EtaleSolution x ε → (∃ g, OrderedFamilyIso P 𝒬 ε g) ∧ (∀ g, rational_matrix_algebra_extension_condition P ε g → Frame s (o.pr x) (g * E (o.pr x)) ∧
      (OrderedFamilyIso P 𝒬 ε g → ∃ k ∈ growth_subalgebra.G H ⊤ (⊤ : Subring ℂ), g * E (o.pr x) = k * E₀)) ∧
    (∀ γ ∈ m.Γ, E (o.pr (γ • x)) * intermediate_field_of_polynomial_hypotheses (o.mat γ) = E (o.pr x)) ∧
    (NaturalScalarFamilyCondition x → ∀ a, fib_100.centralizes_rational_vector D (o.pr x) a → ∀ i, IsAlgebraic ℚ ((E (o.pr x) *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a)) i))
  analytic_at_orbit_coordinates : ∀ x w, T.ev x u ≠ 0 → D.PowerSeriesIntegralModel w → w 0 = o.pr x → ∃ ε : ℂ → A →+* ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), toArithmeticConvexChart.EtaleSolution (o.sec (w z)) (ε z) ∧
    (∀ a, HasDerivAt (ε · a) (∑ j, deriv (ε · (P.t j)) z * ε z (P.d j a)) z) ∧ ∀ i k, HasDerivAt (fun z => E (w z) i k)
      (((∑ j, deriv (ε · (P.t j)) z • (P.Γ j).map (ε z)) * E (w z)) i k) z
variable {o m H 𝒬 E₀}
def WeightedPullbackData (a b : FermionicVacuumRelations o m H 𝒬 E₀) : Prop := ∀ g π, Int_100 g π → ∃ c, a.P.DifferentialLieComparison a.A.subtype b.P (π.comp b.A.subtype) a.d c ∧
  ∀ x, T.ev x a.u ≠ 0 → T.ev (g • x) b.u ≠ 0 → ∃ c₀ : transform_compatible s.N ℂ, (∀ i j, Val ⊥ x (c i j) (c₀ i j)) ∧
    b.E (o.pr (g • x)) * intermediate_field_of_polynomial_hypotheses (o.mat g) = c₀ * a.E (o.pr x)
end
def derivation_tower_condition_1 (Q : ∀ {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation}, ProjectiveRealization T D → T.PadicComplexRealization → Prop) : Prop :=
  ∀ (T : CompatibleLevelOperators) (D : IsHypersurfacePresentation) (o : ProjectiveRealization T D) (C : D.LevelIndexedCoordinateFamily) m, Is o 1 C 3 m → Q o m
def fiber_reduction_term : Prop := derivation_tower_condition_1 fun {T D} o m => ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l), ∃ μ 𝒬 E₀, ∃ (r : ℕ) (a : Fin r → FermionicVacuumRelations o m H 𝒬 E₀),
  HomogeneousMonomialCircuit s H μ 𝒬 ∧ (∀ x, D.complex_matrix_function_condition (o.pr x) → NaturalScalarFamilyCondition x) ∧ (∀ i j, WeightedPullbackData (a i) (a j)) ∧ ∀ c ∈ m.χ,
    ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) ∧ m.compare_compatible_matrix_images c ^ k = ∑ j, b j * (a j).u

end finite_scale_index.valuation_matrix_subring
