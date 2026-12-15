import P.IntegralFieldRealization_M17284
import P.RationalBoxApproximation_M61568

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix MvPowerSeries
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)

abbrev BasePointFreeForms (m : ℕ) (A : Type) := MvPowerSeries (Fin m) A
def nat_comm_ring_condition (p : ℕ) (A : Type) [CommRing A] : Prop := ∀ a : A, (p : A) ∣ a ^ p → (p : A) ∣ a
def IsSaturated_1 {A B : Type} [CommRing A] [CommRing B] (p : ℕ) (β : A →+* B) : Prop := ∀ a, (p : B) ∣ β a → (p : A) ∣ a
section
variable (p : ℕ) {n l m : ℕ} (H : WeightedLieBasis n l) (μ : Fin l → ℤ) (Λ : growth_subalgebra.IntegralLieBracketBasis l) {A R : Type} [CommRing A] [CommRing R]
def bounded_lattice_pairs_of_mem (N : ℕ) (Γ : transform_compatible n A) : Prop := (∀ x, (p : A) ^ N • (Γ * ad H.L A x) = ad H.L A (Γ *ᵥ x) * Γ) ∧
  (∃ Γ', Γ * Γ' = (p : A) ^ (2 * N) • 1) ∧ ∀ i j, Γ i j ≠ 0 → H.wt i - H.wt j ∈ Λ
def coordinate_bounds_double_dim (φ : A →+* A) (G Γ₀ : transform_compatible n A) (N : ℕ) : transform_compatible n A := Γ₀.map (φ ^ N : A →+* A) * twisted_matrix_product φ G N
structure Pair (φ : A →+* A) (N : ℕ) (G G' γ : transform_compatible n A) : Prop where
  wn : differential_family_bound p H μ Λ G ∧ differential_family_bound p H μ Λ G'
  up : bounded_lattice_pairs_of_mem p H Λ N γ
  adjoint_commutator_estimate : com_120 φ G G' γ
def PowerSeriesIntegralModel (φ : BasePointFreeForms m A →+* BasePointFreeForms m A) (G₀ G₀' γ : transform_compatible n A) (G G' Γ : transform_compatible n (BasePointFreeForms m A)) : Prop := ∃ g₀ α α' β β', G₀ = bounded_bilinear_relation_complexity p H μ A * g₀ ∧
  (∀ k ∈ ({α, α', β, β'} : Set _), valuation_transform_condition H Λ k ∧ k.map constantCoeff = 1) ∧ α' * γ.map C = γ.map C * α ∧
  β' * (γ.map C * bounded_bilinear_relation_complexity p H μ _) = γ.map C * bounded_bilinear_relation_complexity p H μ _ * β ∧ G = bounded_bilinear_relation_complexity p H μ _ * ((β.map φ)⁻¹ * g₀.map C * α) ∧
  G' * β' = G₀'.map C * α' ∧ Γ = β' * γ.map C
def PolynomialGrowthFiltration (d : ℕ) (G : transform_compatible n (BasePointFreeForms 1 A)) : Prop := ∀ i j (s : Fin 1 →₀ ℕ), d < s 0 → coeff s (G i j) = 0
def Inv_100 (a : ScaledLaurentMonomialData n m R) (φ : A →+* A) (G : transform_compatible n A) (x : R →+* A) (k : transform_compatible n A) : Prop :=
  valuation_transform_condition H Λ k ∧ RingBifiltration H μ k ∧ ∃ G₁, ControlledFiberMap p H a φ x G₁ ∧ com_120 φ G₁ G k
def ScaledLaurentMonomialData.WeightedIrreducibilityBounds (a : ScaledLaurentMonomialData n m R) : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I →
  ∀ (x : R →+* B ⧸ I) (τ : Fin m → B), (∀ i, Ideal.Quotient.mk I (τ i) = x (a.t i)) →
    ∃! x' : R →+* B, (Ideal.Quotient.mk I).comp x' = x ∧ ∀ i, x' (a.t i) = τ i
end
structure BoundedProductRing {p : ℕ} (e : Loc p) where
  O : Type
  [ring : CommRing O]
  ι : BasePointFreeForms 1 e.W →+* O
  φ₁ : BasePointFreeForms 1 e.W →+* BasePointFreeForms 1 e.W
  φ : O →+* O
  τ : Oˣ
  ρ : O →+* LaurentSeries (IsLocalRing.ResidueField e.W)
  A : ℕ → Subring O
  exists_uniform_valuation_bound_of_is_algebraic : is_frobenius_lift p e.valuation_ring_endomorphism φ₁ ∧ φ.comp ι = ι.comp φ₁ ∧ τ.1 = ι (X 0)
  matrix_bound_of_embedding_weights : comm_ring_condition p O ∧ Lift p φ ∧ (Ideal.span {(p : O)}).IsMaximal ∧ IsSaturated_1 p ι
  res : Function.Surjective ρ ∧ ρ p = 0 ∧ ρ τ = HahnSeries.single 1 1 ∧
    ∀ y, (∃ f, HahnSeries.ofPowerSeries ℤ _ f = ρ y) ↔ ∃ s, (p : O) ∣ y - ι s
  mem : ∀ d, ∃ θ : BasePointFreeForms 1 (BasePointFreeForms 1 e.W) →+* O, θ.comp C = ι ∧ θ (X 0) = p * τ⁻¹.1 ^ d ∧ A d = θ.range
  sg : ∃ s : O →+* O, s.comp ι = ι.comp (MvPowerSeries.map e.valuation_ring_endomorphism) ∧ s.comp φ = φ.comp s
attribute [instance] BoundedProductRing.ring
def BoundedProductRing.IntegralMatrixHypotheses {p : ℕ} {e : Loc p} (r : BoundedProductRing e) (d : ℕ) (t : e.w.V) (ev : r.A d →+* e.w.V) : Prop := e.v.ν t.1 < 1 ∧
  (p : ℝ)⁻¹ < e.v.ν t.1 ^ d ∧ (∀ c h, ev ⟨r.ι (C c), h⟩ = e.ι c) ∧ ∀ h, ev ⟨r.τ.1, h⟩ = t
def padic_representation_condition (Q : ∀ {p : ℕ} (e : Loc p), BoundedProductRing e → ℕ → Prop) : Prop := embedding_family_condition fun e c => ∀ r, Q e r c

def prime_ideal_condition_5 : Prop := ∀ (p m : ℕ) (A : Type) [CommRing A] (φ₀ : A →+* A), p.Prime → comm_ring_condition p A → Lift p φ₀ →
  (∃! φ : BasePointFreeForms m A →+* BasePointFreeForms m A, is_frobenius_lift p φ₀ φ) ∧ (∀ φ : BasePointFreeForms m A →+* BasePointFreeForms m A, is_frobenius_lift p φ₀ φ → Lift p φ) ∧ comm_ring_condition p (BasePointFreeForms m A) ∧
  (nat_comm_ring_condition p A → nat_comm_ring_condition p (BasePointFreeForms m A)) ∧ (∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → ∀ (j : A →+* B) (τ : Fin m → B),
    (∀ i, τ i ∈ I) → ∃! f : BasePointFreeForms m A →+* B, f.comp C = j ∧ ∀ i, f (X i) = τ i) ∧
  IsAdicComplete (Ideal.span (Set.range (X : _ → BasePointFreeForms m A))) (BasePointFreeForms m A) ∧ IsAdicComplete (Ideal.span (insert (p : BasePointFreeForms m A) (Set.range X))) (BasePointFreeForms m A) ∧
  comm_ring_condition p (PowerSeries A) ∧ ∃ φ : PowerSeries A →+* PowerSeries A, Lift p φ ∧ φ .X = .X ^ p ∧ ∀ c, φ (.C c) = .C (φ₀ c)
def modular_matrix_condition_9 : Prop := ∀ (p : ℕ) (A : Type) [CommRing A] (φ : A →+* A) (h : A), p.Prime → IsRegular (p : A) → Lift p φ →
  ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B), comm_ring_condition p B ∧ Lift p ψ ∧ ψ.comp i = i.comp φ ∧ IsUnit (i h) ∧
    (∀ b, ∃ a k, (p : B) ∣ i h ^ k * b - i a) ∧ (∀ a, (p : B) ∣ i a → ∃ k, (p : A) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (f : A →+* T), IsAdicComplete (Ideal.span {(p : T)}) T → IsUnit (f h) → ∃! g : B →+* T, g.comp i = f
def siegel_family_prime_ideal_condition : Prop := embedding_family_condition fun e _ => Nonempty (BoundedProductRing e)
def prime_ideal_lifting_condition_1 : Prop := padic_representation_condition fun {p} e r _ => Monotone r.A ∧ (∀ d s, r.ι s ∈ r.A d) ∧ (∀ y ∈ r.A 0, ∃ s, y = r.ι s) ∧ ∀ d j, 2 * j ≤ d →
  ∃ u π : r.A d, u.1 = p * r.τ⁻¹.1 ^ d ∧ π.1 = p * r.τ⁻¹.1 ^ j ∧ BoundedMatrixComparison p (Ideal.span {u}) π ∧
    (∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ d → ∃ ev, r.IntegralMatrixHypotheses d t ev) ∧
    ∀ y : r.A d, (∀ t ev, r.IntegralMatrixHypotheses d t ev → ev y = 0) → y = 0
def prime_ideal_lift_condition : Prop := padic_representation_condition fun {p} e r _ => (∀ y, IsAlgebraic r.ι.range y → ∃ d j, r.τ.1 ^ j * y ∈ r.A d) ∧
  ∀ (s : BasePointFreeForms 1 e.W) (j : ℕ) y, ¬ (p : e.W) ∣ coeff (Finsupp.single 0 j) s → r.ι s * y ∈ r.ι.range → ∀ d, j ≤ d → r.τ.1 ^ j * y ∈ r.A d
def intermediate_field_matrix_condition_4 : Prop := padic_representation_condition fun {p} _ r _ => ∀ n (c : transform_compatible n r.O) (B B' : transform_compatible n (BasePointFreeForms 1 _)) d j, (∀ a b, r.τ.1 ^ j * c a b ∈ r.A d) →
  (p : r.O) ^ 2 • c.map r.φ = B.map r.ι * c * B'.map r.ι → ∃ c₀ : transform_compatible n (BasePointFreeForms 1 _), c = c₀.map r.ι
def filtration_integrability_condition_1 : Prop := padic_representation_condition fun {p} e r _ => ∃ (φ₂ : BasePointFreeForms 2 e.W →+* _) (affine_relation_system_and : Fin 2 → BasePointFreeForms 2 e.W →+* BasePointFreeForms 1 e.W) (pr : Fin 2 → BasePointFreeForms 1 e.W →+* BasePointFreeForms 2 e.W)
  (β : BasePointFreeForms 2 e.W →+* PowerSeries r.O), is_frobenius_lift p e.valuation_ring_endomorphism φ₂ ∧ IsSaturated_1 p β ∧ PowerSeries.constantCoeff.comp β = r.ι.comp (affine_relation_system_and 0) ∧
  (∀ c, β (C c) = .C (r.ι (C c))) ∧ (∀ φ' : PowerSeries r.O →+* PowerSeries r.O, φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (r.φ c)) →
    φ'.comp β = β.comp φ₂) ∧ ∀ i, r.φ₁.comp (affine_relation_system_and i) = (affine_relation_system_and i).comp φ₂ ∧ constantCoeff.comp (affine_relation_system_and i) = constantCoeff ∧
    (pr i).comp C = C ∧ ∀ j, (affine_relation_system_and i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff

def pair_lift_with_constant_coefficients : Prop := uniform_paired_coordinate_condition fun p n _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) N (G G' γ : transform_compatible n A), comm_ring_condition p A →
  Pair p H μ Λ φ N G G' γ → Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (coordinate_bounds_double_dim φ G γ N) ∧
    (∀ k, valuation_transform_condition H Λ k → RingBifiltration H μ γ → (RingBifiltration H μ (k * γ) ↔ RingBifiltration H μ k)) ∧
    ∀ m (ψ : BasePointFreeForms m A →+* BasePointFreeForms m A) G₁ group_eq Γ, is_frobenius_lift p φ ψ → PowerSeriesIntegralModel p H μ Λ ψ G G' γ G₁ group_eq Γ → Pair p H μ Λ ψ N G₁ group_eq Γ ∧
      G₁.map constantCoeff = G ∧ group_eq.map constantCoeff = G' ∧ Γ.map constantCoeff = γ
def prime_ideal_compatibility_2 : Prop := growth_subalgebra.box_parametrization_principle fun H c Λ => ∀ (A : Type) [CommRing A] [IsLocalRing A], growth_subalgebra.AffineRelationSystem c (⊤ : Subring A) → ∀ g : transform_compatible _ A,
  valuation_transform_condition H Λ g → growth_subalgebra.coordinate_integrality_condition_1 (IsLocalRing.maximalIdeal A) g 1 → g ∈ growth_subalgebra.G H Λ ⊤
def ring_bifiltration_of_corrected_pair : Prop := uniform_paired_coordinate_condition fun p n _ H μ Λ _ => ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : transform_compatible n B), comm_ring_condition p B → Lift p φ →
  nat_comm_ring_condition p B → Pair p H μ Λ φ N G G' Γ → IsUnit (exists_open_root_multiplicity_bound H μ G) → IsUnit (exists_open_root_multiplicity_bound H μ G') →
  ∃ Z, wit_100 H μ Λ Z ∧ RingBifiltration H μ (ex H ((p : B) • Z) * coordinate_bounds_double_dim φ G Γ N)
variable {p : ℕ} (e : Loc p)
def Loc.CompatibleLieCongruences (Λ : growth_subalgebra.IntegralLieBracketBasis e.l) (b h : transform_compatible e.s.N e.K) (G : transform_compatible e.s.N e.W) : Prop := h ∈ growth_subalgebra.G e.H Λ ⊤ ∧ differential_family_bound p e.H e.μ Λ G ∧
  b * h.map e.σ * G.map e.W.subtype = (p : e.K) • h
def lifted_matrix_congruence (r : BoundedProductRing e) (Λ : growth_subalgebra.IntegralLieBracketBasis e.l) (N : ℕ) (b h h' : transform_compatible e.s.N e.K) (G G' Γ : transform_compatible e.s.N (BasePointFreeForms 1 e.W)) : Prop := ∃ G₀ G₀' γ,
  e.CompatibleLieCongruences Λ b h G₀ ∧ e.CompatibleLieCongruences Λ b h' G₀' ∧ h' * γ.map e.W.subtype = (p : e.K) ^ N • h ∧ Pair p e.H e.μ Λ e.valuation_ring_endomorphism N G₀ G₀' γ ∧
  PowerSeriesIntegralModel p e.H e.μ Λ r.φ₁ G₀ G₀' γ G G' Γ ∧ ¬ (p : BasePointFreeForms 1 e.W) ∣ exists_open_root_multiplicity_bound e.H e.μ G ∧ ¬ (p : BasePointFreeForms 1 e.W) ∣ exists_open_root_multiplicity_bound e.H e.μ G'
variable {e} in
def BoundedProductRing.idempotent_transform_condition (r : BoundedProductRing e) (Λ : growth_subalgebra.IntegralLieBracketBasis e.l) (j : ℕ) (Γ : transform_compatible e.s.N (BasePointFreeForms 1 e.W)) : Prop := ∃ Z, wit_100 e.H e.μ Λ Z ∧
  RingBifiltration e.H e.μ (ex e.H ((p : r.O) • Z) * Γ.map r.ι) ∧ ∀ i, r.τ.1 ^ j * Z i ∈ r.A j
def polynomial_atlas_prime_condition : Prop := padic_representation_condition fun {p} e r c => ∀ Λ b, (∀ h, e.SiegelGeometryCoreHypotheses Λ e.μ b h → ∃ k ∈ growth_subalgebra.G e.H Λ e.W.toSubring, ∃ G, e.CompatibleLieCongruences Λ b (h * k) G) ∧
  (∀ h G, e.CompatibleLieCongruences Λ b h G → b ∈ growth_subalgebra.G e.H Λ ⊤ → e.SiegelGeometryCoreHypotheses Λ e.μ b h) ∧
  ∀ N h h' G₀ G₀', e.SiegelGeometryCoreHypotheses Λ e.μ b h → e.CompatibleLieCongruences Λ b h G₀ → e.CompatibleLieCongruences Λ b h' G₀' → e.PolynomialExpressionBound N (h⁻¹ * h') →
    ∃ G G' Γ, lifted_matrix_congruence e r Λ N b h h' G G' Γ ∧ PolynomialGrowthFiltration (c * p) G ∧ PolynomialGrowthFiltration c Γ
def prime_ideal_congruence_condition : Prop := ∀ c₀ : ℕ, padic_representation_condition fun {p} e r c => ∀ Λ N b h h' G G' Γ, lifted_matrix_congruence e r Λ N b h h' G G' Γ →
  ∃ j, r.idempotent_transform_condition Λ j (coordinate_bounds_double_dim r.φ₁ G Γ N) ∧ (PolynomialGrowthFiltration (c₀ * p) G → PolynomialGrowthFiltration c₀ Γ → j ≤ c * p ^ N)
def prime_ideal_extension_condition : Prop := padic_representation_condition fun {p} e r _ => ∀ m (R : Type) [CommRing R] (a : ScaledLaurentMonomialData _ m R) x G₂ (G : transform_compatible _ (BasePointFreeForms 1 e.W)) g, a.AffineRelationSystem p e.H e.μ ⊤ →
  a.WeightedIrreducibilityBounds p → laurent_series_compatible r.ρ x → (∀ i, IsAlgebraic r.ι.range (x (a.t i))) → (∀ i j, IsAlgebraic r.ι.range (g i j)) → Lie.ProductFieldAutomorphism e.H.L g →
  differential_family_bound p e.H e.μ ⊤ G → ControlledFiberMap p e.H a r.φ x G₂ → com_120 r.φ (G.map r.ι) G₂ g → ∃ f k, Inv_100 p e.H e.μ ⊤ a r.φ₁ G f k ∧
    SelfAdjointLieProjection e.H a (Ideal.span {(p : r.O)}) (r.ι.comp f) x (g * k.map r.ι)

end finite_scale_index.RankedValueSpace
