import P.WittCoordinateLift_M45598

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix MvPowerSeries
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)

abbrev DualDerivationBasis (A : Type) [CommRing A] := Derivation ℤ A A
def differential_family_condition_3 (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : WeightedLieBasis n l) (_ : Fin l → ℤ) (_ : growth_subalgebra.IntegralLieBracketBasis l) {R : Type} [CommRing R] (_ : ScaledLaurentMonomialData n m R)
    (A : Type) [CommRing A], Prop) : Prop :=
  uniform_paired_coordinate_condition fun p _ _ H μ Λ _ => ∀ m (R : Type) [CommRing R] (a : ScaledLaurentMonomialData _ m R), a.AffineRelationSystem p H μ Λ → ∀ (A : Type) [CommRing A], Q p H μ Λ a A
variable {n l m m' : ℕ} (H : WeightedLieBasis n l) {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A]
def differential_transform_compatible (a : ScaledLaurentMonomialData n m R) (a' : ScaledLaurentMonomialData n m' R') (d : Derivation ℤ A A) (x : R →+* A) (x' : R' →+* A) (Γ : transform_compatible n A) : Prop :=
  Γ.map d + Γ * ad H.L A (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) =
    ad H.L A (∑ j, d (x' (a'.t j)) • fun c => x' (a'.A j c)) * Γ
def is_frobenius_lift (p : ℕ) (φ₀ : A →+* A) (φ : MvPowerSeries (Fin m) A →+* MvPowerSeries (Fin m) A) : Prop :=
  comm_ring_condition p A ∧ Lift p φ₀ ∧ (∀ i, φ (X i) = X i ^ p) ∧ ∀ x, φ (C x) = C (φ₀ x)
def ranked_value_intermediate_field_condition : Prop := differential_family_condition_3 fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x x', BoundedMatrixComparison p I π → dist_le_of_observable_family_close (Ideal.span {π}) x x' →
  (∃! Y, SelfAdjointLieProjection H a I x x' Y) ∧ ∀ Y, SelfAdjointLieProjection H a I x x' Y → valuation_transform_condition H Λ Y ∧ growth_subalgebra.coordinate_integrality_condition_1 (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', valuation_transform_condition H Λ Y' ∧ Y * bounded_bilinear_relation_complexity p H μ A = bounded_bilinear_relation_complexity p H μ A * Y') ∧
    ∀ x'' Y', dist_le_of_observable_family_close (Ideal.span {π}) x' x'' → SelfAdjointLieProjection H a I x' x'' Y' → SelfAdjointLieProjection H a I x x'' (Y' * Y)
def padic_intertwiner_criterion : Prop := differential_family_condition_3 fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : ScaledLaurentMonomialData _ m' R') Λ' (η : R' →+* R) Γ,
  a'.AffineRelationSystem p H μ Λ' → (∀ i, differential_transform_compatible H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y', BoundedMatrixComparison p I π →
    dist_le_of_observable_family_close (Ideal.span {π}) x x' → SelfAdjointLieProjection H a I x x' Y → SelfAdjointLieProjection H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
def ComplexMatrixHypotheses : Prop := differential_family_condition_3 fun p _ _ _ H μ Λ _ _ a A _ => ∀ (φ : A →+* A) x, comm_ring_condition p A → Lift p φ → (∃! G, ControlledFiberMap p H a φ x G) ∧
  ∀ G, ControlledFiberMap p H a φ x G → differential_family_bound p H μ Λ G ∧ (∀ d : Derivation ℤ A A, differential_transform_compatible H a a d x (φ.comp x) G) ∧
    ∀ x' G' Y, ControlledFiberMap p H a φ x' G' → SelfAdjointLieProjection H a (Ideal.span {(p : A)}) x x' Y → com_120 φ G G' Y
def is_admissible_selector : Prop := differential_family_condition_3 fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x, BoundedMatrixComparison p I π →
  (∀ Z, wit_100 H μ Λ Z → ∃! x', dist_le_of_observable_family_close (Ideal.span {π}) x x' ∧ ∃ Y, SelfAdjointLieProjection H a I x x' Y ∧ RingBifiltration H μ (Y * ex H (π • Z))) ∧
  ∀ g : transform_compatible _ A, valuation_transform_condition H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) →
    ∃! Z, wit_100 H μ Λ Z ∧ RingBifiltration H μ (g * ex H (π • Z))
def matrix_ideal_hypothesis : Prop := differential_family_condition_3 fun p _ _ _ H μ Λ R _ a A _ => ∀ m' φ₀ (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, is_frobenius_lift p φ₀ φ →
  IsReduced (A ⧸ Ideal.span {(p : A)}) → ControlledFiberMap p H a φ₀ x₀ G₀ → differential_family_bound p H μ Λ G → valuation_transform_condition H Λ k₀ →
  com_120 φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × transform_compatible _ _, valuation_transform_condition H Λ z.2 ∧ RingBifiltration H μ z.2 ∧
    (∃ G₁, ControlledFiberMap p H a φ z.1 G₁ ∧ com_120 φ G₁ G z.2) ∧
    ∃ Y, SelfAdjointLieProjection H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
def ideal_condition_6 : Prop := differential_family_condition_3 fun p _ _ _ H μ _ _ _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : ScaledLaurentMonomialData _ m' R') Λ' m'' φ₀
  (φ : MvPowerSeries (Fin m'') A →+* _) x x' G G' Γ, a'.AffineRelationSystem p H μ Λ' → is_frobenius_lift p φ₀ φ → ControlledFiberMap p H a φ x G → ControlledFiberMap p H a' φ x' G' →
    com_120 φ G G' Γ → ∀ d : DualDerivationBasis (MvPowerSeries (Fin m'') A), (∀ c, d (C c) = 0) → differential_transform_compatible H a a' d x x' Γ
def paired_coordinate_frobenius_lift : Prop := uniform_paired_coordinate_condition fun p _ _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ₀ : A →+* A) (G₀ : transform_compatible _ A), comm_ring_condition p A → Lift p φ₀ →
  Function.Bijective φ₀ → differential_family_bound p H μ Λ G₀ → ∃ (m : ℕ) (a : ScaledLaurentMonomialData _ m (MvPowerSeries (Fin m) A)), a.AffineRelationSystem p H μ Λ ∧ is_frobenius_lift p φ₀ a.φ ∧
    (∀ i, a.t i = X i ∧ ∀ c, a.d i (C c) = 0) ∧ a.G.map constantCoeff = G₀

def embedding_family_condition (Q : ∀ {p : ℕ}, Loc p → ℕ → Prop) : Prop := ∀ s : HomogeneousMonomialCircuit, ∃ c, 0 < c ∧ ∀ p (e : Loc p), e.toHomogeneousMonomialCircuit = s → c < p → Q e c
variable {p : ℕ} (e : Loc p)
def Loc.C (g : transform_compatible e.s.N e.K) : transform_compatible e.s.N ℂ := g.map e.K.subtype
def Loc.Gal_100 (Λ : growth_subalgebra.IntegralLieBracketBasis e.l) (ϱ : transform_compatible e.s.N ℂ) : Prop := ϱ ∈ growth_subalgebra.G e.H Λ ⊤ ∧ (∀ i j, IsAlgebraic ↥(e.K ⊓ RingHom.eqLocusField
  e.v.σ.toRingHom (RingHom.id ℂ)) (ϱ i j)) ∧ ∀ τ : ℂ ≃+* ℂ, (∀ a, e.v.ν (τ a) = e.v.ν a) → ϱ⁻¹ * ϱ.map τ ∈ growth_subalgebra.N e.H Λ ⊤
def Loc.root_datum_compatible (ϱ : transform_compatible e.s.N ℂ) (g : transform_compatible e.s.N e.K) : Prop := g.map e.σ = g ∧ ϱ⁻¹ * e.C g * ϱ ∈ growth_subalgebra.T e.H ⊤
def automorphic_norm_condition_1 : Prop := (∀ p (v : multivariate_polynomial_analytic_hypothesis.Pad_200 p) (s : HomogeneousMonomialCircuit), IntegralValuations_3.val_166 v → ∃ e : Loc p, e.v = v ∧ e.toHomogeneousMonomialCircuit = s) ∧ ∀ p (e : Loc p),
  growth_subalgebra.is_valuation_uniformizer e.W e.ϖ ∧ comm_ring_condition p e.W ∧ comm_ring_condition p e.w.V ∧ Lift p e.valuation_ring_endomorphism ∧ Function.Bijective e.valuation_ring_endomorphism ∧
    IsAlgClosed (IsLocalRing.ResidueField e.W) ∧ (∀ x : e.w.V, ∃ a, e.v.ν (x - e.ι a).1 < 1) ∧
    ∀ a : e.K, e.σ a = a ↔ ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (a - q) < ε
def analytic_number_field_condition_1 : Prop := embedding_family_condition fun {p} e c => ∀ Λ b ϱ (B : ℕ), e.SiegelGeometryCoreHypotheses Λ e.μ b 1 → e.Gal_100 Λ ϱ → e.root_datum_compatible ϱ b →
  (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ h₁, e.SiegelGeometryCoreHypotheses Λ e.μ b h₁ ∧ e.PolynomialExpressionBound (c * (B + 1)) h₁ ∧
    (∀ j, e.root_datum_compatible ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → e.transform_relation h₁ (j * h₁)) ∧
    (∃ f, 0 < f ∧ f ≤ p ^ c ∧ f ∣ multivariate_polynomial_analytic_hypothesis.exists_monic_division_degree_bound c p ∧ e.transform_relation h₁ (h₁.map (e.σ ^ f : e.K ≃+* e.K))) ∧
    ϱ⁻¹ * ϱ.map (e.v.σ ^ c : ℂ ≃+* ℂ) ∈ growth_subalgebra.T e.H ⊤ ∧ ∀ N, ∃ w ∈ growth_subalgebra.N e.H Λ (⊤ : Subring ℂ), ∀ h ∈ growth_subalgebra.G e.H Λ ⊤,
      e.transform_relation (e.twisted_mul_iterate b N h₁) h → (∃ k ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ) →
      ∃ Z, wit_100 e.H e.μ Λ Z ∧ (∀ i, e.v.ν (Z i) ^ c ≤ (p : ℝ)⁻¹) ∧ RingBifiltration e.H e.μ ((ϱ * w)⁻¹ * e.C h * ex e.H Z)

end finite_scale_index.RankedValueSpace
