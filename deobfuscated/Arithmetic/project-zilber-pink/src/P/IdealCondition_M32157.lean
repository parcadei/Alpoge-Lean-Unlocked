import P.DualDerivationBasis_M66537
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.UniformPrimeMatrixCondition_M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix MvPowerSeries
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
def universal_family_condition (h_arg_2719 : ℕ) (Sₜ : PolynomialMethods.Y.BoundedCoefficientFamily) (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : WeightedLieBasis n l) (_ : Fin l → ℤ) (_ : growth_subalgebra.IntegralLieBracketBasis l) {R : Type} [CommRing R] (_ : ScaledLaurentMonomialData n m R)
    (A : Type) [CommRing A], Prop) : Prop :=
  weighted_basis_bound_spec (h_arg_2719 := h_arg_2719) (Sₜ := Sₜ) fun p _ _ H μ Λ _ => ∀ m (R : Type) [CommRing R] (a : ScaledLaurentMonomialData _ m R), a.AffineRelationSystem p H μ Λ → ∀ (A : Type) [CommRing A], Q p H μ Λ a A
theorem universal_family_condition.up {h_arg_6028 h_arg_2719 h_arg_4810 : ℕ} {Sₜ h_arg_9256 : PolynomialMethods.Y.BoundedCoefficientFamily} {Q} (h_arg_10291 : universal_family_condition (h_arg_2719 := h_arg_6028) (Sₜ := h_arg_9256) Q) [h_loc_15278 : PolynomialMethods.Y.has_normalized_inverse_data Sₜ h_arg_9256 h_arg_4810]
    [PolynomialMethods.Y.Le (Nat.add h_arg_6028 h_arg_4810) h_arg_2719] : universal_family_condition (h_arg_2719 := h_arg_2719) (Sₜ := Sₜ) Q := finite_scale_index.RankedValueSpace.weighted_basis_bound_spec.up h_arg_10291
variable {n l m m' : ℕ} (H : WeightedLieBasis n l) {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A]
def matrix_ideal_condition_2 : Prop := universal_family_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x x', BoundedMatrixComparison p I π → dist_le_of_observable_family_close (Ideal.span {π}) x x' →
  (∃! Y, SelfAdjointLieProjection H a I x x' Y) ∧ ∀ Y, SelfAdjointLieProjection H a I x x' Y → valuation_transform_condition H Λ Y ∧ growth_subalgebra.coordinate_integrality_condition_1 (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', valuation_transform_condition H Λ Y' ∧ Y * bounded_bilinear_relation_complexity p H μ A = bounded_bilinear_relation_complexity p H μ A * Y') ∧
    ∀ x'' Y', dist_le_of_observable_family_close (Ideal.span {π}) x' x'' → SelfAdjointLieProjection H a I x' x'' Y' → SelfAdjointLieProjection H a I x x'' (Y' * Y)
def matrix_ideal_condition_1 : Prop := universal_family_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : ScaledLaurentMonomialData _ m' R') Λ' (η : R' →+* R) Γ,
  a'.AffineRelationSystem p H μ Λ' → (∀ i, differential_transform_compatible H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y', BoundedMatrixComparison p I π →
    dist_le_of_observable_family_close (Ideal.span {π}) x x' → SelfAdjointLieProjection H a I x x' Y → SelfAdjointLieProjection H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
def ideal_condition : Prop := universal_family_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ (φ : A →+* A) x, comm_ring_condition p A → Lift p φ → (∃! G, ControlledFiberMap p H a φ x G) ∧
  ∀ G, ControlledFiberMap p H a φ x G → differential_family_bound p H μ Λ G ∧ (∀ d : Derivation ℤ A A, differential_transform_compatible H a a d x (φ.comp x) G) ∧
    ∀ x' G' Y, ControlledFiberMap p H a φ x' G' → SelfAdjointLieProjection H a (Ideal.span {(p : A)}) x x' Y → com_120 φ G G' Y
def ideal_matrix_condition_1 : Prop := universal_family_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x, BoundedMatrixComparison p I π →
  (∀ Z, wit_100 H μ Λ Z → ∃! x', dist_le_of_observable_family_close (Ideal.span {π}) x x' ∧ ∃ Y, SelfAdjointLieProjection H a I x x' Y ∧ RingBifiltration H μ (Y * ex H (π • Z))) ∧
  ∀ g : transform_compatible _ A, valuation_transform_condition H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) →
    ∃! Z, wit_100 H μ Λ Z ∧ RingBifiltration H μ (g * ex H (π • Z))
def ideal_matrix_condition_2 : Prop := universal_family_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p _ _ _ H μ Λ R _ a A _ => ∀ m' φ₀ (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, is_frobenius_lift p φ₀ φ →
  IsReduced (A ⧸ Ideal.span {(p : A)}) → ControlledFiberMap p H a φ₀ x₀ G₀ → differential_family_bound p H μ Λ G → valuation_transform_condition H Λ k₀ →
  com_120 φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × transform_compatible _ _, valuation_transform_condition H Λ z.2 ∧ RingBifiltration H μ z.2 ∧
    (∃ G₁, ControlledFiberMap p H a φ z.1 G₁ ∧ com_120 φ G₁ G z.2) ∧
    ∃ Y, SelfAdjointLieProjection H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
def matrix_ideal_condition_3 : Prop := universal_family_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p _ _ _ H μ _ _ _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : ScaledLaurentMonomialData _ m' R') Λ' m'' φ₀
  (φ : MvPowerSeries (Fin m'') A →+* _) x x' G G' Γ, a'.AffineRelationSystem p H μ Λ' → is_frobenius_lift p φ₀ φ → ControlledFiberMap p H a φ x G → ControlledFiberMap p H a' φ x' G' →
    com_120 φ G G' Γ → ∀ d : DualDerivationBasis (MvPowerSeries (Fin m'') A), (∀ c, d (C c) = 0) → differential_transform_compatible H a a' d x x' Γ
def weighted_basis_frobenius_lift : Prop := weighted_basis_bound_spec (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p _ _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ₀ : A →+* A) (G₀ : transform_compatible _ A), comm_ring_condition p A → Lift p φ₀ →
  Function.Bijective φ₀ → differential_family_bound p H μ Λ G₀ → ∃ (m : ℕ) (a : ScaledLaurentMonomialData _ m (MvPowerSeries (Fin m) A)), a.AffineRelationSystem p H μ Λ ∧ is_frobenius_lift p φ₀ a.φ ∧
    (∀ i, a.t i = X i ∧ ∀ c, a.d i (C c) = 0) ∧ a.G.map constantCoeff = G₀
def local_coefficient_condition_1 (h_arg_2719 : ℕ) (Sₜ : PolynomialMethods.Y.BoundedCoefficientFamily) (Q : ∀ {p : ℕ}, Loc p → ℕ → Prop) : Prop := ∀ s : HomogeneousMonomialCircuit, PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds s).eve_100 (Sₜ)) h_arg_2719 PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < c ∧ ∀ p (e : Loc p), e.toHomogeneousMonomialCircuit = s → c < p → Q e c
theorem local_coefficient_condition_1.up {h_arg_6028 h_arg_2719 h_arg_4810 : ℕ} {Sₜ h_arg_9256 : PolynomialMethods.Y.BoundedCoefficientFamily} {Q} (h_arg_10291 : local_coefficient_condition_1 (h_arg_2719 := h_arg_6028) (Sₜ := h_arg_9256) Q) [h_loc_15278 : PolynomialMethods.Y.has_normalized_inverse_data Sₜ h_arg_9256 h_arg_4810]
    [PolynomialMethods.Y.Le (Nat.add h_arg_6028 h_arg_4810) h_arg_2719] : local_coefficient_condition_1 (h_arg_2719 := h_arg_2719) (Sₜ := Sₜ) Q := @fun x0 => (@h_arg_10291 x0).lift h_loc_15278
variable {p : ℕ} (e : Loc p)
def ideal_matrix_compatibility_1 : Prop := local_coefficient_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {p} e c => ∀ Λ b ϱ (B : ℕ), e.SiegelGeometryCoreHypotheses Λ e.μ b 1 → e.Gal_100 Λ ϱ → e.root_datum_compatible ϱ b →
  (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ h₁, e.SiegelGeometryCoreHypotheses Λ e.μ b h₁ ∧ e.PolynomialExpressionBound (c * (B + 1)) h₁ ∧
    (∀ j, e.root_datum_compatible ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → e.transform_relation h₁ (j * h₁)) ∧
    (∃ f, 0 < f ∧ f ≤ p ^ c ∧ f ∣ multivariate_polynomial_analytic_hypothesis.exists_monic_division_degree_bound c p ∧ e.transform_relation h₁ (h₁.map (e.σ ^ f : e.K ≃+* e.K))) ∧
    ϱ⁻¹ * ϱ.map (e.v.σ ^ c : ℂ ≃+* ℂ) ∈ growth_subalgebra.T e.H ⊤ ∧ ∀ N, ∃ w ∈ growth_subalgebra.N e.H Λ (⊤ : Subring ℂ), ∀ h ∈ growth_subalgebra.G e.H Λ ⊤,
      e.transform_relation (e.twisted_mul_iterate b N h₁) h → (∃ k ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.exists_uniform_valuation_bound_of_is_algebraic e.μ e.ϖ) →
      ∃ Z, wit_100 e.H e.μ Λ Z ∧ (∀ i, e.v.ν (Z i) ^ c ≤ (p : ℝ)⁻¹) ∧ RingBifiltration e.H e.μ ((ϱ * w)⁻¹ * e.C h * ex e.H Z)
end finite_scale_index.RankedValueSpace
