import P.InvariantSiegelFamily_M33622
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IdealCondition_M32157
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix MvPowerSeries
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
section
variable (p : ℕ) {n l m : ℕ} (H : WeightedLieBasis n l) (μ : Fin l → ℤ) (Λ : growth_subalgebra.IntegralLieBracketBasis l) {A R : Type} [CommRing A] [CommRing R]
end
def local_product_bound (h_arg_2719 : ℕ) (Sₜ : PolynomialMethods.Y.BoundedCoefficientFamily) (Q : ∀ {p : ℕ} (e : Loc p), BoundedProductRing e → ℕ → Prop) : Prop := local_coefficient_condition_1 (h_arg_2719 := h_arg_2719) (Sₜ := Sₜ) fun e c => ∀ r, Q e r c
theorem local_product_bound.up {h_arg_6028 h_arg_2719 h_arg_4810 : ℕ} {Sₜ h_arg_9256 : PolynomialMethods.Y.BoundedCoefficientFamily} {Q} (h_arg_10291 : local_product_bound (h_arg_2719 := h_arg_6028) (Sₜ := h_arg_9256) Q) [h_loc_15278 : PolynomialMethods.Y.has_normalized_inverse_data Sₜ h_arg_9256 h_arg_4810]
    [PolynomialMethods.Y.Le (Nat.add h_arg_6028 h_arg_4810) h_arg_2719] : local_product_bound (h_arg_2719 := h_arg_2719) (Sₜ := Sₜ) Q := finite_scale_index.RankedValueSpace.local_coefficient_condition_1.up h_arg_10291
def bounded_product_ring_nonempty_condition : Prop := local_coefficient_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => Nonempty (BoundedProductRing e)
def matrix_ideal_condition : Prop := local_product_bound (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {p} e r _ => Monotone r.A ∧ (∀ d s, r.ι s ∈ r.A d) ∧ (∀ y ∈ r.A 0, ∃ s, y = r.ι s) ∧ ∀ d j, 2 * j ≤ d →
  ∃ u π : r.A d, u.1 = p * r.τ⁻¹.1 ^ d ∧ π.1 = p * r.τ⁻¹.1 ^ j ∧ BoundedMatrixComparison p (Ideal.span {u}) π ∧
    (∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ d → ∃ ev, r.IntegralMatrixHypotheses d t ev) ∧
    ∀ y : r.A d, (∀ t ev, r.IntegralMatrixHypotheses d t ev → ev y = 0) → y = 0
def filtered_membership_of_coefficient_not_dvd : Prop := local_product_bound (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {p} e r _ => (∀ y, IsAlgebraic r.ι.range y → ∃ d j, r.τ.1 ^ j * y ∈ r.A d) ∧
  ∀ (s : BasePointFreeForms 1 e.W) (j : ℕ) y, ¬ (p : e.W) ∣ coeff (Finsupp.single 0 j) s → r.ι s * y ∈ r.ι.range → ∀ d, j ≤ d → r.τ.1 ^ j * y ∈ r.A d
def matrix_descent_of_frobenius_equation : Prop := local_product_bound (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {p} _ r _ => ∀ n (c : transform_compatible n r.O) (B B' : transform_compatible n (BasePointFreeForms 1 _)) d j, (∀ a b, r.τ.1 ^ j * c a b ∈ r.A d) →
  (p : r.O) ^ 2 • c.map r.φ = B.map r.ι * c * B'.map r.ι → ∃ c₀ : transform_compatible n (BasePointFreeForms 1 _), c = c₀.map r.ι
def matrix_ideal_lifting_property : Prop := local_product_bound (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {p} e r _ => ∃ (φ₂ : BasePointFreeForms 2 e.W →+* _) (affine_relation_system_and : Fin 2 → BasePointFreeForms 2 e.W →+* BasePointFreeForms 1 e.W) (pr : Fin 2 → BasePointFreeForms 1 e.W →+* BasePointFreeForms 2 e.W)
  (β : BasePointFreeForms 2 e.W →+* PowerSeries r.O), is_frobenius_lift p e.valuation_ring_endomorphism φ₂ ∧ IsSaturated_1 p β ∧ PowerSeries.constantCoeff.comp β = r.ι.comp (affine_relation_system_and 0) ∧
  (∀ c, β (C c) = .C (r.ι (C c))) ∧ (∀ φ' : PowerSeries r.O →+* PowerSeries r.O, φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (r.φ c)) →
    φ'.comp β = β.comp φ₂) ∧ ∀ i, r.φ₁.comp (affine_relation_system_and i) = (affine_relation_system_and i).comp φ₂ ∧ constantCoeff.comp (affine_relation_system_and i) = constantCoeff ∧
    (pr i).comp C = C ∧ ∀ j, (affine_relation_system_and i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff
def matrix_ideal_stability : Prop := weighted_basis_bound_spec (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p n _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) N (G G' γ : transform_compatible n A), comm_ring_condition p A →
  Pair p H μ Λ φ N G G' γ → Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (coordinate_bounds_double_dim φ G γ N) ∧
    (∀ k, valuation_transform_condition H Λ k → RingBifiltration H μ γ → (RingBifiltration H μ (k * γ) ↔ RingBifiltration H μ k)) ∧
    ∀ m (ψ : BasePointFreeForms m A →+* BasePointFreeForms m A) G₁ group_eq Γ, is_frobenius_lift p φ ψ → PowerSeriesIntegralModel p H μ Λ ψ G G' γ G₁ group_eq Γ → Pair p H μ Λ ψ N G₁ group_eq Γ ∧
      G₁.map constantCoeff = G ∧ group_eq.map constantCoeff = G' ∧ Γ.map constantCoeff = γ
def ideal_matrix_condition_3 : Prop := growth_subalgebra.uniform_presentation_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun H c Λ => ∀ (A : Type) [CommRing A] [IsLocalRing A], growth_subalgebra.AffineRelationSystem c (⊤ : Subring A) → ∀ g : transform_compatible _ A,
  valuation_transform_condition H Λ g → growth_subalgebra.coordinate_integrality_condition_1 (IsLocalRing.maximalIdeal A) g 1 → g ∈ growth_subalgebra.G H Λ ⊤
def matrix_ideal_lifting : Prop := weighted_basis_bound_spec (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p n _ H μ Λ _ => ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : transform_compatible n B), comm_ring_condition p B → Lift p φ →
  nat_comm_ring_condition p B → Pair p H μ Λ φ N G G' Γ → IsUnit (exists_open_root_multiplicity_bound H μ G) → IsUnit (exists_open_root_multiplicity_bound H μ G') →
  ∃ Z, wit_100 H μ Λ Z ∧ RingBifiltration H μ (ex H ((p : B) • Z) * coordinate_bounds_double_dim φ G Γ N)
variable {p : ℕ} (e : Loc p)
def lie_congruence_lift_with_growth_bounds : Prop := local_product_bound (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {p} e r c => ∀ Λ b, (∀ h, e.SiegelGeometryCoreHypotheses Λ e.μ b h → ∃ k ∈ growth_subalgebra.G e.H Λ e.W.toSubring, ∃ G, e.CompatibleLieCongruences Λ b (h * k) G) ∧
  (∀ h G, e.CompatibleLieCongruences Λ b h G → b ∈ growth_subalgebra.G e.H Λ ⊤ → e.SiegelGeometryCoreHypotheses Λ e.μ b h) ∧
  ∀ N h h' G₀ G₀', e.SiegelGeometryCoreHypotheses Λ e.μ b h → e.CompatibleLieCongruences Λ b h G₀ → e.CompatibleLieCongruences Λ b h' G₀' → e.PolynomialExpressionBound N (h⁻¹ * h') →
    ∃ G G' Γ, lifted_matrix_congruence e r Λ N b h h' G G' Γ ∧ PolynomialGrowthFiltration (c * p) G ∧ PolynomialGrowthFiltration c Γ
def ideal_membership_condition : Prop := ∀ c₀ : ℕ, local_product_bound (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4)) (Sₜ := PolynomialMethods.Y.WeightedIrreducibilityBounds c₀) fun {p} e r c => ∀ Λ N b h h' G G' Γ, lifted_matrix_congruence e r Λ N b h h' G G' Γ →
  ∃ j, r.idempotent_transform_condition Λ j (coordinate_bounds_double_dim r.φ₁ G Γ N) ∧ (PolynomialGrowthFiltration (c₀ * p) G → PolynomialGrowthFiltration c₀ Γ → j ≤ c * p ^ N)
def matrix_ideal_generation : Prop := local_product_bound (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {p} e r _ => ∀ m (R : Type) [CommRing R] (a : ScaledLaurentMonomialData _ m R) x G₂ (G : transform_compatible _ (BasePointFreeForms 1 e.W)) g, a.AffineRelationSystem p e.H e.μ ⊤ →
  a.WeightedIrreducibilityBounds p → laurent_series_compatible r.ρ x → (∀ i, IsAlgebraic r.ι.range (x (a.t i))) → (∀ i j, IsAlgebraic r.ι.range (g i j)) → Lie.ProductFieldAutomorphism e.H.L g →
  differential_family_bound p e.H e.μ ⊤ G → ControlledFiberMap p e.H a r.φ x G₂ → com_120 r.φ (G.map r.ι) G₂ g → ∃ f k, Inv_100 p e.H e.μ ⊤ a r.φ₁ G f k ∧
    SelfAdjointLieProjection e.H a (Ideal.span {(p : r.O)}) (r.ι.comp f) x (g * k.map r.ι)
end finite_scale_index.RankedValueSpace
