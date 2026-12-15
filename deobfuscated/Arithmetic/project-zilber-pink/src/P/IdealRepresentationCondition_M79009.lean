import P.ZeroFreePolydiscIffRingBifiltration_M29731
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.LocalProductBound_M37438
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open Matrix MvPowerSeries RankedValueSpace
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
open Ideal (span)
section
variable (p : ℕ) {R S A W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing W]
variable {p} {m : ℕ} (U V : RingExtensionWithParameters p W m)
variable {U V}
end
def compatible_constant_coeff_lifts : Prop := local_product_bound (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {p} e r _ => ∀ m (U V : RingExtensionWithParameters p e.W m) π, SurjectiveParabolicLieEndomorphism U V π → U.auxiliary_matrix_minor → Nontrivial V.S → ∀ z ∈ U.FilteredRationalSection,
  ∃ (f : U.S →+* BasePointFreeForms 1 e.W) (F : V.S →+* r.O), f.comp U.j = C ∧ constantCoeff.comp f = z ∧ F.comp π = r.ι.comp f
section
variable (p : ℕ) {n l m : ℕ} (H : WeightedLieBasis n l) (μ : Fin l → ℤ) {A R W : Type} [CommRing A] [CommRing R] [CommRing W] (σ : W →+* W)
variable {p H μ σ} {k : ℕ} {a : ScaledLaurentMonomialData n m R} {U J : RingExtensionWithParameters p W m}
end
def differential_valuation_extension_condition (h_arg_2719 : ℕ) (Sₜ : PolynomialMethods.Y.BoundedCoefficientFamily) (Q : ∀ (p : ℕ) {n l m : ℕ} (_ : WeightedLieBasis n l) (_ : Fin l → ℤ) {R W : Type} [CommRing R] [CommRing W], (W →+* W) → ScaledLaurentMonomialData n m R →
    RingExtensionWithParameters p W m → Prop) : Prop := universal_family_condition (h_arg_2719 := h_arg_2719) (Sₜ := Sₜ) fun p _ _ m H μ Λ _ _ a W _ => Λ = ⊤ → ∀ σ (U : RingExtensionWithParameters p W m), FourierJacobiConditions p W → Lift p σ → Q p H μ σ a U
theorem differential_valuation_extension_condition.up {h_arg_6028 h_arg_2719 h_arg_4810 : ℕ} {Sₜ h_arg_9256 : PolynomialMethods.Y.BoundedCoefficientFamily} {Q} (h_arg_10291 : differential_valuation_extension_condition (h_arg_2719 := h_arg_6028) (Sₜ := h_arg_9256) Q) [h_loc_15278 : PolynomialMethods.Y.has_normalized_inverse_data Sₜ h_arg_9256 h_arg_4810]
    [PolynomialMethods.Y.Le (Nat.add h_arg_6028 h_arg_4810) h_arg_2719] : differential_valuation_extension_condition (h_arg_2719 := h_arg_2719) (Sₜ := Sₜ) Q := finite_scale_index.RankedValueSpace.universal_family_condition.up h_arg_10291
def matrix_criterion_of_field_specialization : Prop := weighted_basis_bound_spec (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A] [IsDomain A] (g : transform_compatible _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
  ProductFieldAutomorphism H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ growth_subalgebra.G H ⊤ (⊤ : Subring F) → integral_transform_condition H g
def ideal_representation_condition : Prop := differential_valuation_extension_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p _ _ _ H μ R _ _ _ σ a U => (∀ x : R →+* U.S, (∀ i, x (a.t i) = U.t i) → IsUnit (exists_open_root_multiplicity_bound H μ (a.G.map x)) →
    ∃ I : CompatibleRingLift p H μ σ 0 a U, I.x = x) ∧ ∀ k (I : CompatibleRingLift p H μ σ k a U), (∀ V π, SurjectiveParabolicLieEndomorphism U V π → ∃ I', I.ring_lift_compatible I' π) ∧
  ∀ (A : Type) [CommRing A] φ (z : U.S →+* A) G, comm_ring_condition p A → Lift p φ → ControlledFiberMap p H a φ (z.comp I.x) G → (RingBifiltration H μ G ↔ z.comp I.c.φ = φ.comp z)
def matrix_ideal_condition_8 : Prop := differential_valuation_extension_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 6)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p n _ m H μ _ W _ _ σ a U => ∀ (I₀ : CompatibleRingLift p H μ σ 0 a U) k,
  (∀ u : transform_compatible n U.S, I₀.c.G = bounded_bilinear_relation_complexity p H μ U.S * u → integral_transform_condition H u) →
  ∃ (J : RingExtensionWithParameters p W m) (I : CompatibleRingLift p H μ σ k a J) (π : U.S →+* J.S), UniversalFiniteLift I π I₀.x
def compatible_matrix_locus_of_period_pair : Prop := differential_valuation_extension_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p _ _ _ H μ _ _ _ _ σ a U => ∀ k (I : CompatibleRingLift p H μ σ k a U) (A : Type) [CommRing A] φ (z : U.S →+* A) G, comm_ring_condition p A →
  Lift p φ → ControlledFiberMap p H I.c φ z G → (∃ Z u, wit_100 H μ ⊤ Z ∧ valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) u ∧ val_166 p k u 1 ∧ G = bounded_bilinear_relation_complexity p H μ A * ex H Z * u) ∧
    ∀ N, 4 * N < k → ∀ x ∈ PeriodPairCorrespondence p H μ σ N, ∃ G', differential_family_bound p H μ ⊤ G' ∧ com_120 φ G G' (x.map (z.comp U.j))
def compatible_matrix_locus_of_controlled_fiber_maps_1 : Prop := universal_family_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : ScaledLaurentMonomialData _ m' R') Λ' (η : R' →+* R) Γ G',
  a'.AffineRelationSystem p H μ Λ' → (∀ i, differential_transform_compatible H a a' (a.d i) (RingHom.id R) η Γ) → ControlledFiberMap p H a' a.φ η G' → com_120 a.φ a.G G' Γ → ∀ φ (z : R →+* A) G₁ G₂,
    comm_ring_condition p A → Lift p φ → ControlledFiberMap p H a φ z G₁ → ControlledFiberMap p H a' φ (z.comp η) G₂ → com_120 φ G₁ G₂ (Γ.map z)
def matrix_ideal_condition_12 : Prop := universal_family_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p n _ _ H μ Λ R _ a A _ => Λ = ⊤ → ∀ (ι : Type) [Fintype ι] m' (R' : Type) [CommRing R'] (b : ScaledLaurentMonomialData n m' R') (N : ℕ)
  (x : R' →+* MvPowerSeries ι A) (y : Bool → R →+* MvPowerSeries ι A) (Γ : Bool → transform_compatible n (MvPowerSeries ι A)) Γ', comm_ring_condition p A →
  Γ true * Γ' = (p : MvPowerSeries ι A) ^ N • 1 →
  (∀ s, RingBifiltration H μ (Γ s) ∧ ∀ d : DualDerivationBasis (MvPowerSeries ι A), (∀ c, d (C c) = 0) → differential_transform_compatible H b a d x (y s) (Γ s)) →
  constantCoeff.comp (y true) = constantCoeff.comp (y false) → (Γ true).map constantCoeff = (Γ false).map constantCoeff →
    y true = y false ∧ Γ true = Γ false
def exists_unique_period_pair_representative : Prop := local_coefficient_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {p} e _ => ∀ N, (∀ Γ : transform_compatible e.s.N e.W, bounded_lattice_pairs_of_mem p e.H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ e.μ) N Γ → val_166 p (2 * N + 1) (Γ.map e.valuation_ring_endomorphism) Γ →
    ∃ x ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N, ∃ g, ProductFieldAutomorphism e.H.L g ∧ Γ * bounded_bilinear_relation_complexity p e.H e.μ e.W ^ N = g * x) ∧
  ∃ s : Finset (transform_compatible e.s.N e.W), ↑s ⊆ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N ∧ ∀ x ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N, ∃! x', x' ∈ s ∧
    ∃ g : transform_compatible e.s.N e.W, IsUnit g ∧ x = g * x'
def matrix_ideal_compatibility : Prop := local_coefficient_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {p} e _ => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ N Z u G' Γ, action_order_condition p φ φ (RingHom.id O) →
  wit_100 e.H e.μ ⊤ Z → valuation_transform_condition e.H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ e.μ) u → val_166 p (4 * N + 1) u 1 → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G') →
  Pair p e.H e.μ ⊤ φ N (bounded_bilinear_relation_complexity p e.H e.μ O * ex e.H Z * u) G' Γ → ∃ x ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N, ∃ g, ProductFieldAutomorphism e.H.L g ∧
    coordinate_bounds_double_dim φ (bounded_bilinear_relation_complexity p e.H e.μ O * ex e.H Z * u) Γ N = g * x.map j
def ideal_matrix_condition : Prop := local_coefficient_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {p} e _ => ∀ (k : ℕ) (S : Submonoid (transform_compatible e.s.N e.W)), ↑S ⊆ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism →
  (∀ g ∈ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism, val_166 p k g 1 ∨ g ∈ growth_subalgebra.T e.H ⊤ → g ∈ S) → (∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ S, ∃ π,
    AuxiliaryHypotheses e.H π i ∧ (∀ ν (u : e.Wˣ), bounded_linear_family e.H π i ν → e.valuation_ring_endomorphism u = u → val_166 p 1 (h * e.H.exists_uniform_valuation_bound_of_is_algebraic ν u) (e.H.exists_uniform_valuation_bound_of_is_algebraic ν u * h)) ∧ ∃ (x : e.W) (v : _),
      IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j) → ↑S = satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism
end finite_scale_index.period_coordinate_list
