import P.GaloisEquivariantPlaneData_M89478
import P.RationalUltrascale_M19765

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

set_option linter.unusedVariables false

structure Ari_101 : Prop where
  differential_membership_iff : CMFieldProperties_1
  centre : SmoothCurve_1.valuation_tuple_compatibility
  sections : affine_chart_data
  geometric_valuation_data : exists_integral_model_1
  geometric_valuation_condition_10 : geometric_valuation_condition
  dedekind_domain_data : valuative_scheme_condition
  integral_subfield_condition : number_field_norm_condition_2
  number_field_condition_8 : absolute_value_comparison_3
  absolute_value_condition_10 : archimedean_bound_condition_3
  powers : valuation_extension_condition_2
  valuation_condition_8 : nonarchimedean_bound_condition_2
  valuation_growth_of_transcendental : torus_action_condition
  standard : dedekind_local_condition_1
  dedekind_domain_condition_17 : dedekind_global_condition_1
  algebra_condition : function_field_base_change_degree
  embedded_intermediate_field : adjoin_base_change_eq_top
  rank : witt_homogeneous_certificate.polynomial_map_family_condition
  cramer : witt_homogeneous_certificate.linear_system_solution_quot_size_bound
  PolynomialCoefficients_11 : witt_homogeneous_certificate.absolute_value_condition_12
  ideal_submodule_certificate : witt_homogeneous_certificate.number_field_absolute_value_bound_3

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K)

def UniformSectionFrameBounds (W : ValuationSubring K) : Prop := ∀ a : F, algebraMap F K a ∈ W ↔ a ∈ O

structure HomogeneousCoordinateCompatibility (B : Subalgebra O K) (θ : K) : Prop where
  ne : θ ≠ 0
  fin : Algebra.FiniteType O B
  exists_valuation_extension_adjoin : IsFractionRing B K
  red : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)
  der_100 : ∀ a ∈ B, d a / θ ∈ B
  log : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ c ∈ W, ∃ u, θ = c * (d u / u)
  normal : ∀ h, (∀ W : ValuationSubring K, SmoothCurve_1.Over F W → (B : Set K) ⊆ W → h ∈ W) → ∃ c : O, c ≠ 0 ∧ c • h ∈ B
  loc : ∀ W : ValuationSubring K, SmoothCurve_1.Over F W → (B : Set K) ⊆ W → ∀ z ∈ W, d z / θ ∈ W

variable {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K) (ch : ValuationSubring K → Fin n)

def padic_matrix_polynomial_condition (h : Fin n → K) : Prop :=
  ∀ W, UniformSectionFrameBounds O W → (∀ b ∈ B (ch W), d b / θ (ch W) ∈ W.nonunits) → h (ch W) ∈ W.nonunits

structure SmoothValuationAtlas (ν : ℕ) : Prop where
  patch : ∀ i, HomogeneousCoordinateCompatibility O d (B i) (θ i)
  cover : ∀ W, UniformSectionFrameBounds O W → (B (ch W) : Set K) ⊆ W
  count : ∀ h : Fin (ν + 1) → Fin n → K, (∀ k i, h k i ∈ B i) →
    ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧ padic_matrix_polynomial_condition O d B θ ch (∑ k, a k • h k)

def EquivariantDomainMap (w : ℕ) (φ : K) : Prop :=
  ∀ W : ValuationSubring K, SmoothCurve_1.Over F W → ∃ z ∈ W, ∃ c ∈ W, φ = c * d z ^ w

def Dua_100 (w : ℕ) {N : ℕ} (G : Fin N → K) : Prop := LinearIndependent F G ∧
  (∀ φ, EquivariantDomainMap d w φ ↔ φ ∈ Submodule.span F (.range G)) ∧
    ∀ a : Fin N → F, (∀ j, a j ∈ O) ↔ ∀ i, (∑ j, a j • G j) / θ i ^ w ∈ B i

end

def valuation_derivation_criterion_1 (p : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : ValuationSubring F),
    Derivation F K K → Prop) : Prop := number_field_extension_predicate_condition fun F K _ _ _ _ => ∀ (O : ValuationSubring F) (d : Derivation F K K),
  O ≠ ⊤ → d ≠ 0 → p O d

def derivation_frame_principle (p : ∀ {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F base_field]
    [Algebra K₀ K] [Algebra base_field K] (_ : Frame base_field K), Derivation F K₀ K₀ → Prop) : Prop :=
  number_field_extension_predicate_condition fun F K₀ _ _ _ _ => ∀ (K : Type) [Field K] [Algebra F base_field] [Algebra K₀ K] [Algebra base_field K] [Algebra F K]
    [IsScalarTower F K₀ K] [IsScalarTower F base_field K] [IsCurveFunctionField base_field K] (X : Frame base_field K) (d : Derivation F K₀ K₀),
    adjoin base_field (Set.range (algebraMap K₀ K)) = ⊤ → X.x ∈ Set.range (algebraMap K₀ K) →
    (∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a)) → p X d

def CenteredValuation : Prop := ∀ (F : Type) [Field F] [NumberField F] (O : ValuationSubring F), O ≠ ⊤ →
  IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O)

def arithmetic_norm_bound : Prop := ∀ (A B K : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] (δ : Derivation A B B)
  (φ : B →+* K), Algebra.FiniteType A B → mordell_derivation_hypothesis δ → (∃ b, φ (δ b) ≠ 0) → Function.Injective φ →
    ∀ W : ValuationSubring K, (∀ b, φ b ∈ W) → ∃ u, φ u ≠ 0 ∧ φ (δ u) ≠ 0 ∧ φ u / φ (δ u) ∈ W

def arithmetic_norm_comparison : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] (δ : Derivation A B B),
  relative_derivation_condition_1 δ → δ ≠ 0 → ∀ (p : Ideal B) [p.IsPrime], Algebra.FormallySmooth A (Localization.AtPrime p) → ∃ b, δ b ∉ p

def absolute_value_comparison : Prop := ∀ (κ Y : Type) [Field κ] [PerfectField κ] (k : Y → Type) [∀ y, Field (k y)]
  [∀ y, Algebra κ (k y)] (ν : ℕ), (∀ (Ω : Type) [Field Ω] [Algebra κ Ω], ENat.card (Σ y, k y →ₐ[κ] Ω) ≤ ν) →
    ∀ h : Fin (ν + 1) → ∀ y, k y, ¬LinearIndependent κ h

def number_field_extension_condition : Prop := valuation_derivation_criterion_1 fun {F K} _ _ _ _ O d => ∀ B θ, HomogeneousCoordinateCompatibility O d B θ →
  (∃ W : ValuationSubring K, UniformSectionFrameBounds O W ∧ (B : Set K) ⊆ W) →
  ∀ (N : ℕ) (h : Fin N → K), LinearIndependent F h → ∃ c : F, c ≠ 0 ∧ ∀ a : Fin N → F, ∑ j, a j • h j ∈ B →
    ∀ j, c * a j ∈ O

def submodule_fg_of_finite_dimensional_containment : Prop := valuation_derivation_criterion_1 fun {F K} _ _ _ _ O d => ∀ (n ν : ℕ) (B : Fin n → _) θ ch, SmoothValuationAtlas O d B θ ch ν →
  ∀ (w N : ℕ) (e : Fin N → K), LinearIndependent F e → (∀ φ, EquivariantDomainMap d w φ ↔ φ ∈ Submodule.span F (.range e)) →
    ∃ G : Fin N → K, Dua_100 O d B θ w G

def InvariantSpanningFamily : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (N ν : ℕ) (Λ : Submodule O (Fin N → O)),
  (∀ h : Fin (ν + 1) → Fin N → O, ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧ ∑ k, a k • h k ∈ Λ) →
    ∃ γ : Matrix (Fin N) (Fin N) O, IsUnit γ.det ∧ ∀ j : Fin N, ν ≤ j → γ j ∈ Λ

def bombieri_lang_condition : Prop := ∀ (K : Type) [Field K] (B : Subring K) (π : B) (p : Ideal B), IsNoetherianRing B →
  IsFractionRing B K → π ≠ 0 → (Ideal.span {π}).IsRadical → p ∈ (Ideal.span {π}).minimalPrimes →
    ∃ W : ValuationSubring K, (∀ f, f ∈ W ↔ ∃ a s : B, s ∉ p ∧ f = a / s) ∧ (∀ a : B, (a : K) ∈ W.nonunits ↔ a ∈ p) ∧
      (∀ f : K, f ≠ 0 → ∃ k : ℤ, W.valuation (f / (π : K) ^ k) = 1) ∧ IsCoatom W

def Closed_1 : Prop := valuation_derivation_criterion_1 fun {_ K} _ _ _ _ O d => ∀ B θ, HomogeneousCoordinateCompatibility O d B θ → ∃ T : Finset (ValuationSubring K),
  ∀ W ∉ T, UniformSectionFrameBounds O W → (B : Set K) ⊆ W → ∀ b ∈ B, ∃ p : Polynomial O, p.Monic ∧ Polynomial.aeval b p ∈ W.nonunits

def DifferentialMatrixModel : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve_1 F) (O : ValuationSubring F) [IsDiscreteValuationRing O]
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants_1 t a) = algebraMap F C.field a) ∧ (∀ x f, e f ∈ localRing_1 x ↔ f ∈ localRing_1 (i x)) ∧
      ∀ y, (∀ a : O, (constants_1 t a)⁻¹ ∈ localRing_1 y) → y ∈ Set.range i

def arithmetic_norm_estimate : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve_1 F) (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [LocallyOfFiniteType t]
  (i : C.X ⟶ 𝒳) (e : 𝒳.functionField ≃+* C.field) (U : 𝒳.Opens), GeometricallyReduced t →
  (∀ a : O, e (constants_1 t a) = algebraMap F C.field a) → (∀ x f, e f ∈ localRing_1 x ↔ f ∈ localRing_1 (i x)) →
  (∀ y, (∀ a : O, (constants_1 t a)⁻¹ ∈ localRing_1 y) → y ∈ Set.range i) → IsAffineOpen U → genericPoint 𝒳 ∈ U →
    ∃ B : Subalgebra O C.field, (B : Set C.field) = e '' exists_polynomial_of_independent_ratios U ∧ Algebra.FiniteType O B ∧
      IsFractionRing B C.field ∧ (∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)) ∧
      (∀ h, (∀ W : ValuationSubring C.field, SmoothCurve_1.Over F W → (B : Set C.field) ⊆ W → h ∈ W) →
        ∃ c : O, c ≠ 0 ∧ c • h ∈ B) ∧ ∀ W : ValuationSubring C.field, SmoothCurve_1.Over F W → (B : Set C.field) ⊆ W →
          ∀ z ∈ W, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ W ∧ s * z ∈ B

def CompatibleCoordinateModel : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (O : ValuationSubring F)
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] (i : C.X ⟶ 𝒳), O ≠ ⊤ → GeometricallyReduced t →
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants_1 t a) = algebraMap F C.field a) ∧ ∀ d : Derivation F C.field C.field, d ≠ 0 →
      ∀ U θ, regular_differential_on t U θ → ∃ B θ', HomogeneousCoordinateCompatibility O d B θ' ∧ (B : Set C.field) = e '' exists_polynomial_of_independent_ratios U ∧
        ∀ y ∈ U, (t.stalkMap y).hom.FormallySmooth → ∃ b ∈ exists_polynomial_of_independent_ratios U, is_unit_at y (e.symm (d (e b) / θ'))

def AffineRatioCover : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (O : ValuationSubring F) (ν : ℕ)
  (d : Derivation F C.field C.field), O ≠ ⊤ → d ≠ 0 → exists_integral_model_at_level C O ν →
    ∃ (n : ℕ) (B : Fin n → _) (θ : _) (ch : _), SmoothValuationAtlas O d B θ ch ν

def valuation_level_zero_of_frobenius_lift : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (O : ValuationSubring F), O ≠ ⊤ →
  C.frobenius_lift_condition O → exists_integral_model_at_level C O 0

def absolute_value_bound_condition_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (t : C.field), Transcendental F t →
  ∃ d : Derivation F C.field C.field, d t = 1 ∧ (∀ u, D F _ u = d u • D F _ t) ∧
    (∀ (m : ℕ) φ, φ • exists_joint_modular_model F m (D F _ t) ∈ C.tensor_differentials ∅ m ↔ EquivariantDomainMap d m φ) ∧ (∀ φ, φ • D F _ t ∈ C.filtered_piece_le_homogeneous_image ↔ EquivariantDomainMap d 1 φ) ∧
    ∀ (m : ℕ) φ v, local_differential_bound_1 (φ • exists_joint_modular_model F m (D F _ t)) v → ∀ W : ValuationSubring C.field,
      (∀ a, algebraMap F _ a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m

def torsion_conjecture : Prop := derivation_frame_principle fun {F K₀ K} _ _ _ _ _ _ _ _ _ _ => (∃ ρ : (base_field ≃ₐ[F] base_field) →* (K ≃+* K),
    (∀ γ c, ρ γ (algebraMap base_field K c) = algebraMap base_field K (γ c)) ∧ ∀ γ a, ρ γ (algebraMap K₀ K a) = algebraMap K₀ K a) ∧
  (∀ φ : K, (∀ j : K ≃+* K, (∀ a, j (algebraMap K₀ K a) = algebraMap K₀ K a) → j φ = φ) →
    φ ∈ Set.range (algebraMap K₀ K)) ∧
  ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e → LinearIndependent base_field (algebraMap K₀ K ∘ e)

def absolute_value_bound_5 : Prop := derivation_frame_principle fun {_ K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (w : ℕ) φ,
  EquivariantDomainMap d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0

def number_field_absolute_value_condition_9 : Prop := derivation_frame_principle fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ w : ℕ,
  X.R w 0 = Submodule.span base_field (algebraMap K₀ K '' {φ | EquivariantDomainMap d w φ}) ∧ finrank base_field (X.R 1 0) = prime_matrix_condition_of_siegel_geometry base_field K ∧
    (2 ≤ w → 2 ≤ prime_matrix_condition_of_siegel_geometry base_field K → ∃ e : Fin (dim (prime_matrix_condition_of_siegel_geometry base_field K) w) → K₀, LinearIndependent F e ∧
      ∀ φ, EquivariantDomainMap d w φ ↔ φ ∈ Submodule.span F (.range e))

def compatible_valuation_subring_extension : Prop := ∀ (K : Type) [Field K] [Algebra base_field K] (K' : Subfield K) (W : ValuationSubring K')
  (v : AbsoluteValue base_field ℝ), adjoin base_field (K' : Set K) = ⊤ → IsNonarchimedean v →
  (∀ a h, (⟨algebraMap base_field K a, h⟩ : K') ∈ W ↔ v a ≤ 1) → ∃ V, compatible_field_maps V v ∧ ∀ f : K', (f : K) ∈ V ↔ f ∈ W

def number_field_absolute_value_bound_6 : Prop := derivation_frame_principle fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (O : ValuationSubring F) (n : ℕ) (B : Fin n → _) θ,
  O ≠ ⊤ → (∀ i, HomogeneousCoordinateCompatibility O d (B i) (θ i)) → ∀ (w N : ℕ) (G : Fin N → K₀), Dua_100 O d B θ w G →
  ∀ v : AbsoluteValue base_field ℝ, (∀ a : F, v (up a) ≤ 1 ↔ a ∈ O) → ∀ (a : Fin N → base_field) (U : Finset K), (∀ j, v (a j) ≤ 1) →
    (∃ j, v (a j) = 1) → ∃ V, compatible_field_maps V v ∧ ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • algebraMap K₀ K (G j) ∈ V

def finite_place_condition_of_smooth_atlas : Prop := derivation_frame_principle fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (n' : ℕ) (C : GaloisEquivariantPlaneData F K n') (l : FinitePlace F)
  (O : ValuationSubring F) (n ν : ℕ) (B : Fin n → _) θ ch, 2 ≤ prime_matrix_condition_of_siegel_geometry base_field K → (∀ a, a ∈ O ↔ l a ≤ 1) →
  (∀ y, C.cartier_image_condition F y ↔ y ∈ Set.range (algebraMap K₀ K)) → SmoothValuationAtlas O d B θ ch ν → finite_place_condition_at_indices C X (prime_matrix_condition_of_siegel_geometry base_field K) l ν

def absolute_value_normalization_9 : Prop := derivation_frame_principle fun {F K₀ K} _ _ _ _ _ _ _ _ X _ => ∀ (σ : base_field →+* ℂ) (m i : ℕ) (φ t : K₀)
  (q p : Polynomial base_field), 2 ≤ m → 0 < i → algebraMap K₀ K t = X.x → Polynomial.aeval (AdjoinSimple.gen base_field X.x) p =
    Algebra.trace base_field⟮X.x⟯ K ((algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i) →
    ∫⁻ T : ℂ, ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2) ≤
      embedding_pair_size (σ.comp (algebraMap F base_field)) m φ t

def embedding_order_of_pair_size_le_one : Prop := derivation_frame_principle fun {E K₁ K} _ _ _ _ _ _ _ _ X _ => ∀ (F : Type) [Field F] [Algebra F base_field] (n : ℕ)
  (C : GaloisEquivariantPlaneData F K n) (σ : base_field →+* ℂ) (m : ℕ) (φ t : K₁), 2 ≤ m → algebraMap K₁ K t = X.x →
  (∀ y, C.cartier_image_condition F y → y ∈ Set.range (algebraMap K₁ K)) → embedding_pair_size (σ.comp (algebraMap E base_field)) m φ t ≤ 1 →
    embedding_order_condition C X σ m (algebraMap K₁ K φ)

def cartier_image_on_subfield_closure : Prop := derivation_frame_principle fun {F K₀ K} _ _ _ _ _ _ _ _ _ _ => ∀ (n : ℕ) (z : Fin 2 → K₀)
  (G : MvPolynomial (Fin 2) F), QuadraticAlgebraPresentation n z G →
  ∃ C : GaloisEquivariantPlaneData F K n, finrank ℚ F * C.H ≤ bivariate_height_1 G ∧ 0 ≤ C.H ∧ (∀ y, C.cartier_image_condition F y ↔ y ∈ Set.range (algebraMap K₀ K)) ∧
    ∀ (E : Type) [Field E] [Algebra E base_field], ∀ y ∈ Subfield.closure
      (Set.range (algebraMap K₀ K) ∪ Set.range fun a : E => algebraMap base_field K (up a)), C.cartier_image_condition E y

def differential_parameter_change : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve_1 E) (m : ℕ) (t t' : C.field), 0 < m →
  Transcendental E t → Transcendental E t' → ∃ c : C.field, c ≠ 0 ∧ ∀ s,
    s • exists_joint_modular_model E m (D E _ t) = (s * c) • exists_joint_modular_model E m (D E _ t') ∧ ∀ σ, C.paired_integrals_eq_diagonal σ m s t = embedding_pair_size σ m (s * c) t'

def Tow_100 : Prop := ∀ (F E K₀ K₁ : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field K₀] [Field K₁]
  [Algebra F E] [Algebra F K₀] [Algebra E K₁] (i : K₀ →+* K₁) (t : K₀) (d₀ : Derivation F K₀ K₀)
  (d₁ : Derivation E K₁ K₁), IsFunctionField_1 F K₀ → IsFunctionField_1 E K₁ →
  (∀ a, i (algebraMap F _ a) = algebraMap E _ (algebraMap F E a)) → adjoin E (Set.range i) = ⊤ → d₀ t = 1 →
  d₁ (i t) = 1 → ∃ (K : Type) (_ : Field K) (_ : Algebra F base_field) (_ : Algebra E base_field) (_ : Algebra base_field K)
    (_ : Algebra K₀ K) (_ : Algebra K₁ K) (_ : Algebra F K) (_ : Algebra E K) (_ : IsScalarTower F K₀ K)
    (_ : IsScalarTower F base_field K) (_ : IsScalarTower E K₁ K) (_ : IsScalarTower E base_field K) (_ : IsCurveFunctionField base_field K)
    (X : Frame base_field K), (∀ a : F, up (algebraMap F E a) = up a) ∧ (∀ a, algebraMap K₁ K (i a) = algebraMap K₀ K a) ∧
      adjoin base_field (Set.range (algebraMap K₀ K)) = ⊤ ∧ X.x = algebraMap K₀ K t ∧
      (∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d₀ a)) ∧ ∀ a, X.D (algebraMap K₁ K a) = algebraMap K₁ K (d₁ a)

def closed_absolute_value_bound : Prop := CenteredValuation
def closed_absolute_value_extension_condition : Prop := Ari_101 → arithmetic_norm_bound
def absolute_value_restriction_condition_2 : Prop := Ari_101 → arithmetic_norm_comparison
def closed_absolute_value_product_condition : Prop := absolute_value_comparison
def extension_condition_of_finite_place_and_integral : Prop := Ari_101 → CenteredValuation → number_field_extension_condition
def integral_ideal_condition_of_interpolation : Prop := CenteredValuation → number_field_extension_condition → submodule_fg_of_finite_dimensional_containment
def absolute_value_sum_condition : Prop := InvariantSpanningFamily
def absolute_value_power_condition_1 : Prop := bombieri_lang_condition
def archimedean_estimate_reduction : Prop := CenteredValuation → bombieri_lang_condition → Closed_1
def valuation_field_extension_property : Prop := DifferentialMatrixModel
def closed_number_field_norm_condition : Prop := Ari_101 → arithmetic_norm_estimate
def arithmetic_norm_condition : Prop := Ari_101 → CenteredValuation → arithmetic_norm_bound → arithmetic_norm_comparison → DifferentialMatrixModel → arithmetic_norm_estimate → CompatibleCoordinateModel
def affine_ratio_cover_of_prime_independence : Prop := Ari_101 → CenteredValuation → absolute_value_comparison → CompatibleCoordinateModel → AffineRatioCover
def closed_absolute_value_height_bound : Prop := Ari_101 → CenteredValuation → valuation_level_zero_of_frobenius_lift
def closed_absolute_value_bound_condition : Prop := Ari_101 → absolute_value_bound_condition_6
def closed_archimedean_bound : Prop := Ari_101 → torsion_conjecture
def closed_nonarchimedean_bound : Prop := Bou_101 → Ari_101 → absolute_value_bound_5
def closed_local_height_condition : Prop := Bou_101 → torsion_conjecture → absolute_value_bound_5 → number_field_absolute_value_condition_9
def global_height_condition : Prop := compatible_valuation_subring_extension
def embedding_bound_2 : Prop := CenteredValuation → bombieri_lang_condition → torsion_conjecture → compatible_valuation_subring_extension → number_field_absolute_value_bound_6
def conjugate_bound : Prop := CenteredValuation → submodule_fg_of_finite_dimensional_containment → InvariantSpanningFamily → Closed_1 → number_field_absolute_value_condition_9 → number_field_absolute_value_bound_6 → finite_place_condition_of_smooth_atlas
def closed_norm_comparison_condition : Prop := Ari_101 → absolute_value_normalization_9
def scheme_norm_condition : Prop := Bou_101 → Ari_101 → absolute_value_normalization_9 → embedding_order_of_pair_size_le_one
def closed_place_bound : Prop := torsion_conjecture → cartier_image_on_subfield_closure
def closed_height_comparison_condition : Prop := Ari_101 → differential_parameter_change
def tower_constants_of_height_interpolation : Prop := Bou_101 → Ari_101 → Tow_100
def prime_polynomial_reduction_2 : Prop := Ari_101 → AffineRatioCover → valuation_level_zero_of_frobenius_lift → absolute_value_bound_condition_6 → torsion_conjecture → number_field_absolute_value_condition_9 → finite_place_condition_of_smooth_atlas → embedding_order_of_pair_size_le_one → cartier_image_on_subfield_closure →
  differential_parameter_change → Tow_100 → (∀ g, 2 ≤ g → sharp_mordell_conjecture_for_genus g) → dedekind_weight_condition_2 → vojta_point_inequality

end w_arith.ValuedFieldExtensions_5.Scheme
