import P.DifferentialValuationTransfer_M41286

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1
open Cone

def residue_approximation_by_base_field : Prop := ∀ (K₁ K : Type) [Field K₁] [Field K] [Algebra K₁ K] (V : ValuationSubring K) (y : K)
  (F : Polynomial K₁), IntermediateField.adjoin K₁ {y} = ⊤ → F.Monic → (∀ i, algebraMap K₁ K (F.coeff i) ∈ V) →
  Polynomial.aeval y F = 0 → V.valuation (Polynomial.aeval y F.derivative) = 1 → V.valuation (y - 1) < 1 →
    ∀ h ∈ V, ∃ a : K₁, V.valuation (h - algebraMap K₁ K a) < 1

def ValuationIntegralityCriterion : Prop := ∀ (L K : Type) [Field L] [Field K] (O : ValuationSubring L) (g : ℕ) (D : FixedPairDecomposition O g)
  [Algebra (D.map O.subtype).ring K] [IsFractionRing (D.map O.subtype).ring K], D.theta_value_entry_nonvanishing →
  ∃ (V : ValuationSubring K) (red : V →+* (ResidueField O)⸨X⸩), (∀ h, red h = 0 ↔ V.valuation (h : K) < 1) ∧
    ∀ y : (D.map O.subtype).ring, (algebraMap _ K y ∈ V ↔ BoundedFiltration O y.1) ∧
      (∀ y₀ ∈ D.ring, y₀.map O.subtype = y.1 → ∃ h : V, (h : K) = algebraMap _ K y ∧ red h = y₀.map (residue O)) ∧
      (y ≠ 0 → ∃ (a : L) (y₀ : O⸨X⸩), y₀ ∈ D.ring ∧ y₀.map (residue O) ≠ 0 ∧ y.1 = a • y₀.map O.subtype)

def intermediate_field_valuation_principle : Prop := ∀ (L : Type) [Field L] (O : ValuationSubring L) (g : ℕ) (D : FixedPairDecomposition O g) (D' : FixedPairDecomposition L g)
  (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩), 0 < g → IsUnit (small g : O) → D.theta_value_entry_nonvanishing → D'.theta_value_entry_nonvanishing → D'.RelatedMatrixImages → (D.map O.subtype).OrderedFamilyIso D' 1 Φ →
    (∀ p ∈ standard_monomials g, O.valuation (D'.c p.1 p.2) < 1) → (D.map (residue O)).CoprimeTripleSequence

def prime_power_bound_condition : Prop := ∀ g S₀ Q co cell, 0 < g → Isw_100 g S₀ Q co cell → ∀ (L : Type) [Field L] [CharZero L],
  (∀ C : FixedPairDecomposition L g, C.IsForm_1 S₀ → (Q.DifferentialGenericPoint (C.exists_embedding_tensor_retraction co) ↔ C.pair_decomposition_condition fun _ : Unit => 1) ∧
    (∀ S : Subring L, IsUnit (small g : S) → (∀ p, C.exists_embedding_tensor_retraction co p ∈ S) → ∃ C₀ : FixedPairDecomposition S g, C₀.IsForm_1 S₀ ∧ C₀.map S.subtype = C) ∧
    (Q.finite_lattice_configuration (C.exists_embedding_tensor_retraction co) → ∃ (r : ℕ) (C' : Fin r → FixedPairDecomposition L g), C.pair_decomposition_compatibility C')) ∧
  (∀ C C' : FixedPairDecomposition L g, C.theta_value_entry_nonvanishing → C'.theta_value_entry_nonvanishing → C.RelatedMatrixImages → C'.RelatedMatrixImages → C.card_mul_error_le = C'.card_mul_error_le → C.exists_embedding_tensor_retraction co = C'.exists_embedding_tensor_retraction co → C = C') ∧
  ∀ (O : ValuationSubring L) (D : FixedPairDecomposition L g) S, IsUnit (small g : O) → D.theta_value_entry_nonvanishing → D.RelatedMatrixImages → D.card_mul_error_le = cell S →
    (∀ p, D.exists_embedding_tensor_retraction co p ∈ O) → ∃ D₀ : FixedPairDecomposition O g, D₀.theta_value_entry_nonvanishing ∧ D₀.map O.subtype = D ∧
      ((∃ l, O.valuation (MvPolynomial.aeval (D.exists_embedding_tensor_retraction co) (Q.δ S l)) = 1) ↔ D₀.pair_decomposition_condition fun _ : Unit => 1)

def divisor_space_polynomial_system_condition : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C D : FixedPairDecomposition R g), 0 < g → C.theta_value_entry_nonvanishing →
  (∀ (μ : Rˣ) C' D' S b, C.ScaleHierarchy μ C' → D.ScaleHierarchy μ D' → C.pair_decomposition_compatible_1 S b D → ∃ b', C'.pair_decomposition_compatible_1 S b' D') ∧
  (∀ μ Φ, D.theta_value_entry_nonvanishing → C.OrderedFamilyIso D μ Φ → (C.pair_decomposition_condition fun _ : Unit => 1) → D.pair_decomposition_condition fun _ : Unit => 1) ∧
  ((C.pair_decomposition_condition fun _ : Unit => 1) → ∀ (L : Type) [Field L] (ρ : R →+* L), ¬ (C.map ρ).CoprimeTripleSequence)

def equivariant_radial_contraction_principle : Prop := system_principle System.EquivariantRadialContraction

def torus_place_compatibility : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  (w : FinitePlace F) (O : Subring F), (∀ a, a ∈ O ↔ w a ≤ 1) → ∀ v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w},
  ∃ (O' K' L : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
    (_ : IsAdicComplete (maximalIdeal O') O') (_ : Field K') (_ : Algebra O' K') (_ : IsFractionRing O' K') (_ : Field L)
    (ρ : O →+* O') (ρ' : F →+* K') (τ : K' →+* L) (ι : E →+* L), (algebraMap O' K').comp ρ = ρ'.comp O.subtype ∧
      τ.comp ρ' = ι.comp (algebraMap F E) ∧ ∀ (a : E) (b : K'), ι a = τ b →
        (v a ≤ 1 ↔ b ∈ (algebraMap O' K').range) ∧ ∃ c : F, v a = v (algebraMap F E c)

def global_valuation_estimate : Prop := ∀ g S₀ Q co cell, 0 < g → Isw_100 g S₀ Q co cell → ∀ (F : Type) [Field F] [NumberField F]
  (C : FixedPairDecomposition F g) (S : Set (FinitePlace F)), C.IsForm_1 S₀ → (∀ w ∉ S, ∃ (O : Subring F) (D : FixedPairDecomposition O g) (μ : Fˣ)
    (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.theta_value_entry_nonvanishing ∧ D.pair_decomposition_condition (fun _ : Unit => 1) ∧ C.OrderedFamilyIso (D.map O.subtype) μ Ψ) →
    Q.ThetaValueCompatibility (C.exists_embedding_tensor_retraction co) S

def number_field_local_condition_17 : Prop := ∀ (n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (U : BoundaryClosedFlags X n)
  (V : BoundaryClosedFlags Y 1) (ι : Y → X) (A : Tow_100 X) (ψ θ : X → ℝ), U.radial_contraction_condition → V.radial_contraction_condition → ContinuousOn ι V.Ω →
  Set.MapsTo ι V.Ω U.Ω → (∀ i, V.is_differentiable_function fun y => U.p (ι y) i) → U.IsMeromorphicUnitAtCusp ψ → U.IsMeromorphicUnitAtCusp θ → U.Le 0 θ → A.boundary_flag_condition U ψ →
  A.bounded_polynomial_representation_1 U θ → V.Le (θ ∘ ι) 0 → V.Le (ψ ∘ ι) 0 ∧ V.Le 0 (ψ ∘ ι)

def IntegralDerivationHypotheses : Prop := equivariant_radial_contraction_principle ∧ valuation_derivation_condition_2 ∧ differential_valuation_condition_1 ∧ core_arithmetic_condition_2

end w_arith.PolynomialLinearAlgebra_1.Genus_1
