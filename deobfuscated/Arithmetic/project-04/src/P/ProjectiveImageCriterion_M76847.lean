import P.BoundedFiltration_M28454
import P.LocalSeriesGrowth_M40118

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def FixedPairDecomposition.fif_100 (C : FixedPairDecomposition R g) {a : ℕ} (b : Fin a → R) : R⸨X⸩ := C.f a + ∑ h, b h • C.f h

def FixedPairDecomposition.pair_decomposition_compatibility_1 (C : FixedPairDecomposition R g) (S : Finset ℕ) (b : Fin (2 * g) → R) (C' : FixedPairDecomposition R g) : Prop :=
  (∀ h : Fin (2 * g), h.1 ∈ C.card_mul_error_le → b h = 0) ∧ C'.theta_value_entry_nonvanishing ∧ C'.card_mul_error_le = S ∧
    ∃ Φ, C.OrderedFamilyIso C' 1 Φ ∧ Φ (C.fif_100 b) = single (-(2 * g : ℕ) : ℤ) 1

def FixedPairDecomposition.pair_decomposition_compatible_1 (C : FixedPairDecomposition R g) (S : Finset ℕ) (b : Fin (2 * g) → R) (C' : FixedPairDecomposition R g) : Prop :=
  C.pair_decomposition_compatibility_1 S b C' ∧ C'.RelatedMatrixImages ∧ IsUnit C'.exists_section_derivative_matrix

def FixedPairDecomposition.alg_hom_eq_of_separable_pow (C : FixedPairDecomposition R g) (h : ℕ) : R := (C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ))

def FixedPairDecomposition.pair_decomposition_compatibility (C : FixedPairDecomposition R g) {ι : Type} (C' : ι → FixedPairDecomposition R g) : Prop := (∀ a, ∃ b, C.pair_decomposition_compatible_1 (C' a).card_mul_error_le b (C' a)) ∧
  ∀ (L : Type) [Field L] (ρ : R →+* L) S b (D : FixedPairDecomposition L g), (C.map ρ).pair_decomposition_compatible_1 S b D → ∃ a, D = (C' a).map ρ

def FixedPairDecomposition.pair_decomposition_condition (C : FixedPairDecomposition R g) {ι : Type} (δ : ι → R) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  (∃ l, ρ (δ l) ≠ 0) ↔ IsIntegrallyClosed (C.map ρ).ring

def number_field_size_condition : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : FixedPairDecomposition R g), 0 < g → IsUnit (small g : R) → C.theta_value_entry_nonvanishing →
  (∀ S b C', C.pair_decomposition_compatibility_1 S b C' → C'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 ∧
    (∀ C'', C.pair_decomposition_compatibility_1 S b C'' → C'' = C') ∧ ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'),
      (C.map ρ).pair_decomposition_compatibility_1 S (ρ ∘ b) (C'.map ρ)) ∧
  ∀ C' Φ, C'.theta_value_entry_nonvanishing → C.OrderedFamilyIso C' 1 Φ → C'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 → ∃ b, C.pair_decomposition_compatibility_1 C'.card_mul_error_le b C' ∧
    Φ (C.fif_100 b) = single (-(2 * g : ℕ) : ℤ) 1

def pair_compatibility_polynomial_criterion : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : FixedPairDecomposition R g) (S : Finset ℕ), 0 < g →
  IsUnit (small g : R) → C.theta_value_entry_nonvanishing → ∃ (P : Fin (4 * g) → MvPolynomial (Fin (2 * g)) R) (m : MvPolynomial (Fin (2 * g)) R),
    ∀ (R' : Type) [CommRing R'] [Nontrivial R'] (ρ : R →+* R') (b : Fin (2 * g) → R'),
      (∃ C', (C.map ρ).pair_decomposition_compatible_1 S b C') ↔ IsUnit (m.eval₂ ρ b) ∧ ∀ i, (P i).eval₂ ρ b = 0

def absolute_value_compatibility : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : FixedPairDecomposition R g) (I : Ideal R) (b : Fin (2 * g) → R), 0 < g →
  IsUnit (small g : R) → C.theta_value_entry_nonvanishing → C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 → I ≤ Ideal.jacobson ⊥ → (∀ h, b h ∈ I) →
  (∀ h : Fin (2 * g), h.1 ∈ C.card_mul_error_le → b h = 0) → ∃ C', C.pair_decomposition_compatibility_1 C.card_mul_error_le b C' ∧ (∀ j w, C'.c j w - C.c j w ∈ I) ∧
    ∀ h < 2 * g, (2 * g : ℕ) * (C'.alg_hom_eq_of_separable_pow h - C.alg_hom_eq_of_separable_pow h) - ∑ h', b h' * C.conjugate_dual_list_criterion C.top (single (2 * g + 1 : ℤ) 1 *
      C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))) ∈ I ^ 2

def rational_exponent_condition : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C C' C'' : FixedPairDecomposition R g) (S : Finset ℕ) (I : Ideal R)
  (b b' : Fin (2 * g) → R), 0 < g → IsUnit (small g : R) → C.theta_value_entry_nonvanishing → I ^ 2 = ⊥ → (∀ h, b h - b' h ∈ I) →
    C.pair_decomposition_compatible_1 S b C' → C.pair_decomposition_compatible_1 S b' C'' → b = b'

def BoundedIntegralPolynomialData : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : FixedPairDecomposition R g), 0 < g → IsUnit (small g : R) → C.theta_value_entry_nonvanishing →
  C.BlockNormalForm → IsUnit C.exists_section_derivative_matrix ∧ (∃ b C', C.pair_decomposition_compatible_1 C.card_mul_error_le b C' ∧ C'.BlockNormalForm) ∧
    ∀ C' Φ, C.RelatedMatrixImages → C'.theta_value_entry_nonvanishing → C'.RelatedMatrixImages → C'.card_mul_error_le = C.card_mul_error_le → C.OrderedFamilyIso C' 1 Φ → C' = C ∧ Φ = AlgEquiv.refl

def exists_unit_multiplier_extension : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C : FixedPairDecomposition K g) (μ : Kˣ), C.theta_value_entry_nonvanishing →
  (∀ C' Φ Ψ, 0 < g → (small g : K) ≠ 0 → C.OrderedFamilyIso C' μ Φ → C.OrderedFamilyIso C' μ Ψ → Φ = Ψ) ∧
  (∀ Φ, has_unit_multiplier μ Φ → ∃ C' : FixedPairDecomposition K g, C'.theta_value_entry_nonvanishing ∧ C'.BlockNormalForm ∧ C.OrderedFamilyIso C' μ Φ) ∧ ∀ ι : C.ring →ₐ[K] K⸨X⸩,
    (∀ f, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : K) ^ f.1.order * f.1.leadingCoeff) →
      ∃ Φ, has_unit_multiplier μ Φ ∧ ∀ f, ι f = Φ f.1

def number_field_absolute_bound : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] (g : ℕ)
  (C : FixedPairDecomposition O g), 0 < g → IsUnit (small g : O) → C.theta_value_entry_nonvanishing → (C.map (residue O)).BlockNormalForm → ∃ b C', C.pair_decomposition_compatible_1 C.card_mul_error_le b C'

def ideal_sheaf_locus_condition : Prop := ∀ (R K σ τ : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K]
  [Finite σ] (P : τ → MvPolynomial σ R) (m : MvPolynomial σ R), (∀ b b' : σ → DualNumber K, (∀ i, (b i).fst = (b' i).fst) →
    IsUnit (MvPolynomial.aeval b m) → (∀ i, MvPolynomial.aeval b (P i) = 0 ∧ MvPolynomial.aeval b' (P i) = 0) → b = b') →
  ∃ (Z : Finset (σ → K)) (T : Finset K), (∀ b, b ∈ Z ↔ MvPolynomial.aeval b m ≠ 0 ∧ ∀ i, MvPolynomial.aeval b (P i) = 0) ∧
    ∀ R' : Subalgebra R K, (T : Set K) ⊆ R' → ∀ (L : Type) [Field L] (ρ : R' →+* L) (b : σ → L),
      m.eval₂ (ρ.comp (algebraMap R R')) b ≠ 0 → (∀ i, (P i).eval₂ (ρ.comp (algebraMap R R')) b = 0) →
        ∃ z : σ → R', (fun i => (z i : K)) ∈ Z ∧ b = ρ ∘ z

def fixed_pair_decomposition_over_subalgebras : Prop := ∀ (R K : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K]
  (g : ℕ) (C : FixedPairDecomposition R g), 0 < g → IsUnit (small g : R) → C.theta_value_entry_nonvanishing → ∃ T : Finset K, ∀ R' : Subalgebra R K,
    (T : Set K) ⊆ R' → ∃ (r : ℕ) (C' : Fin r → FixedPairDecomposition R' g), (C.map (algebraMap R R')).pair_decomposition_compatibility C'

def place_height_condition : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
  (∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
    (_ : IsAdicComplete (maximalIdeal O') O') (ρ : O →+* O'), Function.Injective ρ ∧
      (maximalIdeal O).map ρ = maximalIdeal O' ∧ Function.Surjective ((residue O').comp ρ)) ∧
  ∀ M : ℕ, ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (ρ : O →+* O'),
    Function.Injective ρ ∧ (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ (M + 1)

def ProjectiveImageCriterion : Prop := ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : FixedPairDecomposition K g), 0 < g → C.theta_value_entry_nonvanishing →
  (∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, laurent_series_condition j y ∧ BoundedFiltration (algebraMap O K).range y) →
  (∀ h < 2 * g, ∃ a ≠ (0 : K), BoundedFiltration (algebraMap O K).range (a • C.f h)) →
    ∃ D : FixedPairDecomposition O g, D.theta_value_entry_nonvanishing ∧ (D.map (algebraMap O K)).ring = C.ring ∧ (D.map (residue O)).BlockNormalForm

def valuation_compatible_subalgebra : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : FixedPairDecomposition K g) (C' : ι → FixedPairDecomposition K g) (D : FixedPairDecomposition O g) (μ : Kˣ) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), 0 < g →
  IsUnit (small g : O) → C.theta_value_entry_nonvanishing → C.pair_decomposition_compatibility C' → D.theta_value_entry_nonvanishing → C.OrderedFamilyIso (D.map (algebraMap O K)) μ Φ →
    ∃ (a : ι) (D' : FixedPairDecomposition O g) (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩), D'.theta_value_entry_nonvanishing ∧ (C' a).ScaleHierarchy μ (D'.map (algebraMap O K)) ∧
      D.OrderedFamilyIso D' 1 Ψ ∧ (D'.map (residue O)).BlockNormalForm

def CompactDomainData : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (g : ℕ) (D : FixedPairDecomposition O g), 0 < g → IsUnit (small g : O) →
  D.theta_value_entry_nonvanishing → (D.map (residue O)).CoprimeTripleSequence → ∃ (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩) (y : ℕ → O⸨X⸩), has_unit_multiplier 1 Ψ ∧
    filtered_submodule_condition g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y ∧
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), BoundedFiltration (maximalIdeal O) (y j - single (-(j : ℤ)) 1)

def period_witness_condition : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : FixedPairDecomposition K g) (C' : ι → FixedPairDecomposition K g) (μ : Kˣ), 0 < g → IsUnit (small g : O) → C.theta_value_entry_nonvanishing →
  C.pair_decomposition_compatibility C' → (∃ a, ∀ p ∈ standard_monomials g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∈ (algebraMap O K).range) →
  (∀ a, ∃ p ∈ standard_monomials g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∉ algebraMap O K '' maximalIdeal O) →
    ∃ (a : ι) (D : FixedPairDecomposition O g), D.theta_value_entry_nonvanishing ∧ (C' a).ScaleHierarchy μ (D.map (algebraMap O K)) ∧ ¬ (D.map (residue O)).CoprimeTripleSequence

def projective_image_absolute_value_bound_condition : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C : FixedPairDecomposition K g), 0 < g → C.theta_value_entry_nonvanishing →
  (C.CoprimeTripleSequence → ¬ IsIntegrallyClosed C.ring) ∧ ((small g : K) ≠ 0 → C.RelatedMatrixImages → (∀ p ∈ standard_monomials g, C.c p.1 p.2 = 0) → C.CoprimeTripleSequence) ∧
  (∀ C' μ Φ, C.OrderedFamilyIso C' μ Φ → C.CoprimeTripleSequence → C'.CoprimeTripleSequence) ∧ ∀ (L : Type) [Field L] (ρ : K →+* L), C.CoprimeTripleSequence → (C.map ρ).CoprimeTripleSequence

def is_search_approximation : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (g a b : ℕ) (C : FixedPairDecomposition L g) (y z : C.ring)
  (F : MvPolynomial (Fin 2) L), C.theta_value_entry_nonvanishing → 0 < a → 0 < b → a.Coprime b → laurent_series_condition a y.1 → laurent_series_condition b z.1 →
  matrix_local_bound a b y.1 z.1 F → (F.coeff 0 = 0 ↔ ∃ χ : C.ring →ₐ[L] L, χ y = 0 ∧ χ z = 0) ∧ ∀ χ : C.ring →ₐ[L] L,
    (MvPolynomial.eval ![χ y, χ z] (MvPolynomial.pderiv 1 F) ≠ 0 ↔
      (∀ χ' : C.ring →ₐ[L] L, χ' y = χ y → χ' z = χ z → χ' = χ) ∧
        RingHom.ker χ ≤ Ideal.span {y - algebraMap L _ (χ y)} ⊔ RingHom.ker χ ^ 2)

def geometrically_integrally_closed : Prop := ∀ g : ℕ, (∀ (L : Type) [Field L] [IsAlgClosed L] (C : FixedPairDecomposition L g), C.theta_value_entry_nonvanishing →
    ((IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ y ∈ RingHom.ker χ,
      RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2) ∧ (∀ χ : C.ring →ₐ[L] L, ¬ RingHom.ker χ ≤ RingHom.ker χ ^ 2) ∧
    ∀ (a : ℕ) (y : C.ring), y ≠ 0 → y.1.order = -a → {χ : C.ring →ₐ[L] L | χ y = 0}.encard ≤ a)) ∧
  ∀ (R : Type) [CommRing R] (C : FixedPairDecomposition R g), C.theta_value_entry_nonvanishing → Algebra.Smooth R C.ring →
    ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), IsIntegrallyClosed (C.map ρ).ring

def global_absolute_value_estimate : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (g : ℕ) (C : FixedPairDecomposition R g), 0 < g → IsUnit (small g : R) →
  C.theta_value_entry_nonvanishing → ∃ (r : ℕ) (δ : Fin r → R), C.pair_decomposition_condition δ

def absolute_value_height_comparison : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  laurent_genus_condition g A → ∃ (C : FixedPairDecomposition F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), C.theta_value_entry_nonvanishing ∧ C.BlockNormalForm ∧ C.RelatedMatrixImages ∧ C.pair_decomposition_condition (fun _ : Unit => 1) ∧
    has_unit_multiplier 1 Φ ∧ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring ∧ ∀ w : NumberField.FinitePlace F, GoodReduction_1 g A w.1 →
      ∃ (O : Subring F) (D : FixedPairDecomposition O g) (μ : Fˣ) (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.theta_value_entry_nonvanishing ∧
        D.pair_decomposition_condition (fun _ : Unit => 1) ∧ C.OrderedFamilyIso (D.map O.subtype) μ Ψ

def absolute_value_uniform_bound_1 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (C : FixedPairDecomposition F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (D : FixedPairDecomposition E g) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ), C.theta_value_entry_nonvanishing →
  has_unit_multiplier 1 Φ → A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring → D.theta_value_entry_nonvanishing → (C.map (algebraMap F E)).OrderedFamilyIso D 1 Ψ → μ ≠ 0 →
  (∀ j ∈ Set.Icc (2 * g) (4 * g), ∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) → ∃ ι : A →ₐ[F] E⸨X⸩, local_series_growth g v ι μ

end w_arith.PolynomialLinearAlgebra_1.Genus_1
