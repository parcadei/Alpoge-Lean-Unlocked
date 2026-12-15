module
public import P.AffineFunctionFieldModel_M24128
public import P.AbelianVariety_M21423

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Height Module
open scoped nonZeroDivisors

section DifferentialExactness
variable (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

def RegularOn_1 (R : Set K) (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (f : Fin n → Fin g → K), (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
    ω = ∑ j, a j • exteriorPower.ιMulti K g fun i => KaehlerDifferential.D L K (f j i)

def IsSmoothPlace_1 (O : Subalgebra (𝓞 L) K) : Prop :=
  (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def smoothMultipliers_1 (R : Type) [CommRing R] [Algebra R L] (ω : ⋀[K]^g Ω[K⁄L]) : Set L :=
  {c | ∀ O, IsSmoothPlace_1 L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
    RegularOn_1 L O (algebraMap L K c • ω)}
end DifferentialExactness

variable {L : Type} [Field L]

structure SmoothSeparatedModel (A : AbelianVariety_1 L) (R : Type) [CommRing R] [Algebra R L] where
  left : Scheme.{0}
  hom : left ⟶ Spec (.of R)
  smooth : Smooth hom
  separated : IsSeparated hom
  quasi_compact : QuasiCompact hom
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : A.toOver.left ⟶ left
  isPullback : IsPullback tangent_finrank_eq_trdeg_of_adjoin_eq_top A.toOver.hom hom (Spec.map (CommRingCat.ofHom (algebraMap R L)))

namespace SmoothSeparatedModel
variable {A : AbelianVariety_1 L} {R : Type} [CommRing R] [Algebra R L] (𝒩 : SmoothSeparatedModel A R)

def lang_silverman_conjecture : Prop := ∀ (Y Y' : Scheme.{0}) (y : Y ⟶ Spec (.of R)) (y' : Y' ⟶ Spec (.of L)) (j : Y' ⟶ Y),
  Smooth y → IsPullback j y' y (Spec.map (CommRingCat.ofHom (algebraMap R L))) →
    ∀ φ : Y' ⟶ A.toOver.left, φ ≫ A.toOver.hom = y' → ∃! f : Y ⟶ 𝒩.left, f ≫ 𝒩.hom = y ∧ j ≫ f = φ ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top

def localRing_1 (z : 𝒩.left) : Set A.coordinate_field_of_two_families :=
  {x | ∃ (U : 𝒩.left.Opens) (_ : z ∈ U) (_ : Nonempty (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ⁻¹ᵁ U)) (s : Γ(𝒩.left, U)),
    x = A.toOver.left.germToFunctionField (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ⁻¹ᵁ U) (𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top.app U s)}

def root_relation_subgroup {g : ℕ} (ω : ⋀[A.coordinate_field_of_two_families]^g Ω[A.coordinate_field_of_two_families⁄L]) : Set L :=
  {c | ∀ z, RegularOn_1 L (𝒩.localRing_1 z) (algebraMap L A.coordinate_field_of_two_families c • ω)}
end SmoothSeparatedModel

def lang_silverman_model_condition (P : ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AbelianVariety_1 L),
    SmoothSeparatedModel A R → Prop) : Prop :=
  ∀ (L R : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R] [Algebra R L] [IsScalarTower (𝓞 L) R L]
    (S : Submonoid (𝓞 L)) [IsLocalization S R] (A : AbelianVariety_1 L) (𝒩 : SmoothSeparatedModel A R), P L R A 𝒩

def ComplexPeriodPresentation : Prop := lang_silverman_model_condition fun L R _ _ _ A 𝒩 => 𝒩.lang_silverman_conjecture ∨ IsProper 𝒩.hom →
  ∀ g, finrank A.coordinate_field_of_two_families Ω[A.coordinate_field_of_two_families⁄L] = g → ∀ ω : ⋀[A.coordinate_field_of_two_families]^g Ω[A.coordinate_field_of_two_families⁄L],
    𝒩.root_relation_subgroup ω = smoothMultipliers_1 L R ω

variable [NumberField L]

def model_height_condition {K L' : Type} [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ} (m : AffineFunctionFieldModel L K g)
    (𝔞 : Set L') (H : ℝ) : Prop := ∃ I : FractionalIdeal (𝓞 L')⁰ L', I ≠ 0 ∧ (I : Set L') = 𝔞 ∧
  -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L' +
    (∑ s : L →+* ℂ, Real.log (m.archimedean_contribution s).toReal / 2) / finrank ℚ L) ≤ H

def Eventually_1 (L K : Type) [Field L] [Field K] [Algebra L K]
    (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop) : Prop :=
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : L →+* L₁), ∀ (L' K' : Type) [Field L'] [NumberField L']
    [Field K'] [Algebra L' K'] [Algebra K K'] (b : L₁ →+* L'),
    IsCompositum_1 (b.comp a) (algebraMap L K) (algebraMap L' K') (algebraMap K K') → P L' K'

def abelian_model_condition (C : ℕ → ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety_1 K),
    AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K),
    A.admits_siegel_period_matrix → ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.local_reduction_condition_2 w) →
    ∀ m : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim, m.Regular_1 → P K A m (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +
        C A.dim n (finrank ℚ K))

def eventual_model_height_bound_spec (C : ℕ → ℕ → ℕ → ℕ) : Prop := abelian_model_condition C fun K _ _ A m H =>
  Eventually_1 K A.coordinate_field_of_two_families fun L' K' _ _ _ _ _ =>
    model_height_condition m (smoothMultipliers_1 L' (𝓞 L') (m.base_change_volume_form L' K')) H

def uniform_triple_bound (C : ℕ → ℕ → ℕ → ℕ) : Prop := abelian_model_condition C fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : AbelianVariety_1 L') [Algebra A.coordinate_field_of_two_families A'.coordinate_field_of_two_families],
    IsCompositum_1 (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.coordinate_field_of_two_families A'.coordinate_field_of_two_families) →
      ∀ 𝒩 : SmoothSeparatedModel A' (𝓞 L'), 𝒩.lang_silverman_conjecture ∨ IsProper 𝒩.hom →
        model_height_condition m (𝒩.root_relation_subgroup (m.base_change_volume_form L' A'.coordinate_field_of_two_families)) H

end w_arith.AbelianHeights_1.Neron_1
