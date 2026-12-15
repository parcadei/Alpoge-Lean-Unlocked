import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder

namespace ExplicitBounds_1.AbelianVariety_1.Affine

open CategoryTheory AlgebraicGeometry
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {X : Scheme.{0}}

noncomputable abbrev spec_map_1 (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

theorem spec_map_comp_3 (f : R →+* S) (g : S →+* T) :
    spec_map_1 (g.comp f) = spec_map_1 g ≫ spec_map_1 f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem spec_map_injective_1 {f g : R →+* S} (h : spec_map_1 f = spec_map_1 g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem exists_ring_hom_of_spec (h : Spec (.of S) ⟶ Spec (.of R)) : ∃ f : R →+* S, h = spec_map_1 f := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective h
  exact ⟨f.hom, rfl⟩

variable (ι : Spec (.of R) ⟶ X) [IsOpenImmersion ι]

theorem spec_map_comp_injective {w w' : R →+* S}
    (h : spec_map_1 w ≫ ι = spec_map_1 w' ≫ ι) : w = w' :=
  spec_map_injective_1 ((cancel_mono ι).1 h)

theorem exists_spec_map_factorization (h : Spec (.of S) ⟶ X) (H : Set.range h ⊆ Set.range ι) :
    ∃ w : R →+* S, h = spec_map_1 w ≫ ι := by
  obtain ⟨w, hw⟩ := exists_ring_hom_of_spec (IsOpenImmersion.lift ι h H)
  exact ⟨w, by rw [← hw, IsOpenImmersion.lift_fac]⟩

theorem exists_affine_factorization_of_closed_point [IsLocalRing S] (h : Spec (.of S) ⟶ X)
    (H : h (IsLocalRing.closedPoint S) ∈ Set.range ι) : ∃ w : R →+* S, h = spec_map_1 w ≫ ι := by
  refine exists_spec_map_factorization ι h ?_
  rintro _ ⟨q, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint q).map h.continuous).mem_open
    ι.isOpenEmbedding.isOpen_range H

theorem exists_spec_lift (h : Spec (.of S) ⟶ X) (f : S)
    (H : ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → h q ∈ Set.range ι) :
    ∃ (g : R → S) (k : R → ℕ), ∀ (Ω : Type) [Field Ω] (z : S →+* Ω), z f ≠ 0 →
      ∃ w : R →+* Ω, spec_map_1 z ≫ h = spec_map_1 w ≫ ι ∧ ∀ a, w a * z f ^ k a = z (g a) := by
  obtain ⟨ρ, hρ⟩ :=
    exists_spec_map_factorization ι (spec_map_1 (algebraMap S (Localization.Away f)) ≫ h) (by
    rintro _ ⟨q, rfl⟩
    exact H _ ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩))
  choose k g hg using fun a => IsLocalization.Away.surj f (ρ a)
  refine ⟨g, k, fun Ω _ z hz => ⟨(IsLocalization.Away.lift f hz.isUnit).comp ρ, ?_, fun a => ?_⟩⟩
  · rw [spec_map_comp_3, Category.assoc, ← hρ, ← Category.assoc, ← spec_map_comp_3,
      IsLocalization.Away.lift_comp]
  · simpa using congrArg (IsLocalization.Away.lift f hz.isUnit) (hg a)

theorem exists_basic_open_subset_of_mem {μ : S →+* T} (hμ : Function.Surjective μ)
    {V : Set (PrimeSpectrum S)}
    (hV : IsOpen V) (h : ∀ q, PrimeSpectrum.comap μ q ∈ V) :
    ∃ f, μ f = 1 ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hV.isClosed_compl
  have h1 : I.map μ = ⊤ := by
    by_contra h1
    obtain ⟨q, h2, h3⟩ := Ideal.exists_le_maximal _ h1
    exact (hI.ge (Ideal.map_le_iff_le_comap.1 h3) : PrimeSpectrum.comap μ ⟨q, h2.isPrime⟩ ∈ Vᶜ)
      (h _)
  obtain ⟨f, h2, h3⟩ := (Ideal.mem_map_iff_of_surjective μ hμ).1 ((Ideal.eq_top_iff_one _).1 h1)
  exact ⟨f, h3, fun q hq => by_contra fun h4 => hq (hI.le h4 h2)⟩

theorem exists_basic_open_subset {V : Set (PrimeSpectrum S)} (hV : IsOpen V) {q : PrimeSpectrum S}
    (h : q ∈ V) : ∃ f, f ∉ q.asIdeal ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨_, ⟨f, rfl⟩, h1, h2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h hV
  exact ⟨f, h1, fun q hq => h2 hq⟩

structure RelativeAffineChart {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra M R]
  ι : Spec (.of R) ⟶ X
  [scalar_eq_zero_of_tangent_relation : IsOpenImmersion ι]
  comp : ι ≫ s = spec_map_1 (algebraMap M R)
  n : ℕ
  x : Fin n → R
  gen : Algebra.adjoin M (Set.range x) = ⊤

attribute [instance] RelativeAffineChart.ring RelativeAffineChart.alg RelativeAffineChart.scalar_eq_zero_of_tangent_relation

theorem exists_relative_affine_cover {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) [IsProper s] :
    ∃ (J : Type) (_ : Finite J) (C : J → RelativeAffineChart s), ∀ y, ∃ j, y ∈ Set.range (C j).ι := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have h : ∀ y : X, ∃ C : RelativeAffineChart s, y ∈ Set.range C.ι := fun y => by
    obtain ⟨R, ι, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := y) trivial
    obtain ⟨a, ha⟩ := exists_ring_hom_of_spec (R := M) (S := R) (ι ≫ s)
    have h1 : LocallyOfFiniteType (spec_map_1 a) := ha ▸ inferInstance
    let _ := a.toAlgebra
    have h2 : Algebra.FiniteType M R :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
    obtain ⟨t, ht⟩ := h2.out
    refine ⟨⟨R, ι, ha, t.card, fun i => t.equivFin.symm i, ?_⟩, hy⟩
    rw [← ht]
    congr 1
    ext z
    exact ⟨fun ⟨i, e⟩ => e ▸ (t.equivFin.symm i).2, fun hz => ⟨t.equivFin ⟨z, hz⟩, by simp⟩⟩
  choose C hC using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => Set.range (C y).ι)
    (fun y => (C y).ι.isOpenEmbedding.isOpen_range) fun y _ => Set.mem_iUnion.2 ⟨y, hC y⟩
  refine ⟨t, inferInstance, fun j => C j, fun y => ?_⟩
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact ⟨⟨j, hj⟩, h⟩

theorem exists_valuation_ring_extension {M Ω : Type} [CommRing M] [Field Ω] (s : X ⟶ Spec (.of M))
    [IsProper s]
    (O : ValuationSubring Ω) (a : M →+* O) (P : Spec (.of Ω) ⟶ X)
    (h : P ≫ s = spec_map_1 (O.subtype.comp a)) :
      ∃ Q : Spec (.of O) ⟶ X, P = spec_map_1 O.subtype ≫ Q := by
  have h1 : ValuativeCriterion.Existence s :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ s (inferInstanceAs (UniversallyClosed s))).1
  obtain ⟨l, h2, -⟩ := (h1 ⟨O, Ω, P, spec_map_1 a, ⟨h.trans (spec_map_comp_3 _ _)⟩⟩).exists_lift
  exact ⟨l, h2.symm⟩

end ExplicitBounds_1.AbelianVariety_1.Affine

namespace ExplicitBounds_1.is_arithmetic_subgroup

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def fixing_subgroup (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev base_field := AlgebraicClosure ℚ

abbrev faltings_data := IntermediateField ℚ base_field

noncomputable abbrev faltings_field_data (k : faltings_data) := fixing_subgroup (k : Set base_field)

def padic_galois_compatibility {p : ℕ} [Fact p.Prime] (e : base_field →+* PadicAlgCl p) (q : ℕ) (g : RingAut base_field) :
    Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure AbelianVariety_2 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] AbelianVariety_2.grp AbelianVariety_2.proper AbelianVariety_2.integral

section ValuationRingParametrization
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev spec_map (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec_over_field_1 (i : F →+* R) : Over (Spec (.of F)) := Over.mk (spec_map i)

noncomputable def spec_over_field_map {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec_over_field_1 i' ⟶ spec_over_field_1 i :=
  Over.homMk (spec_map ψ) (by
    simp only [Over.mk_hom, spec_map, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end ValuationRingParametrization

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : AbelianVariety_2 F) : IsCommMonObj A.X :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

def integral_realization_type (A : AbelianVariety_2 F) (i : F →+* R) : Type := Additive (spec_over_field_1 i ⟶ A.X)

open MonObj in
noncomputable instance (A : AbelianVariety_2 F) (i : F →+* R) : AddCommGroup (integral_realization_type A i) :=
  inferInstanceAs (AddCommGroup (Additive (spec_over_field_1 i ⟶ A.X)))

def integral_realization_type.point_morphism_1 {A : AbelianVariety_2 F} {i : F →+* R} (P : integral_realization_type A i) :
    spec_over_field_1 i ⟶ A.X := Additive.toMul P

noncomputable def integral_realization_type.point_morphism {A : AbelianVariety_2 F} {i : F →+* R}
    (P : integral_realization_type A i) : Spec (.of R) ⟶ A.X.left :=
  P.point_morphism_1.left

theorem integral_realization_type.ext {A : AbelianVariety_2 F} {i : F →+* R} {P Q : integral_realization_type A i}
    (h : P.point_morphism = Q.point_morphism) : P = Q :=
  Over.OverMorphism.ext (f := P.point_morphism_1) (g := Q.point_morphism_1) h

noncomputable def integral_realization_type.map_abelian_variety_points (A : AbelianVariety_2 F) {i : F →+* R} {i' : F →+* R'}
    (ψ : R →+* R')
    (h : ψ.comp i = i') : integral_realization_type A i →+ integral_realization_type A i' where
  toFun P := Additive.ofMul (spec_over_field_map ψ h ≫ P.point_morphism_1)
  map_zero' := MonObj.comp_one (spec_over_field_map ψ h)
  map_add' P Q := MonObj.comp_mul (spec_over_field_map ψ h) P.point_morphism_1 Q.point_morphism_1

noncomputable def faltings_bound (A : AbelianVariety_2 F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K : faltings_data}

abbrev faltings_model_data (A : AbelianVariety_2 K) : Type := integral_realization_type A (algebraMap K base_field)

theorem base_field_automorphism_comp_algebra_map (g : faltings_field_data K) :
    (g.1 : base_field →+* base_field).comp (algebraMap K base_field) = algebraMap K base_field :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : AbelianVariety_2 K) :
    DistribMulAction (faltings_field_data K) (faltings_model_data A) where
  smul g P := integral_realization_type.map_abelian_variety_points A (g.1 : base_field →+* base_field) (base_field_automorphism_comp_algebra_map g) P
  one_smul P := by
    apply integral_realization_type.ext
    show spec_map (RingHom.id base_field) ≫ P.point_morphism = _
    simp [spec_map]
  mul_smul g h P := by
    apply integral_realization_type.ext
    show spec_map ((g.1 : base_field →+* base_field).comp (h.1 : base_field →+* base_field)) ≫ P.point_morphism =
      spec_map (g.1 : base_field →+* base_field) ≫ spec_map (h.1 : base_field →+* base_field) ≫ P.point_morphism
    simp [spec_map]
  smul_zero g := map_zero (integral_realization_type.map_abelian_variety_points A _ (base_field_automorphism_comp_algebra_map g))
  smul_add g := map_add (integral_realization_type.map_abelian_variety_points A _ (base_field_automorphism_comp_algebra_map g))

abbrev faltings_base_field (K : faltings_data) := HeightOneSpectrum (𝓞 K)

structure PadicPlaceEmbedding (w : faltings_base_field K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : base_field →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : base_field)‖ < 1

attribute [instance] PadicPlaceEmbedding.prime

def base_field_order_condition (w : faltings_base_field K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

def faltings_field_condition (w : faltings_base_field K) (g : faltings_field_data K) : Prop :=
  ∃ E : PadicPlaceEmbedding w, padic_galois_compatibility E.e 1 g.1

def effective_faltings_condition_1 (A : AbelianVariety_2 K) (w : faltings_base_field K) (g : faltings_field_data K) : Prop :=
  ∀ (n : ℕ) (P : faltings_model_data A), ¬ base_field_order_condition w n → n • P = 0 → g • P = P

def padic_embedding_condition (A : AbelianVariety_2 K) (w : faltings_base_field K) : Prop :=
  ∀ g, faltings_field_condition w g → effective_faltings_condition_1 A w g

open Classical in
noncomputable def eval_section_at_point {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure SurjectiveSectionParametrization {F : faltings_data} {X : AbelianVariety_2 F} {σ : F →+* ℂ} {I : Type}
    [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ integral_realization_type X σ) : Prop where
  surj : Function.Surjective u
  integral_of_derivation_valuation_bounds : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).point_morphism ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => eval_section_at_point (u z).point_morphism V s) {z | ⊤ ≤ (u z).point_morphism ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).point_morphism ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => eval_section_at_point (u z).point_morphism U (t i)) (ContinuousLinearMap.id ℂ (I →
    ℂ)) 0

end ExplicitBounds_1.is_arithmetic_subgroup
