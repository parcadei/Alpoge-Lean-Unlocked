import Mathlib

namespace int_106.EffectiveFaltings_1

open CategoryTheory AlgebraicGeometry
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {X : Scheme.{0}}

noncomputable abbrev map_aeval_eq_zero_of_ker_le (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

theorem chart_comp (f : R →+* S) (g : S →+* T) : map_aeval_eq_zero_of_ker_le (g.comp f) = map_aeval_eq_zero_of_ker_le g ≫ map_aeval_eq_zero_of_ker_le f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem linearized_chart_injective {f g : R →+* S} (h : map_aeval_eq_zero_of_ker_le f = map_aeval_eq_zero_of_ker_le g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem exists_bounded_germ_functional (h : Spec (.of S) ⟶ Spec (.of R)) : ∃ f : R →+* S, h = map_aeval_eq_zero_of_ker_le f := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective h
  exact ⟨f.hom, rfl⟩

variable (ι : Spec (.of R) ⟶ X) [IsOpenImmersion ι]

theorem linearized_chart_injective_1 {w w' : R →+* S} (h : map_aeval_eq_zero_of_ker_le w ≫ ι = map_aeval_eq_zero_of_ker_le w' ≫ ι) : w = w' :=
  linearized_chart_injective ((cancel_mono ι).1 h)

theorem differential_cover_transform (h : Spec (.of S) ⟶ X) (H : Set.range h ⊆ Set.range ι) :
    ∃ w : R →+* S, h = map_aeval_eq_zero_of_ker_le w ≫ ι := by
  obtain ⟨w, hw⟩ := exists_bounded_germ_functional (IsOpenImmersion.lift ι h H)
  exact ⟨w, by rw [← hw, IsOpenImmersion.lift_fac]⟩

theorem evaluation_chart_integrability [IsLocalRing S] (h : Spec (.of S) ⟶ X)
    (H : h (IsLocalRing.closedPoint S) ∈ Set.range ι) : ∃ w : R →+* S, h = map_aeval_eq_zero_of_ker_le w ≫ ι := by
  refine differential_cover_transform ι h ?_
  rintro _ ⟨q, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint q).map h.continuous).mem_open
    ι.isOpenEmbedding.isOpen_range H

theorem localization_relation_of_weighted_sum_eq_zero (h : Spec (.of S) ⟶ X) (f : S)
    (H : ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → h q ∈ Set.range ι) :
    ∃ (g : R → S) (k : R → ℕ), ∀ (Ω : Type) [Field Ω] (z : S →+* Ω), z f ≠ 0 →
      ∃ w : R →+* Ω, map_aeval_eq_zero_of_ker_le z ≫ h = map_aeval_eq_zero_of_ker_le w ≫ ι ∧ ∀ a, w a * z f ^ k a = z (g a) := by
  obtain ⟨ρ, hρ⟩ := differential_cover_transform ι (map_aeval_eq_zero_of_ker_le (algebraMap S (Localization.Away f)) ≫ h) (by
    rintro _ ⟨q, rfl⟩
    exact H _ ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩))
  choose k g hg using fun a => IsLocalization.Away.surj f (ρ a)
  refine ⟨g, k, fun Ω _ z hz => ⟨(IsLocalization.Away.lift f hz.isUnit).comp ρ, ?_, fun a => ?_⟩⟩
  · rw [chart_comp, Category.assoc, ← hρ, ← Category.assoc, ← chart_comp, IsLocalization.Away.lift_comp]
  · simpa using congrArg (IsLocalization.Away.lift f hz.isUnit) (hg a)

theorem exists_basic_open_in_neighborhood {μ : S →+* T} (hμ : Function.Surjective μ) {V : Set (PrimeSpectrum S)}
    (hV : IsOpen V) (h : ∀ q, PrimeSpectrum.comap μ q ∈ V) :
    ∃ f, μ f = 1 ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hV.isClosed_compl
  have h1 : I.map μ = ⊤ := by
    by_contra h1
    obtain ⟨q, h2, h3⟩ := Ideal.exists_le_maximal _ h1
    exact (hI.ge (Ideal.map_le_iff_le_comap.1 h3) : PrimeSpectrum.comap μ ⟨q, h2.isPrime⟩ ∈ Vᶜ) (h _)
  obtain ⟨f, h2, h3⟩ := (Ideal.mem_map_iff_of_surjective μ hμ).1 ((Ideal.eq_top_iff_one _).1 h1)
  exact ⟨f, h3, fun q hq => by_contra fun h4 => hq (hI.le h4 h2)⟩

theorem exists_basic_open_subset_2 {V : Set (PrimeSpectrum S)} (hV : IsOpen V) {q : PrimeSpectrum S}
    (h : q ∈ V) : ∃ f, f ∉ q.asIdeal ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨_, ⟨f, rfl⟩, h1, h2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h hV
  exact ⟨f, h1, fun q hq => h2 hq⟩

structure AnalyticLocalSection {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra M R]
  ι : Spec (.of R) ⟶ X
  [scalar_eq_zero_of_tangent_relation : IsOpenImmersion ι]
  comp : ι ≫ s = map_aeval_eq_zero_of_ker_le (algebraMap M R)
  n : ℕ
  x : Fin n → R
  gen : Algebra.adjoin M (Set.range x) = ⊤

attribute [instance] AnalyticLocalSection.ring AnalyticLocalSection.alg AnalyticLocalSection.scalar_eq_zero_of_tangent_relation

theorem exists_affine_ratio_cover {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) [IsProper s] :
    ∃ (J : Type) (_ : Finite J) (C : J → AnalyticLocalSection s), ∀ y, ∃ j, y ∈ Set.range (C j).ι := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have h : ∀ y : X, ∃ C : AnalyticLocalSection s, y ∈ Set.range C.ι := fun y => by
    obtain ⟨R, ι, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := y) trivial
    obtain ⟨a, ha⟩ := exists_bounded_germ_functional (R := M) (S := R) (ι ≫ s)
    have h1 : LocallyOfFiniteType (map_aeval_eq_zero_of_ker_le a) := ha ▸ inferInstance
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

theorem exists_common_number_field {M Ω : Type} [CommRing M] [Field Ω] (s : X ⟶ Spec (.of M)) [IsProper s]
    (O : ValuationSubring Ω) (a : M →+* O) (P : Spec (.of Ω) ⟶ X)
    (h : P ≫ s = map_aeval_eq_zero_of_ker_le (O.subtype.comp a)) : ∃ Q : Spec (.of O) ⟶ X, P = map_aeval_eq_zero_of_ker_le O.subtype ≫ Q := by
  have h1 : ValuativeCriterion.Existence s :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ s (inferInstanceAs (UniversallyClosed s))).1
  obtain ⟨l, h2, -⟩ := (h1 ⟨O, Ω, P, map_aeval_eq_zero_of_ker_le a, ⟨h.trans (chart_comp _ _)⟩⟩).exists_lift
  exact ⟨l, h2.symm⟩

end int_106.EffectiveFaltings_1
