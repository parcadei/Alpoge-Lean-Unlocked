import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.IdealSheavesNilOfSmooth_M93428
import R.IdealImageFlatBaseChange_M73430
import R.ExistsAffineOpenMem_M62299
import R.KernelFlatBaseChange_M04974
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.KernelLeMap_M50372
import R.LocalSqErrorCutoffEstimate_M59561
import R.IdealMapEqKernel_M80447
import R.CubicSplittingHeightTransfer_M17238
import R.SchemeTowerOver_M88987
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

abbrev scheme_of_ideal (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) : SchemeOverField.{u} :=
  { base := k, scheme := Y, structure_morphism_to_spec := q, ideal := J, mult := 1, boundary := [] }

@[simp] theorem ideal_model_scheme (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (scheme_of_ideal k Y q J).scheme = Y := rfl

@[simp] theorem ideal_model_structure (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (scheme_of_ideal k Y q J).structure_morphism_to_spec = q := rfl

@[simp] theorem ideal_model_ideal (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (scheme_of_ideal k Y q J).ideal = J := rfl

def structure_morphism_condition {X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ x : X', ∃ (W : X'.Opens) (_ : x ∈ W) (n : ℕ), Nonempty (EtaleCoordinateChart p W n)

private theorem of_ideal_top_mono {X : Scheme.{u}} {I J : Ideal Γ(X, ⊤)} (h : I ≤ J) :
    AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop J := by
  intro U
  exact Ideal.map_mono h

theorem EtaleCoordinateChart.coordinate_stratum_ideal_mono {Y : Scheme.{u}} {k : Type u} [Field k]
    {p : Y ⟶ Spec (CommRingCat.of k)} {U : Y.Opens} {m : ℕ} (ch : EtaleCoordinateChart p U m)
    {S S' : Finset (Fin m)} (h : S ⊆ S') :
    ch.coordinate_stratum_ideal_1 S ≤ ch.coordinate_stratum_ideal_1 S' := by
  simp only [EtaleCoordinateChart.coordinate_ideal_eq_comap, affine_coordinate_span]
  apply Scheme.IdealSheafData.comap_mono
  apply of_ideal_top_mono
  apply Ideal.span_mono
  rintro x ⟨i, hi, rfl⟩
  exact ⟨i, Finset.mem_coe.mpr (h (Finset.mem_coe.mp hi)), rfl⟩

private theorem support_ker_eq_range_base {X X' : Scheme.{u}} (τ : X ⟶ X') [IsClosedImmersion τ] :
    (↑(Scheme.Hom.ker τ).support : Set X') = Set.range τ.base := by
  have h1 : ∀ z, ((SchemeGeometry_7.ker_subscheme_iso_source τ).hom ≫ τ).base z
      = (Scheme.Hom.ker τ).subschemeι.base z := by
    intro z
    rw [SchemeGeometry_7.kernel_subscheme_iso_hom_comp τ]
  have h2 : ∀ x, ((SchemeGeometry_7.ker_subscheme_iso_source τ).inv ≫ (Scheme.Hom.ker τ).subschemeι).base x
      = τ.base x := by
    intro x
    rw [SchemeGeometry_7.ker_subscheme_iso_inv_comp τ]
  rw [← Scheme.IdealSheafData.range_subschemeι]
  apply Set.Subset.antisymm
  · rintro y ⟨z, rfl⟩
    exact ⟨(SchemeGeometry_7.ker_subscheme_iso_source τ).hom.base z, h1 z⟩
  · rintro y ⟨x, rfl⟩
    exact ⟨(SchemeGeometry_7.ker_subscheme_iso_source τ).inv.base x, h2 x⟩

theorem restrict_kernel_eq_top {X X' : Scheme.{u}} (τ : X ⟶ X')
    [IsClosedImmersion τ] (U : X'.Opens) (h : ∀ x : X, τ.base x ∉ U) :
    restrict_ideal_sheaf τ.ker U = ⊤ := by
  rw [restrict_ideal_sheaf_eq_comap_1, Scheme.IdealSheafData.eq_top_iff_support_empty, support_comap_eq_preimage_3,
    support_ker_eq_range_base τ]
  refine Set.subset_empty_iff.mp ?_
  rintro y ⟨x, hx⟩
  refine absurd ?_ (h x)
  rw [hx]
  exact y.2

structure BoundedAffineChart {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) : Type u where
  domains_open : X'.Opens
  is_affine_open_1 : IsAffineOpen domains_open
  index_1 : ℕ
  exists_chart_for_parameter_fiber : EtaleCoordinateChart p domains_open index_1
  boundary_indices : Finset (Fin index_1)
  card_eq_1 : boundary_indices.card = c
  coord : Fin index_1
  coeff_mem_of_mem_span : coord ∈ boundary_indices
  restrict_ker_eq : restrict_ideal_sheaf τ.ker domains_open = exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 boundary_indices

private theorem restrict_coordinate_stratum_ideal {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U V : X.Opens} {m : ℕ} (ch : EtaleCoordinateChart p U m)
    (h : V ≤ U) (S : Finset (Fin m)) :
    (ch.exists_algebraically_closed_lift h).coordinate_stratum_ideal_1 S = (ch.coordinate_stratum_ideal_1 S).comap (X.homOfLE h) := by
  simp only [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.restrict_scalars_map_matrix]
  rw [Scheme.IdealSheafData.comap_comp]

theorem exists_bounded_affine_chart {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) (hc : 1 ≤ c)
    (hcodim : relative_morphism_condition p τ c) :
    ∀ x : X, ∃ A : BoundedAffineChart p τ c, τ.base x ∈ A.domains_open := by
  intro x
  obtain ⟨U, hxU, m, ch, S, hcard, exists_det_difference_representation⟩ := hcodim x
  obtain ⟨V, hxV, hVU⟩ := AlgebraicGeometry.Scheme.exists_affine_open_subset hxU
  have h_loc_22759 : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  obtain ⟨j, hj⟩ := h_loc_22759
  refine ⟨⟨(V : X'.Opens), V.2, m, ch.exists_algebraically_closed_lift hVU, S, hcard, j, hj, ?_⟩, hxV⟩
  rw [restrict_ideal_eq_comap_of_le (Scheme.Hom.ker τ) hVU, exists_det_difference_representation,
    restrict_coordinate_stratum_ideal ch hVU S]

structure AffineMorphismChart {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') : Type u where
  domains_open : X'.Opens
  is_affine_open_1 : IsAffineOpen domains_open
  index_1 : ℕ
  exists_chart_for_parameter_fiber : EtaleCoordinateChart p domains_open index_1
  not_mem : ∀ x : X, τ.base x ∉ domains_open

theorem exists_affine_chart_off_image {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') [IsClosedImmersion τ]
    (h_ne_zero_1281 : structure_morphism_condition p) (y : X') (hy : ∀ x : X, τ.base x ≠ y) :
    ∃ F : AffineMorphismChart p τ, y ∈ F.domains_open := by
  obtain ⟨W, h_loc_1835, n, ⟨ch⟩⟩ := h_ne_zero_1281 y
  have hclosed : IsClosed (Set.range τ.base) := by
    rw [← support_ker_eq_range_base τ]
    exact (Scheme.Hom.ker τ).support.2
  have hopen : IsOpen ((W : Set X') ∩ (Set.range τ.base)ᶜ) :=
    W.isOpen.inter hclosed.isOpen_compl
  have h_loc_50 : y ∉ Set.range τ.base := by
    rintro ⟨x, hx⟩
    exact hy x hx
  set O : X'.Opens := ⟨(W : Set X') ∩ (Set.range τ.base)ᶜ, hopen⟩
  have h_mem_1530 : y ∈ O := Set.mem_inter h_loc_1835 h_loc_50
  obtain ⟨U, hyU, h_mem_1740⟩ := AlgebraicGeometry.Scheme.exists_affine_open_subset h_mem_1530
  have hUW : (U : X'.Opens) ≤ W := by
    intro z hz
    exact (h_mem_1740 hz).1
  refine ⟨⟨(U : X'.Opens), U.2, n, ch.exists_algebraically_closed_lift hUW, ?_⟩, hyU⟩
  intro x hx
  exact (h_mem_1740 hx).2 ⟨x, rfl⟩

def combined_chart_domains {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → BoundedAffineChart p τ c) (B : β → AffineMorphismChart p τ) : α ⊕ β → X'.Opens
  | Sum.inl a => (A a).domains_open
  | Sum.inr b => (B b).domains_open

@[simp] theorem chart_domain_inl {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → BoundedAffineChart p τ c) (B : β → AffineMorphismChart p τ) (a : α) :
    combined_chart_domains A B (Sum.inl a) = (A a).domains_open := rfl

@[simp] theorem chart_domain_inr {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → BoundedAffineChart p τ c) (B : β → AffineMorphismChart p τ) (b : β) :
    combined_chart_domains A B (Sum.inr b) = (B b).domains_open := rfl

def chart_family_ideal {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → BoundedAffineChart p τ c) (B : β → AffineMorphismChart p τ) :
    (i : α ⊕ β) → (combined_chart_domains A B i).toScheme.IdealSheafData
  | Sum.inl a => (A a).exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {(A a).coord}
  | Sum.inr _ => ⊤

theorem chart_ideal_inl {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → BoundedAffineChart p τ c) (B : β → AffineMorphismChart p τ) (a : α) :
    chart_family_ideal A B (Sum.inl a) = (A a).exists_chart_for_parameter_fiber.coordinate_stratum_ideal_1 {(A a).coord} := rfl

theorem chart_ideal_inr {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → BoundedAffineChart p τ c) (B : β → AffineMorphismChart p τ) (b : β) :
    chart_family_ideal A B (Sum.inr b) = ⊤ := rfl

structure LocalIdealPresentation {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (I : X.IdealSheafData) (c : ℕ) :
    Type (u + 1) where
  finite_local_ideals : SchemeGeometry_1.FiniteLocalIdeals (scheme_of_ideal k X' p (ideal_sheaf_image_1 τ I))
  covers : iSup finite_local_ideals.domains_open = ⊤
  is_affine_open_1 : ∀ i : finite_local_ideals.idx, IsAffineOpen (finite_local_ideals.domains_open i)
  exists_local_exponent : ∀ i : finite_local_ideals.idx, ∃ n : ℕ,
    Nonempty (EtaleCoordinateChart p (finite_local_ideals.domains_open i) n)
  exists_quotient_derivation_of_etale : ∀ i : finite_local_ideals.idx, finite_local_ideals.binary_coordinate_ideal i = ⊤ ∨
    ∃ (n : ℕ) (ch : EtaleCoordinateChart p (finite_local_ideals.domains_open i) n) (j : Fin n),
      finite_local_ideals.binary_coordinate_ideal i = ch.coordinate_stratum_ideal_1 {j}
  adapted : ∀ i : finite_local_ideals.idx,
    (finite_local_ideals.binary_coordinate_ideal i = ⊤ ∧ ∀ x : X, τ.base x ∉ finite_local_ideals.domains_open i) ∨
    ∃ (n : ℕ) (ch : EtaleCoordinateChart p (finite_local_ideals.domains_open i) n) (S : Finset (Fin n)) (j : Fin n),
      S.card = c ∧ j ∈ S ∧
        restrict_ideal_sheaf τ.ker (finite_local_ideals.domains_open i) = ch.coordinate_stratum_ideal_1 S ∧
        finite_local_ideals.binary_coordinate_ideal i = ch.coordinate_stratum_ideal_1 {j}

theorem local_presentation_of_codimension_1 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [IsClosedImmersion τ] (I : X.IdealSheafData) (c : ℕ) (hc : 1 ≤ c)
    (hcodim : relative_morphism_condition p τ c) (h_ne_zero_1281 : structure_morphism_condition p) :
    Nonempty (LocalIdealPresentation p τ I c) := by
  classical
  have h_loc_13036 : IsCompact (Set.univ : Set ↥(Spec (CommRingCat.of k))) := by
    have h := (AlgebraicGeometry.isAffineOpen_top (Spec (CommRingCat.of k))).isCompact
    rwa [TopologicalSpace.Opens.coe_top] at h
  have h_cont_87 : IsCompact (Set.univ : Set ↥X') := by
    have h := AlgebraicGeometry.QuasiCompact.isCompact_preimage (f := p) Set.univ isOpen_univ h_loc_13036
    rwa [Set.preimage_univ] at h
  have hcover : ∀ y : ↥X', ∃ q : BoundedAffineChart p τ c ⊕ AffineMorphismChart p τ,
      y ∈ combined_chart_domains (fun a : BoundedAffineChart p τ c => a) (fun b : AffineMorphismChart p τ => b) q := by
    intro y
    by_cases hy : ∃ x : ↥X, τ.base x = y
    · obtain ⟨x, hx⟩ := hy
      obtain ⟨A, hA⟩ := exists_bounded_affine_chart p τ c hc hcodim x
      refine ⟨Sum.inl A, ?_⟩
      rw [← hx]
      exact hA
    · push Not at hy
      obtain ⟨F, hF⟩ := exists_affine_chart_off_image p τ h_ne_zero_1281 y hy
      exact ⟨Sum.inr F, hF⟩
  have hsub : (Set.univ : Set ↥X') ⊆
      ⋃ q : BoundedAffineChart p τ c ⊕ AffineMorphismChart p τ,
        ((combined_chart_domains (fun a : BoundedAffineChart p τ c => a) (fun b : AffineMorphismChart p τ => b) q :
          X'.Opens) : Set ↥X') := by
    intro y _
    obtain ⟨q, hq⟩ := hcover y
    exact Set.mem_iUnion.2 ⟨q, hq⟩
  obtain ⟨t, ht⟩ := h_cont_87.elim_finite_subcover
    (fun q : BoundedAffineChart p τ c ⊕ AffineMorphismChart p τ =>
      ((combined_chart_domains (fun a : BoundedAffineChart p τ c => a) (fun b : AffineMorphismChart p τ => b) q :
        X'.Opens) : Set ↥X'))
    (fun q => (combined_chart_domains (fun a : BoundedAffineChart p τ c => a) (fun b : AffineMorphismChart p τ => b) q).isOpen)
    hsub
  refine ⟨⟨⟨{ q : BoundedAffineChart p τ c ⊕ AffineMorphismChart p τ // q ∈ t }, inferInstance,
    fun q => combined_chart_domains (fun a : BoundedAffineChart p τ c => a) (fun b : AffineMorphismChart p τ => b) q.1,
    fun q => chart_family_ideal (fun a : BoundedAffineChart p τ c => a)
      (fun b : AffineMorphismChart p τ => b) q.1⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply TopologicalSpace.Opens.ext
    rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨q, hqt, hq⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact Set.mem_iUnion.2 ⟨⟨q, hqt⟩, hq⟩
  · rintro ⟨A | F, _⟩
    · exact A.is_affine_open_1
    · exact F.is_affine_open_1
  · rintro ⟨A | F, _⟩
    · exact ⟨A.index_1, ⟨A.exists_chart_for_parameter_fiber⟩⟩
    · exact ⟨F.index_1, ⟨F.exists_chart_for_parameter_fiber⟩⟩
  · rintro ⟨A | F, _⟩
    · exact Or.inr ⟨A.index_1, A.exists_chart_for_parameter_fiber, A.coord, rfl⟩
    · exact Or.inl rfl
  · rintro ⟨A | F, _⟩
    · exact Or.inr ⟨A.index_1, A.exists_chart_for_parameter_fiber, A.boundary_indices, A.coord, A.card_eq_1, A.coeff_mem_of_mem_span,
        A.restrict_ker_eq, rfl⟩
    · exact Or.inl ⟨rfl, F.not_mem⟩

def local_presentation_of_codimension {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [IsClosedImmersion τ] (I : X.IdealSheafData) (c : ℕ) (hc : 1 ≤ c)
    (hcodim : relative_morphism_condition p τ c) (h_ne_zero_1281 : structure_morphism_condition p) :
    LocalIdealPresentation p τ I c :=
  (local_presentation_of_codimension_1 p τ I c hc hcodim h_ne_zero_1281).some

namespace LocalIdealPresentation

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

abbrev proj (C : LocalIdealPresentation p τ I c) : C.finite_local_ideals.lie_word_functional_of_graph_condition ⟶ X' :=
  C.finite_local_ideals.local_ideals_projection

@[simp] theorem tower_proj_eq (C : LocalIdealPresentation p τ I c) :
    C.proj = C.finite_local_ideals.local_ideals_projection := rfl

theorem affine_of_affine_local_domains (C : LocalIdealPresentation p τ I c) : IsAffine C.finite_local_ideals.lie_word_functional_of_graph_condition :=
  SchemeGeometry_1.FiniteLocalIdeals.affine_of_affine_local_domains C.finite_local_ideals C.is_affine_open_1

instance affine_local_ideal_domain (C : LocalIdealPresentation p τ I c) : IsAffine C.finite_local_ideals.lie_word_functional_of_graph_condition :=
  C.affine_of_affine_local_domains

theorem quasi_compact_chart_proj (C : LocalIdealPresentation p τ I c) :
    AlgebraicGeometry.QuasiCompact (C.proj ≫ p) :=
  SchemeGeometry_1.FiniteLocalIdeals.quasi_compact_local_projection_comp C.finite_local_ideals C.is_affine_open_1

instance quasi_compact_proj_comp (C : LocalIdealPresentation p τ I c) :
    AlgebraicGeometry.QuasiCompact (C.proj ≫ p) :=
  C.quasi_compact_chart_proj

theorem smooth_tower_stages (C : LocalIdealPresentation p τ I c) [AlgebraicGeometry.Smooth p] :
    AlgebraicGeometry.Smooth (C.proj ≫ p) := by
  have h : AlgebraicGeometry.Smooth C.finite_local_ideals.local_ideals_projection :=
    SchemeGeometry_1.FiniteLocalIdeals.smooth_local_ideals_projection_1 C.finite_local_ideals
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth) C.finite_local_ideals.local_ideals_projection p h
    inferInstance

instance smooth_proj_comp (C : LocalIdealPresentation p τ I c) [AlgebraicGeometry.Smooth p] :
    AlgebraicGeometry.Smooth (C.proj ≫ p) :=
  C.smooth_tower_stages

theorem projection_locally_of_finite_type (C : LocalIdealPresentation p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p] :
    AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) := by
  have h1 : AlgebraicGeometry.LocallyOfFiniteType C.proj :=
    SchemeGeometry_1.FiniteLocalIdeals.locally_finite_type_projection C.finite_local_ideals
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.LocallyOfFiniteType) C.proj p h1
    inferInstance

instance locally_finite_type_proj_comp (C : LocalIdealPresentation p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p] :
    AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) :=
  C.projection_locally_of_finite_type

theorem local_coordinate_chart_condition (C : LocalIdealPresentation p τ I c) :
    ideal_sheaf_over_field_condition (C.proj ≫ p) C.finite_local_ideals.local_ideal_sheaf :=
  SchemeGeometry_1.FiniteLocalIdeals.local_coordinate_chart_condition C.finite_local_ideals C.exists_quotient_derivation_of_etale C.exists_local_exponent

theorem surjective_presentation_projection (C : LocalIdealPresentation p τ I c) :
    AlgebraicGeometry.Surjective C.proj :=
  SchemeGeometry_1.FiniteLocalIdeals.surjective_local_projection_of_cover C.finite_local_ideals C.covers

abbrev associated_scheme (C : LocalIdealPresentation p τ I c) : Scheme.{u} :=
  Limits.pullback τ C.proj

abbrev chart_projection (C : LocalIdealPresentation p τ I c) : C.associated_scheme ⟶ C.finite_local_ideals.lie_word_functional_of_graph_condition :=
  Limits.pullback.snd τ C.proj

abbrev structure_morphism_3 (C : LocalIdealPresentation p τ I c) : C.associated_scheme ⟶ X :=
  Limits.pullback.fst τ C.proj

theorem chart_projection_is_pullback (C : LocalIdealPresentation p τ I c) :
    IsPullback C.structure_morphism_3 C.chart_projection τ C.proj :=
  IsPullback.of_hasPullback τ C.proj

theorem closed_immersion_chart_projection (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.chart_projection := by
  have h : IsClosedImmersion τ := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.IsClosedImmersion) C.chart_projection_is_pullback h

instance closed_immersion_chart_projection_1 (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.chart_projection :=
  C.closed_immersion_chart_projection

theorem flat_presentation_morphism (C : LocalIdealPresentation p τ I c) :
    AlgebraicGeometry.Flat C.structure_morphism_3 := by
  have h : AlgebraicGeometry.Flat C.proj :=
    SchemeGeometry_1.FiniteLocalIdeals.flat_local_ideals_projection C.finite_local_ideals
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) C.chart_projection_is_pullback.flip h

instance flat_presentation_map (C : LocalIdealPresentation p τ I c) :
    AlgebraicGeometry.Flat C.structure_morphism_3 :=
  C.flat_presentation_morphism

theorem smooth_presentation_structure (C : LocalIdealPresentation p τ I c) :
    AlgebraicGeometry.Smooth C.structure_morphism_3 := by
  have h : AlgebraicGeometry.Smooth C.proj :=
    SchemeGeometry_1.FiniteLocalIdeals.smooth_local_ideals_projection_1 C.finite_local_ideals
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) C.chart_projection_is_pullback.flip h

instance smooth_presentation_map (C : LocalIdealPresentation p τ I c) :
    AlgebraicGeometry.Smooth C.structure_morphism_3 :=
  C.smooth_presentation_structure

theorem surjective_presentation_structure (C : LocalIdealPresentation p τ I c) :
    AlgebraicGeometry.Surjective C.structure_morphism_3 := by
  have h : AlgebraicGeometry.Surjective C.proj := C.surjective_presentation_projection
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Surjective) C.chart_projection_is_pullback.flip h

instance surjective_presentation_map (C : LocalIdealPresentation p τ I c) :
    AlgebraicGeometry.Surjective C.structure_morphism_3 :=
  C.surjective_presentation_structure

theorem chart_projection_kernel (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.chart_projection = τ.ker.comap C.proj := by
  have hq : AlgebraicGeometry.QuasiCompact τ := inferInstance
  have hq' : AlgebraicGeometry.QuasiCompact C.chart_projection :=
    quasi_compact_of_pullback C.chart_projection_is_pullback
  have hf : AlgebraicGeometry.Flat C.proj :=
    SchemeGeometry_1.FiniteLocalIdeals.flat_local_ideals_projection C.finite_local_ideals
  exact kernel_flat_base_change C.chart_projection_is_pullback

theorem chart_projection_factors (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ] :
    ∃ f : C.associated_scheme ⟶ C.finite_local_ideals.local_ideal_sheaf.subscheme,
      f ≫ C.finite_local_ideals.local_ideal_sheaf.subschemeι = C.chart_projection := by
  have hle : C.finite_local_ideals.local_ideal_sheaf ≤ Scheme.Hom.ker C.chart_projection := by
    have exists_det_difference_representation : Scheme.Hom.ker C.chart_projection
        = (Scheme.Hom.ker τ).comap C.finite_local_ideals.local_ideals_projection := C.chart_projection_kernel
    rw [exists_det_difference_representation]
    refine SchemeGeometry_1.FiniteLocalIdeals.ideal_le_of_local_comap_le C.finite_local_ideals ?_
    intro i
    have e1 : C.finite_local_ideals.local_ideal_sheaf.comap (C.finite_local_ideals.local_morphism i)
        = C.finite_local_ideals.binary_coordinate_ideal i :=
      SchemeGeometry_1.FiniteLocalIdeals.comap_local_ideal_sheaf C.finite_local_ideals i
    have e2 : ((Scheme.Hom.ker τ).comap C.finite_local_ideals.local_ideals_projection).comap
          (C.finite_local_ideals.local_morphism i)
        = restrict_ideal_sheaf (Scheme.Hom.ker τ) (C.finite_local_ideals.domains_open i) := by
      rw [← Scheme.IdealSheafData.comap_comp,
        SchemeGeometry_1.FiniteLocalIdeals.local_morphism_comp_projection, restrict_ideal_sheaf_eq_comap_1]
    rw [e1, e2]
    rcases C.adapted i with ⟨htop, hnot⟩ | ⟨n, ch, S, j, hcard, h_mem_2158, h_arg_10279, hloc⟩
    · exact le_of_eq (htop.trans (restrict_kernel_eq_top τ _ hnot).symm)
    · rw [hloc, h_arg_10279]
      exact ch.coordinate_stratum_ideal_mono (Finset.singleton_subset_iff.mpr h_mem_2158)
  have hle' : Scheme.Hom.ker C.finite_local_ideals.local_ideal_sheaf.subschemeι
      ≤ Scheme.Hom.ker C.chart_projection := by
    rwa [Scheme.IdealSheafData.ker_subschemeι]
  exact ⟨IsClosedImmersion.lift C.finite_local_ideals.local_ideal_sheaf.subschemeι C.chart_projection hle',
    IsClosedImmersion.lift_fac C.finite_local_ideals.local_ideal_sheaf.subschemeι C.chart_projection hle'⟩

def to_closed_subscheme (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ] :
    C.associated_scheme ⟶ C.finite_local_ideals.local_ideal_sheaf.subscheme :=
  (C.chart_projection_factors).choose

theorem closed_subscheme_lift_comp (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ] :
    C.to_closed_subscheme ≫ C.finite_local_ideals.local_ideal_sheaf.subschemeι = C.chart_projection :=
  (C.chart_projection_factors).choose_spec

theorem subscheme_inclusion_comp_eq (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ]
    {Z : Scheme.{u}} (h : C.finite_local_ideals.lie_word_functional_of_graph_condition ⟶ Z) :
    C.to_closed_subscheme ≫ C.finite_local_ideals.local_ideal_sheaf.subschemeι ≫ h = C.chart_projection ≫ h := by
  rw [← Category.assoc, C.closed_subscheme_lift_comp]

private theorem closed_immersion_subscheme_comp (C : LocalIdealPresentation p τ I c)
    [IsClosedImmersion τ] :
    IsClosedImmersion (C.to_closed_subscheme ≫ C.finite_local_ideals.local_ideal_sheaf.subschemeι) := by
  rw [C.closed_subscheme_lift_comp]
  infer_instance

theorem closed_immersion_to_subscheme (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.to_closed_subscheme := by
  have := closed_immersion_subscheme_comp C
  exact AlgebraicGeometry.IsClosedImmersion.of_comp C.to_closed_subscheme
    C.finite_local_ideals.local_ideal_sheaf.subschemeι

instance closed_immersion_to_subscheme_1 (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.to_closed_subscheme :=
  C.closed_immersion_to_subscheme

def presentation_ideal_sheaf (C : LocalIdealPresentation p τ I c) : C.finite_local_ideals.lie_word_functional_of_graph_condition.IdealSheafData :=
  (ideal_sheaf_image_1 τ I).comap C.proj

theorem chart_ideal_eq_comap_image (C : LocalIdealPresentation p τ I c) :
    C.presentation_ideal_sheaf = (ideal_sheaf_image_1 τ I).comap C.proj := rfl

def subscheme_ideal (C : LocalIdealPresentation p τ I c) :
    C.finite_local_ideals.local_ideal_sheaf.subscheme.IdealSheafData :=
  C.presentation_ideal_sheaf.comap C.finite_local_ideals.local_ideal_sheaf.subschemeι

theorem subscheme_ideal_eq_comap (C : LocalIdealPresentation p τ I c) :
    C.subscheme_ideal = C.presentation_ideal_sheaf.comap C.finite_local_ideals.local_ideal_sheaf.subschemeι := rfl

private theorem local_kernel_restriction (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ]
    (i : C.finite_local_ideals.idx) :
    C.finite_local_ideals.binary_coordinate_ideal i ≤ restrict_ideal_sheaf (Scheme.Hom.ker τ) (C.finite_local_ideals.domains_open i) := by
  rcases C.adapted i with ⟨htop, hnot⟩ | ⟨n, ch, S, j, hcard, h_mem_2158, exists_det_difference_representation, hloc⟩
  · have h1 := restrict_kernel_eq_top τ (C.finite_local_ideals.domains_open i) hnot
    rw [htop]
    exact h1.ge
  · rw [hloc, exists_det_difference_representation]
    exact ch.coordinate_stratum_ideal_mono (Finset.singleton_subset_iff.mpr h_mem_2158)

private theorem local_ideal_le_comap_ker (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ] :
    C.finite_local_ideals.local_ideal_sheaf ≤ (Scheme.Hom.ker τ).comap C.finite_local_ideals.local_ideals_projection := by
  refine SchemeGeometry_1.FiniteLocalIdeals.ideal_le_of_local_comap_le C.finite_local_ideals ?_
  intro i
  rw [SchemeGeometry_1.FiniteLocalIdeals.comap_local_ideal_sheaf,
    ← Scheme.IdealSheafData.comap_comp,
    SchemeGeometry_1.FiniteLocalIdeals.local_morphism_comp_projection]
  exact local_kernel_restriction C i

theorem subscheme_ideal_image (C : LocalIdealPresentation p τ I c)
    [IsClosedImmersion τ] :
    C.presentation_ideal_sheaf = ideal_sheaf_image_1 C.finite_local_ideals.local_ideal_sheaf.subschemeι C.subscheme_ideal := by
  have hG : Scheme.Hom.ker C.finite_local_ideals.local_ideal_sheaf.subschemeι = C.finite_local_ideals.local_ideal_sheaf := by
    simp
  have hle : Scheme.Hom.ker C.finite_local_ideals.local_ideal_sheaf.subschemeι ≤ C.presentation_ideal_sheaf := by
    rw [hG, C.chart_ideal_eq_comap_image]
    exact le_trans (local_ideal_le_comap_ker C)
      (Scheme.IdealSheafData.comap_mono C.proj (kernel_le_map τ I))
  have h2 := ker_subscheme_comp_of_comap C.finite_local_ideals.local_ideal_sheaf.subschemeι C.presentation_ideal_sheaf hle
    C.subscheme_ideal C.subscheme_ideal_eq_comap
  exact h2.symm

theorem subscheme_ideal_eq_image (C : LocalIdealPresentation p τ I c)
    [IsClosedImmersion τ] :
    C.subscheme_ideal = ideal_sheaf_image_1 C.to_closed_subscheme (I.comap C.structure_morphism_3) := by
  have hqc : AlgebraicGeometry.QuasiCompact τ := inferInstance
  have exists_chain_preimage : AlgebraicGeometry.Flat C.proj :=
    SchemeGeometry_1.FiniteLocalIdeals.flat_local_ideals_projection C.finite_local_ideals
  have h1 : (ideal_sheaf_image_1 τ I).comap C.proj
      = ideal_sheaf_image_1 C.chart_projection (I.comap C.structure_morphism_3) :=
    ideal_image_flat_base_change C.chart_projection_is_pullback I
  have h2 : ideal_sheaf_image_1 C.chart_projection (I.comap C.structure_morphism_3)
      = ideal_sheaf_image_1 C.finite_local_ideals.local_ideal_sheaf.subschemeι
          (ideal_sheaf_image_1 C.to_closed_subscheme (I.comap C.structure_morphism_3)) := by
    have h := Scheme.IdealSheafData.map_comp (I.comap C.structure_morphism_3) C.to_closed_subscheme
      C.finite_local_ideals.local_ideal_sheaf.subschemeι
    rw [C.closed_subscheme_lift_comp] at h
    exact h
  have h3 : (ideal_sheaf_image_1 C.finite_local_ideals.local_ideal_sheaf.subschemeι
        (ideal_sheaf_image_1 C.to_closed_subscheme (I.comap C.structure_morphism_3))).comap
        C.finite_local_ideals.local_ideal_sheaf.subschemeι
      = ideal_sheaf_image_1 C.to_closed_subscheme (I.comap C.structure_morphism_3) :=
    map_comap_closed_immersion
      C.finite_local_ideals.local_ideal_sheaf.subschemeι (ideal_sheaf_image_1 C.to_closed_subscheme (I.comap C.structure_morphism_3))
  rw [C.subscheme_ideal_eq_comap, C.chart_ideal_eq_comap_image, h1, h2, h3]

end LocalIdealPresentation

end SchemeGeometry_7

end
