import Mathlib
import R.SchemeResolutionProperty_M25534
import R.RestrictCoordinateIdeal_M86799
import R.EtaleCoordinateChart_M97060
import R.IdealSheavesNilOfSmooth_M93428
import R.NotMemSupportOfRestrictTop_M90830
import R.MemOrderAtLeastLocus_M29553
import R.SupportComapEqPreimage_M12810
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.KernelLeMap_M50372
import R.LocalIdealPresentation_M19502
import R.LocalSqErrorCutoffEstimate_M59561
import R.CubicSplittingHeightTransfer_M17238
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private def restrict_etale_chart_1 {Y : Scheme.{u}} {k : Type u} [Field k] {q : Y ⟶ Spec (CommRingCat.of k)}
    {V : Y.Opens} {m : ℕ} (c : EtaleCoordinateChart q V m)
    (h_mem_1411 : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ c.map)) :
    EtaleCoordinateChart (V.ι ≫ q) (⊤ : V.toScheme.Opens) m where
  map := (⊤ : V.toScheme.Opens).ι ≫ c.map
  scheme_relation := by rw [Category.assoc, c.scheme_relation]
  scheme_compatibility_2 := h_mem_1411

private theorem restrict_coordinate_ideal_top {Y : Scheme.{u}} {k : Type u} [Field k]
    {q : Y ⟶ Spec (CommRingCat.of k)} {V : Y.Opens} {m : ℕ} (c : EtaleCoordinateChart q V m)
    (h_mem_1411 : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ c.map))
    (S : Finset (Fin m)) :
    restrict_ideal_sheaf (c.coordinate_stratum_ideal_1 S) (⊤ : V.toScheme.Opens) = (restrict_etale_chart_1 c h_mem_1411).coordinate_stratum_ideal_1 S := by
  simp only [restrict_ideal_sheaf_eq_comap_1, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

private theorem coordinate_divisor_of_restrict_top {Z : Scheme.{u}} {k : Type u} [Field k]
    (p : Z ⟶ Spec (CommRingCat.of k)) (int_109 : IsAffineOpen (⊤ : Z.Opens)) {m : ℕ}
    (c : EtaleCoordinateChart p (⊤ : Z.Opens) m) (j : Fin m) (D : Z.IdealSheafData)
    (hD : restrict_ideal_sheaf D (⊤ : Z.Opens) = c.coordinate_stratum_ideal_1 {j})
    (hsupp : ∀ y : ↥Z, y ∈ D.support) (y₀ : ↥Z) : False := by
  have hnzd := coordinate_mem_non_zero_divisors int_109 c j
  have hno : ∀ y : ↥Z, y ∉ Z.basicOpen (c.exists_geometric_bound_of_generators j) := by
    intro y hy
    have hu := (Z.mem_basicOpen (c.exists_geometric_bound_of_generators j) y trivial).mp hy
    have h1 : ideal_sheaf_stalk D y ≠ ⊤ := (mem_support_iff_stalk_ne_top D y).mp (hsupp y)
    apply h1
    rw [stalk_eq_span_germ p int_109 c j D hD y trivial, Ideal.span_singleton_eq_top]
    exact hu
  have hnil : IsNilpotent (c.exists_geometric_bound_of_generators j) := by
    rw [Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact int_109.isCompact]
    refine le_antisymm ?_ bot_le
    intro y hy
    exact absurd hy (hno y)
  obtain ⟨n, hn⟩ := hnil
  have bounded_field_representation_one : (1 : ↑(Z.presheaf.obj (Opposite.op (⊤ : Z.Opens)))) = 0 :=
    (mem_nonZeroDivisors_iff.mp (pow_mem hnzd n)).2 1 (by rw [one_mul, hn])
  have h1 : ideal_sheaf_stalk D y₀ ≠ ⊤ := (mem_support_iff_stalk_ne_top D y₀).mp (hsupp y₀)
  apply h1
  rw [stalk_eq_span_germ p int_109 c j D hD y₀ trivial, Ideal.eq_top_iff_one]
  have h_loc_15098 : (1 : ↑(Z.presheaf.stalk y₀)) = 0 := by
    have h := congrArg (CommRingCat.Hom.hom (Z.presheaf.germ (⊤ : Z.Opens) y₀ trivial)) bounded_field_representation_one
    simp at h
  rw [h_loc_15098]
  exact Submodule.zero_mem _

theorem exists_local_chart_on_support {Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (K : Y.IdealSheafData)
    (hfin : (irreducibleComponents ↥Y).Finite)
    (hloc : ∀ y : ↥Y, y ∈ K.support → ∃ (U : Y.Opens) (_ : y ∈ U) (m : ℕ)
      (ch : EtaleCoordinateChart q U m) (S : Finset (Fin m)),
      S.Nonempty ∧ restrict_ideal_sheaf K U = ch.coordinate_stratum_ideal_1 S) :
    is_admissible_center K := by
  rw [admissible_center_iff]
  intro T hT h_mem_2282
  have h_irred_5 : IsIrreducible T := hT.1
  have h_finite_70 : (irreducibleComponents ↥Y \ {T}).Finite := hfin.subset Set.sdiff_subset
  have h_loc_105 : IsClosed (⋃₀ (irreducibleComponents ↥Y \ {T})) := by
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion h_finite_70
      (fun s hs => isClosed_of_mem_irreducibleComponents s hs.1)
  have h_loc_23149 : ∀ z : ↥Y, z ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) → z ∈ T := by
    intro z hz
    by_cases h_loc_5482 : irreducibleComponent z = T
    · rw [← h_loc_5482]
      exact mem_irreducibleComponent
    · exact (hz (Set.mem_sUnion.mpr ⟨irreducibleComponent z,
        ⟨irreducibleComponent_mem_irreducibleComponents z,
          fun hmem => h_loc_5482 (Set.mem_singleton_iff.mp hmem)⟩,
        mem_irreducibleComponent⟩)).elim
  obtain ⟨x, h_loc_6446, h_loc_13692⟩ :
      ∃ x : ↥Y, x ∈ T ∧ x ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) := by
    by_contra hcon
    push Not at hcon
    have hsub : T ⊆ ⋃₀ ((h_finite_70.toFinset : Finset (Set ↥Y)) : Set (Set ↥Y)) := by
      intro t ht
      rw [Set.Finite.coe_toFinset]
      exact hcon t ht
    obtain ⟨C, h_mem_1238, h_lt_1099⟩ := isIrreducible_iff_sUnion_isClosed.mp h_irred_5 h_finite_70.toFinset
      (fun C hC => isClosed_of_mem_irreducibleComponents C (h_finite_70.mem_toFinset.mp hC).1) hsub
    have hC := h_finite_70.mem_toFinset.mp h_mem_1238
    exact hC.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm (hT.2 hC.1.1 h_lt_1099) h_lt_1099))
  obtain ⟨U, hxU, m, ch, S, h_loc_22759, hKU⟩ := hloc x (h_mem_2282 h_loc_6446)
  obtain ⟨j, h_mem_2158⟩ := h_loc_22759
  have h_loc_17507 : IsOpen ((U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ) :=
    U.isOpen.inter h_loc_105.isOpen_compl
  obtain ⟨V, h_loc_11180, hxV, h_loc_13353⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⟨(U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ, h_loc_17507⟩ : Y.Opens) from
      ⟨hxU, h_loc_13692⟩)
  have h_loc_1727 : (V : Set ↥Y) ⊆ ((U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ) := h_loc_13353
  have hVU : V ≤ U := fun z hz => (h_loc_1727 hz).1
  have h_loc_15536 : ∀ z : ↥Y, z ∈ V → z ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) :=
    fun z hz => (h_loc_1727 hz).2
  have hKV : restrict_ideal_sheaf K V = (ch.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 S :=
    restrict_coordinate_ideal hVU ch K S hKU
  have : IsAffine V.toScheme := h_loc_11180
  have h_loc_1381 : IsAffineOpen (⊤ : V.toScheme.Opens) := isAffineOpen_top V.toScheme
  have h_mem_1411 : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ (ch.exists_algebraically_closed_lift hVU).map) := by
    have : AlgebraicGeometry.Etale (ch.exists_algebraically_closed_lift hVU).map := (ch.exists_algebraically_closed_lift hVU).scheme_compatibility_2
    infer_instance
  have h_mem_705 : ∀ y : ↥V.toScheme, (V.ι).base y ∈ V := by
    intro y
    have h : ((V.ι).base y) ∈ (V : Set ↥Y) := by
      rw [← Scheme.Opens.range_ι V]
      exact ⟨y, rfl⟩
    exact h
  have hsupp : ∀ y : ↥V.toScheme,
      y ∈ ((ch.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 ({j} : Finset (Fin m))).support := by
    intro y
    have hyV : (V.ι).base y ∈ V := h_mem_705 y
    have hyT : (V.ι).base y ∈ T := h_loc_23149 _ (h_loc_15536 _ hyV)
    have hmem : (V.ι).base y ∈ (K.support : Set ↥Y) := h_mem_2282 hyT
    have h2 : y ∈ ((K.comap V.ι).support : Set ↥V.toScheme) := by
      rw [support_comap_eq_preimage_3 V.ι K]
      exact hmem
    have h3 : y ∈ ((ch.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 S).support := by
      rw [← hKV, restrict_ideal_sheaf_eq_comap_1]
      exact h2
    rw [← one_le_ideal_order_iff_mem_support] at h3 ⊢
    exact le_trans h3 (ideal_order_antitone_2
      ((ch.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_mono (Finset.singleton_subset_iff.mpr h_mem_2158)) y)
  have y₀ : ↥V.toScheme := (⟨x, hxV⟩ : ↥V)
  exact coordinate_divisor_of_restrict_top (V.ι ≫ q) h_loc_1381 (restrict_etale_chart_1 (ch.exists_algebraically_closed_lift hVU) h_mem_1411) j
    ((ch.exists_algebraically_closed_lift hVU).coordinate_stratum_ideal_1 ({j} : Finset (Fin m)))
    (restrict_coordinate_ideal_top (ch.exists_algebraically_closed_lift hVU) h_mem_1411 ({j} : Finset (Fin m))) hsupp y₀

namespace LocalIdealPresentation

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

abbrev associated_scheme_2 (C : LocalIdealPresentation p τ I c) : Scheme.{u} :=
  C.finite_local_ideals.local_ideal_sheaf.subscheme

abbrev structure_morphism_to_field (C : LocalIdealPresentation p τ I c) :
    C.associated_scheme_2 ⟶ Spec (CommRingCat.of k) :=
  C.finite_local_ideals.local_ideal_sheaf.subschemeι ≫ C.proj ≫ p

theorem smooth_local_presentation (C : LocalIdealPresentation p τ I c) :
    AlgebraicGeometry.Smooth C.structure_morphism_to_field :=
  ((smooth_condition_iff (C.proj ≫ p) C.finite_local_ideals.local_ideal_sheaf).mp
    C.local_coordinate_chart_condition).2

theorem presentation_empty_boundary (C : LocalIdealPresentation p τ I c) :
    ideal_sheaves_over_field C.structure_morphism_to_field ([] : List C.associated_scheme_2.IdealSheafData) := by
  have : AlgebraicGeometry.Smooth C.structure_morphism_to_field := C.smooth_local_presentation
  exact ideal_sheaves_nil_of_smooth_1 C.structure_morphism_to_field

theorem affine_presentation_ambient (C : LocalIdealPresentation p τ I c) : IsAffine C.associated_scheme_2 := by
  have : IsAffine C.finite_local_ideals.lie_word_functional_of_graph_condition := C.affine_of_affine_local_domains
  exact isAffine_of_isAffineHom C.finite_local_ideals.local_ideal_sheaf.subschemeι

instance affine_presentation_source (C : LocalIdealPresentation p τ I c) : IsAffine C.associated_scheme_2 :=
  C.affine_presentation_ambient

theorem affine_closed_presentation (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ] :
    IsAffine C.associated_scheme := by
  have : IsAffine C.finite_local_ideals.lie_word_functional_of_graph_condition := C.affine_of_affine_local_domains
  have := C.closed_immersion_chart_projection
  exact isAffine_of_isAffineHom C.chart_projection

instance affine_presentation_closed_subscheme (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ] :
    IsAffine C.associated_scheme :=
  C.affine_closed_presentation

theorem admissible_local_center (C : LocalIdealPresentation p τ I c)
    [TopologicalSpace.NoetherianSpace ↥C.finite_local_ideals.lie_word_functional_of_graph_condition] :
    is_admissible_center C.finite_local_ideals.local_ideal_sheaf := by
  refine exists_local_chart_on_support (C.proj ≫ p) C.finite_local_ideals.local_ideal_sheaf
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  obtain ⟨i, hi⟩ := C.finite_local_ideals.exists_local_ideal_open y
  rcases C.exists_quotient_derivation_of_etale i with htop | ⟨n, ch, j, hch⟩
  · exfalso
    have h1 : restrict_ideal_sheaf C.finite_local_ideals.local_ideal_sheaf (C.finite_local_ideals.local_ideal_open i) = ⊤ := by
      rw [SchemeGeometry_1.FiniteLocalIdeals.local_ideal_eq_comap, htop]
      simp
    exact not_mem_support_of_restrict_top _ _ h1 y hi hy
  · refine ⟨C.finite_local_ideals.local_ideal_open i, hi, n, C.finite_local_ideals.local_ideal_chart i ch, {j},
      ⟨j, Finset.mem_singleton_self j⟩, ?_⟩
    rw [SchemeGeometry_1.FiniteLocalIdeals.local_ideal_eq_comap, hch,
      SchemeGeometry_1.FiniteLocalIdeals.transport_coordinate_stratum_ideal]

theorem ker_to_closed_subscheme_le (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.to_closed_subscheme ≤ C.subscheme_ideal := by
  rw [C.subscheme_ideal_eq_image]
  exact kernel_le_map C.to_closed_subscheme (I.comap C.structure_morphism_3)

theorem support_subset_kernel_support (C : LocalIdealPresentation p τ I c)
    [IsClosedImmersion τ] :
    (C.subscheme_ideal.support : Set ↥C.associated_scheme_2) ⊆
      ((Scheme.Hom.ker C.to_closed_subscheme).support : Set ↥C.associated_scheme_2) := by
  intro x hx
  have hx' : x ∈ C.subscheme_ideal.support := hx
  rw [mem_support_iff_stalk_ne_top] at hx'
  show x ∈ (Scheme.Hom.ker C.to_closed_subscheme).support
  rw [mem_support_iff_stalk_ne_top]
  intro exists_det_difference_representation
  have h1 := ideal_sheaf_stalk_mono (ker_to_closed_subscheme_le C) x
  rw [exists_det_difference_representation, top_le_iff] at h1
  exact hx' h1

theorem presentation_coordinate_stratum (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ]
    [TopologicalSpace.NoetherianSpace ↥C.associated_scheme_2]
    (hloc : ∀ x : ↥C.associated_scheme, ∃ (W : C.associated_scheme_2.Opens)
      (_ : C.to_closed_subscheme.base x ∈ W) (m : ℕ) (ch : EtaleCoordinateChart C.structure_morphism_to_field W m)
      (S : Finset (Fin m)),
      S.Nonempty ∧ restrict_ideal_sheaf (Scheme.Hom.ker C.to_closed_subscheme) W = ch.coordinate_stratum_ideal_1 S) :
    is_admissible_center (Scheme.Hom.ker C.to_closed_subscheme) := by
  refine exists_local_chart_on_support C.structure_morphism_to_field (Scheme.Hom.ker C.to_closed_subscheme)
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  obtain ⟨x, hx⟩ : ∃ x : ↥C.associated_scheme, C.to_closed_subscheme.base x = y := by
    have hr : ((Scheme.Hom.ker C.to_closed_subscheme).support : Set ↥C.associated_scheme_2)
        = Set.range (⇑C.to_closed_subscheme) := by
      rw [Scheme.Hom.support_ker]
      exact (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
        C.to_closed_subscheme).isClosed_range.closure_eq
    have hy' : y ∈ Set.range (⇑C.to_closed_subscheme) := by
      rw [← hr]; exact hy
    exact hy'
  obtain ⟨W, hW, m, ch, S, hS, hres⟩ := hloc x
  exact ⟨W, hx ▸ hW, m, ch, S, hS, hres⟩

theorem presentation_chart_ideal (C : LocalIdealPresentation p τ I c) [IsClosedImmersion τ]
    [TopologicalSpace.NoetherianSpace ↥C.associated_scheme_2]
    (hloc : ∀ x : ↥C.associated_scheme, ∃ (W : C.associated_scheme_2.Opens)
      (_ : C.to_closed_subscheme.base x ∈ W) (m : ℕ) (ch : EtaleCoordinateChart C.structure_morphism_to_field W m)
      (S : Finset (Fin m)),
      S.Nonempty ∧ restrict_ideal_sheaf (Scheme.Hom.ker C.to_closed_subscheme) W = ch.coordinate_stratum_ideal_1 S) :
    is_admissible_center C.subscheme_ideal := by
  have exists_det_difference_representation := C.presentation_coordinate_stratum hloc
  rw [admissible_center_iff] at exists_det_difference_representation ⊢
  intro T hT h_mem_2282
  exact exists_det_difference_representation T hT (h_mem_2282.trans (C.support_subset_kernel_support))

theorem presentation_complexity_lt (C : LocalIdealPresentation p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p]
    [TopologicalSpace.NoetherianSpace ↥C.finite_local_ideals.lie_word_functional_of_graph_condition]
    [Nonempty ↥C.associated_scheme_2] :
    scheme_complexity C.associated_scheme_2 < scheme_complexity C.finite_local_ideals.lie_word_functional_of_graph_condition := by
  have : AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) := C.projection_locally_of_finite_type
  have : AlgebraicGeometry.QuasiCompact (C.proj ≫ p) := C.quasi_compact_chart_proj
  have exists_det_difference_representation : is_admissible_center (Scheme.Hom.ker C.finite_local_ideals.local_ideal_sheaf.subschemeι) := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact C.admissible_local_center
  exact closed_immersion_finite_type_condition (C.proj ≫ p)
    C.finite_local_ideals.local_ideal_sheaf.subschemeι exists_det_difference_representation

end LocalIdealPresentation

end SchemeGeometry_7

end
