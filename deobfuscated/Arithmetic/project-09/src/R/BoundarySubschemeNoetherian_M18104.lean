import Mathlib
import R.IsNoetherianOfIdealMorphism_M73586
import R.ReindexSomeComplement_M10784
import R.EtaleCoordinateChart_M97060
import R.OrderZeroOrGe_M89198
import R.MemOrderAtLeastLocus_M29553
import R.MatrixMeasureMulLe_M80962
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M10244
import R.BoundaryStepSpec_M33294
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.SchemeResolutionCriterion_M45287
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem clopen_of_disjoint_irreducible_components {S : Type*} [TopologicalSpace S]
    [NoetherianSpace S]
    (hsep : ∀ C₁ ∈ irreducibleComponents S, ∀ C₂ ∈ irreducibleComponents S,
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    {K : Set S} (hK : K ∈ irreducibleComponents S) : IsClopen K := by
  have hKc : IsClosed K := isClosed_of_mem_irreducibleComponents K hK
  have hcompl : Kᶜ = ⋃₀ (irreducibleComponents S \ {K}) := by
    ext x
    constructor
    · intro hx
      refine ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents .., ?_⟩, ?_⟩
      · simp only [Set.mem_singleton_iff]
        intro h
        exact hx (by rw [← h]; exact (irreducibleComponent_property x).2.1 rfl)
      · exact (irreducibleComponent_property x).2.1 rfl
    · rintro ⟨C, ⟨hC, hCK⟩, hxC⟩ hxK
      have eva_108 : C ≠ K := by
        intro h
        exact hCK (by simp [h])
      exact Set.disjoint_left.mp (hsep C hC K hK eva_108) hxC hxK
  have h_finite_137 : (irreducibleComponents S).Finite := NoetherianSpace.finite_irreducibleComponents
  have hfin : (irreducibleComponents S \ {K}).Finite :=
    Set.Finite.subset h_finite_137 Set.sdiff_subset
  refine ⟨hKc, ?_⟩
  rw [← isClosed_compl_iff, hcompl, Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion (fun C hC => isClosed_of_mem_irreducibleComponents C hC.1)

theorem component_of_disjoint_components {S : Type*} [TopologicalSpace S]
    [NoetherianSpace S]
    (hsep : ∀ C₁ ∈ irreducibleComponents S, ∀ C₂ ∈ irreducibleComponents S,
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    {K : Set S} (hK : K ∈ irreducibleComponents S) {x : S} (hx : x ∈ K) :
    connectedComponent x ⊆ K :=
  (clopen_of_disjoint_irreducible_components hsep hK).connectedComponent_subset hx

namespace SchemeGeometry

private theorem smooth_boundary_entry (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (j : ℕ)
    (hj : j < T.boundary.length) :
    AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := List.getElem_mem hj
  have hDiv : ideal_sheaf_over_field_condition T.structure_morphism_to_spec (T.boundary.get ⟨j, hj⟩) :=
    ((boundary_condition_iff T.structure_morphism_to_spec T.boundary).mp hV.scheme_compatibility).1 _ hmem
  exact ((smooth_condition_iff _ _).mp hDiv).2

private theorem boundary_subscheme_noetherian (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (j : ℕ) (hj : j < T.boundary.length) :
    NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme := by
  have := hV.is_noetherian_of_ideal_morphism
  have : NoetherianSpace ↥T.scheme := inferInstance
  exact (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
    (T.boundary.get ⟨j, hj⟩).subschemeι).isInducing.noetherianSpace

private theorem kernel_open_comp_ne_top {X Z : Scheme.{u}} (hX : NoetherianSpace ↥X) (V : X.Opens)
    (g : X ⟶ Z) (x : ↥X) (hx : x ∈ V) :
    AlgebraicGeometry.Scheme.Hom.ker (V.ι ≫ g) ≠ ⊤ := by
  have := hX
  have : NoetherianSpace ↥V.toScheme := inferInstanceAs (NoetherianSpace ↥(V : Set ↥X))
  intro h
  have : AlgebraicGeometry.QuasiCompact (V.ι ≫ g) := ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have hx' : x ∈ Set.range ⇑V.ι := by simpa using hx
  obtain ⟨y, hy⟩ := hx'
  have h3 : ⇑g x ∈ ((AlgebraicGeometry.Scheme.Hom.ker (V.ι ≫ g)).support : Set ↥Z) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
    exact subset_closure ⟨y, by simp [hy]⟩
  rw [h] at h3
  simp at h3

theorem distinguished_ideal_boundary_admissible (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (h_loc_16078 : T.finite_type_ideal_condition hV.membership_eq) (j : ℕ) (hj : j < T.boundary.length)
    (int_109 : SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤) :
    is_admissible_center
      ((SchemeGeometry.distinguished_ideal T).comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  classical
  have := hV.charZero
  have := hV.smooth
  have := hV.membership_eq
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) :=
    smooth_boundary_entry T hV j hj
  have h_loc_20041 : NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    boundary_subscheme_noetherian T hV j hj
  have := h_loc_20041
  have h_loc_19390 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec T.ideal T.mult := h_loc_16078
  have hcs : order_at_least_locus T.ideal T.mult = (T.ideal.support : Set ↥T.scheme) :=
    order_locus_eq_support_1 T.base T.structure_morphism_to_spec T.ideal T.mult h_loc_19390 hV.one_le_mult
  have hdisj : ∀ C₁ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      C₁ ≠ C₂ → Disjoint C₁ C₂ :=
    scheme_resolution_criterion_1 T.base (T.boundary.get ⟨j, hj⟩).subscheme
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) eval2_smul_of_is_homogeneous
  have hopen := is_open_boundary_component_order_locus T hV j hj
  rw [SchemeGeometry.boundary_ideal_eq_of_locus_1 T j hj hopen] at int_109
  have hI : SchemeGeometry.distinguished_ideal T = T.ideal := by
    show T.ideal.comap (𝟙 T.scheme) = T.ideal
    simp
  rw [hI, admissible_center_iff]
  intro C hC hsub
  have hirr : IsIrreducible C := hC.1
  obtain ⟨x, hxC⟩ := hirr.nonempty
  have h_subset_78 : C ⊆ ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult := by
    intro y hy
    have h1 : y ∈ ((T.ideal.comap (T.boundary.get ⟨j, hj⟩).subschemeι).support :
        Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := hsub hy
    rw [Set.mem_preimage, hcs]
    simpa [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] using h1
  have hxV : connectedComponent x ⊆
      ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult :=
    fun z hz => h_subset_78 (component_of_disjoint_components hdisj hC hxC hz)
  exact absurd int_109 (kernel_open_comp_ne_top h_loc_20041 _ _ x hxV)

theorem boundary_normalized_of_ideal_top (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (h_arg_10309 : T.admissible_scheme_with_ideal) (h_loc_16078 : T.finite_type_ideal_condition hV.membership_eq) (j : ℕ)
    (hj : j < T.boundary.length) (int_109 : SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤) :
    (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing := by
  have := hV.charZero
  have := hV.smooth
  have := hV.membership_eq
  have := hV.quasi_compact
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) :=
    smooth_boundary_entry T hV j hj
  have := eval2_smul_of_is_homogeneous
  have h_finite_134 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) := inferInstance
  have hqc : AlgebraicGeometry.QuasiCompact
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) := inferInstance
  have h_loc_18869 : ideal_sheaves_over_field ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec)
      ((T.boundary.eraseIdx j).map fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) :=
    boundary_erase_over_field T.structure_morphism_to_spec T.boundary hV.scheme_compatibility j hj
  have noe_100 : SchemeGeometry.boundary_ideals T = T.boundary := by
    show List.map (fun D => D.comap (𝟙 T.scheme)) T.boundary = T.boundary
    simp
  have h_loc_23664 : ideal_sheaves_over_field ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec)
      (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
        (List.take (T.boundary.length - 1) ((SchemeGeometry.boundary_ideals T).eraseIdx j))) := by
    rw [noe_100, List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt hj))]
    exact h_loc_18869
  exact ⟨hV.charZero, h_finite_134,
    distinguished_ideal_boundary_admissible T hV h_loc_16078 j hj int_109, hV.one_le_mult, hqc, eval2_smul_of_is_homogeneous, h_loc_23664⟩

end SchemeGeometry

end SchemeGeometry_7

end
