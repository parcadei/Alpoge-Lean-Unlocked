import Mathlib
import R.SchemeResolutionProperty_M25534
import R.CoordinateEqAppTop_M08729
import R.RelativeDimensionIffLocalCharts_M59985
import R.SchemeHypothesis_M88821
import R.AffineCoordinatePrecomp_M25199
import R.SchemeResolutionCondition_M22456
import R.ReindexCompStructureMorphism_M43004
import R.AffineTargetData_M21731
import R.AffineCoordinateMap_M56705
import R.SectionInducedMorphismComp_M91250
import R.AffineMorphismGerm_M50658
import R.SchemeOverField_M99152
import R.HomCongruenceOfTraceNondegenerate_M31313

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

structure AffineTargetComparison {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} {coordinate_condition_comp : V ⟶ Spec (CommRingCat.of k)}
    {G : AffineTargetData k Y self_adjoint_lie_projection_reindex} (P : AffineCoordinateMap G) (H : AffineTargetData k V coordinate_condition_comp)
    (u : V ⟶ Y) (r : ℕ) (y : ↥V) extends AffineMorphismGerm G H u y where
  threshold : ℕ
  presentation : ∀ N : ℕ, threshold ≤ N →
    ∃ σ : base_scheme ⟶ affine_space k (ULift.{u, 0} (Fin (P.dim + N + 1))),
      AlgebraicGeometry.IsClosedImmersion σ ∧
      σ ≫ structure_morphism_2 k (ULift.{u, 0} (Fin (P.dim + N + 1))) = structure_morphism_1 ∧
      relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin (P.dim + N + 1)))) σ
        (P.unit_value + (N - r) + 1)
  le_recursive_complexity_bound : r ≤ threshold

theorem coordinate_scheme_condition (hS : scheme_resolution_condition_1.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) (coordinate_condition_comp : V ⟶ Spec (CommRingCat.of k))
    (G : AffineTargetData k Y self_adjoint_lie_projection_reindex) (P : AffineCoordinateMap G) (H : AffineTargetData k V coordinate_condition_comp)
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ self_adjoint_lie_projection_reindex = coordinate_condition_comp) (y : ↥V) :
    Nonempty (AffineTargetComparison P H u r y) := by
  classical
  obtain ⟨V₀, h_arg_8601, h_arg_9531, A', h_le_2183, h_arg_13874, h_arg_13328, h_arg_283, h_arg_10134, gg, h_loc_3575, hgp, sec_103, h_arg_7745,
      h_arg_7455, N₀, h_arg_2941, hpres⟩ :=
    hS k Y V G.base_scheme self_adjoint_lie_projection_reindex coordinate_condition_comp G.structure_morphism_1 G.emb G.comp_eq P.dim P.unit_value P.toAffine
      P.scheme_map_identity P.homogeneous_smul_eq r u hu y
  have := h_arg_13874
  have := h_arg_13328
  have := h_arg_283
  have := h_arg_10134
  have := h_loc_3575
  have := h_arg_7745
  obtain ⟨σ₀, h_arg_10358, h_arg_5679, h_arg_9110⟩ := hpres N₀ le_rfl
  have := h_arg_10358
  have h_loc_20599 : AlgebraicGeometry.IsClosedImmersion H.emb := H.is_closed_immersion_1
  have hind := H.emb.isClosedEmbedding.toIsEmbedding.toIsInducing
  obtain ⟨Ω, h_mem_2487, h_arg_14463⟩ := hind.isOpen_iff.mp V₀.isOpen
  have h_mem_1621 : H.emb.base y ∈ Ω := by
    have h0 : y ∈ ⇑H.emb.base ⁻¹' Ω := by rw [h_arg_14463]; exact h_arg_8601
    exact h0
  obtain ⟨h_arg_7076, h_mem_1572, hyU, h_arg_1645⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen H.base_scheme)
      (U := (⟨Ω, h_mem_2487⟩ : H.base_scheme.Opens)) (x := H.emb.base y) h_mem_1621
  obtain ⟨func, rfl⟩ := h_mem_1572
  have h_mem_1144 : y ∈ (H.emb ⁻¹ᵁ H.base_scheme.basicOpen func) := hyU
  have hsub : (H.emb ⁻¹ᵁ H.base_scheme.basicOpen func) ≤ V₀ := by
    intro x hx
    have hx1 : H.emb.base x ∈ H.base_scheme.basicOpen func := hx
    have hx2 : x ∈ ⇑H.emb.base ⁻¹' Ω := h_arg_1645 hx1
    rw [h_arg_14463] at hx2
    exact hx2
  obtain ⟨L, hL⟩ : ∃ L : Γ(affine_space k (ULift.{u, 0} (Fin (P.dim + N₀))), ⊤),
      (ConcreteCategory.hom (Scheme.Hom.appTop (sec_103 ≫ σ₀))) L
        = (ConcreteCategory.hom (Scheme.Hom.appTop (V₀.ι ≫ H.emb))) func :=
    ⟨_, app_top_lift_global_section k (P.dim + N₀) (sec_103 ≫ σ₀) _⟩
  obtain ⟨h_arg_9085, hopen⟩ : ∃ h_arg_9085 : Γ(A', ⊤),
      sec_103 ⁻¹ᵁ (A'.basicOpen h_arg_9085) = V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.base_scheme.basicOpen func) := by
    refine ⟨(ConcreteCategory.hom (Scheme.Hom.appTop σ₀)) L, ?_⟩
    have eA : A'.basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop σ₀)) L)
        = σ₀ ⁻¹ᵁ ((affine_space k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L) :=
      (Scheme.preimage_basicOpen σ₀ L).symm
    have e1 : sec_103 ⁻¹ᵁ
          (σ₀ ⁻¹ᵁ ((affine_space k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L))
        = (sec_103 ≫ σ₀) ⁻¹ᵁ
          ((affine_space k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L) := rfl
    have eB : (sec_103 ≫ σ₀) ⁻¹ᵁ
          ((affine_space k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L)
        = (↑V₀ : Scheme.{u}).basicOpen
            ((ConcreteCategory.hom (Scheme.Hom.appTop (sec_103 ≫ σ₀))) L) :=
      Scheme.preimage_basicOpen _ _
    have e2 : V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.base_scheme.basicOpen func)
        = (V₀.ι ≫ H.emb) ⁻¹ᵁ (H.base_scheme.basicOpen func) := rfl
    have assemble_modular_levels : (V₀.ι ≫ H.emb) ⁻¹ᵁ (H.base_scheme.basicOpen func)
        = (↑V₀ : Scheme.{u}).basicOpen
            ((ConcreteCategory.hom (Scheme.Hom.appTop (V₀.ι ≫ H.emb))) func) :=
      Scheme.preimage_basicOpen _ _
    rw [eA, e1, eB, hL, e2, assemble_modular_levels]
  obtain ⟨θ, hθ⟩ : ∃ θ : (H.emb ⁻¹ᵁ H.base_scheme.basicOpen func).toScheme ≅
      (sec_103 ⁻¹ᵁ A'.basicOpen h_arg_9085).toScheme,
      θ.hom ≫ ((sec_103 ⁻¹ᵁ A'.basicOpen h_arg_9085).ι ≫ V₀.ι)
        = (H.emb ⁻¹ᵁ H.base_scheme.basicOpen func).ι := by
    have hrange : Set.range ⇑(H.emb ⁻¹ᵁ H.base_scheme.basicOpen func).ι.base
        = Set.range ⇑((sec_103 ⁻¹ᵁ A'.basicOpen h_arg_9085).ι ≫ V₀.ι).base := by
      have hcomp : Set.range ⇑((sec_103 ⁻¹ᵁ A'.basicOpen h_arg_9085).ι ≫ V₀.ι).base
          = ⇑V₀.ι.base '' Set.range ⇑(sec_103 ⁻¹ᵁ A'.basicOpen h_arg_9085).ι.base := by
        simp [Set.range_comp]
      rw [hcomp, hopen, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      have h4 : (↑(V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.base_scheme.basicOpen func)) : Set ↥V₀.toScheme)
          = ⇑V₀.ι.base ⁻¹' (↑(H.emb ⁻¹ᵁ H.base_scheme.basicOpen func) : Set ↥V) := rfl
      rw [h4, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
      exact (Set.inter_eq_self_of_subset_left (fun x hx => hsub hx)).symm
    exact ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq _ _ hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have h_loc_10794 : (θ.hom ≫ (sec_103 ⁻¹ᵁ A'.basicOpen h_arg_9085).ι) ≫ V₀.ι
      = (H.emb ⁻¹ᵁ H.base_scheme.basicOpen func).ι := by
    rw [Category.assoc]; exact hθ
  have h_loc_2784 : CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict sec_103 (A'.basicOpen h_arg_9085))
      ((sec_103 ⁻¹ᵁ A'.basicOpen h_arg_9085).ι ≫ (V₀.ι ≫ u)) ((A'.basicOpen h_arg_9085).ι ≫ gg) G.emb :=
    (AlgebraicGeometry.isPullback_morphismRestrict sec_103 (A'.basicOpen h_arg_9085)).paste_vert h_arg_7455
  have hcomm : CategoryTheory.CommSq θ.hom
      ((H.emb ⁻¹ᵁ H.base_scheme.basicOpen func).ι ≫ u)
      ((sec_103 ⁻¹ᵁ A'.basicOpen h_arg_9085).ι ≫ (V₀.ι ≫ u)) (𝟙 Y) := by
    constructor
    rw [Category.comp_id, ← Category.assoc, ← Category.assoc, h_loc_10794]
  have hiso : CategoryTheory.IsPullback θ.hom
      ((H.emb ⁻¹ᵁ H.base_scheme.basicOpen func).ι ≫ u)
      ((sec_103 ⁻¹ᵁ A'.basicOpen h_arg_9085).ι ≫ (V₀.ι ≫ u)) (𝟙 Y) :=
    CategoryTheory.IsPullback.of_horiz_isIso hcomm
  have h_le_4222 : CategoryTheory.IsPullback
      (θ.hom ≫ AlgebraicGeometry.morphismRestrict sec_103 (A'.basicOpen h_arg_9085))
      ((H.emb ⁻¹ᵁ H.base_scheme.basicOpen func).ι ≫ u)
      ((A'.basicOpen h_arg_9085).ι ≫ gg) G.emb := by
    have h5 := hiso.paste_horiz h_loc_2784
    rwa [Category.id_comp] at h5
  have h_loc_18373 : AlgebraicGeometry.IsAffine (A'.basicOpen h_arg_9085).toScheme :=
    (AlgebraicGeometry.isAffineOpen_top A').basicOpen h_arg_9085
  refine ⟨{
    func := func
    mem_domain := h_mem_1144
    base_scheme := (A'.basicOpen h_arg_9085).toScheme
    structure_morphism_1 := (A'.basicOpen h_arg_9085).ι ≫ h_le_2183
    is_affine := h_loc_18373
    smooth_morphism := by infer_instance
    locally_of_finite_type := by infer_instance
    quasi_compact_1 := by infer_instance
    restrict_basic_open := (A'.basicOpen h_arg_9085).ι ≫ gg
    instance_eq_inferred := by infer_instance
    comp_eq := by rw [Category.assoc, hgp]
    scalar_eq_zero_of_tangent_relation := θ.hom ≫ AlgebraicGeometry.morphismRestrict sec_103 (A'.basicOpen h_arg_9085)
    scheme_compatibility_3 := by
      have : AlgebraicGeometry.IsClosedImmersion
          (AlgebraicGeometry.morphismRestrict sec_103 (A'.basicOpen h_arg_9085)) := by infer_instance
      infer_instance
    isPullback := h_le_4222
    threshold := N₀
    le_recursive_complexity_bound := h_arg_2941
    presentation := by
      intro N hN
      obtain ⟨σ, h_arg_14451, h_arg_8138, h_arg_2228⟩ := hpres N hN
      have := h_arg_14451
      refine ⟨basic_open_to_ambient k (P.dim + N) σ h_arg_9085 ≫
          (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} (P.dim + N) 1)
            (Spec (CommRingCat.of k))).hom, by infer_instance, ?_, ?_⟩
      · rw [Category.assoc, reindex_comp_structure_morphism]
        exact affine_chart_relative_dimension k (P.dim + N) σ h_arg_9085 h_le_2183 h_arg_8138
      · exact affine_space_dimension_bound eval2_smul_of_is_homogeneous k (P.dim + N)
          (P.unit_value + (N - r)) σ h_arg_9085 h_arg_2228 }⟩

end SchemeGeometry_7

end
