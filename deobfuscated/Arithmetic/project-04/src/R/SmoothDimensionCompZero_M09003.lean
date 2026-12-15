import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.SmoothRestriction_M89968
import R.SchemeHypothesis_M88821
import R.AffineTargetData_M21731
import R.FieldPropertyOfSchemeHypothesis_M16862
import R.FlatBaseChangeCompatible_M04576
import R.ExistsValuationPreservingLinearRetract_M55689
import R.ReducedSchemeResolutionOfRule_M81407
import R.CompatibleBlowupStep_M84508
import R.FiniteBlowupSequenceOfRelation_M78985
import R.FiniteTypeSchemeReduction_M20651
import R.PlaneInterpolationBound_M40628
import R.CompatibleBlowupStep_M64189
import R.ExistsAffineOpenNeighborhood_M21671
import R.BasicOpenAppRestrict_M52133
import R.StableUnderBaseChangedEndomorphism_M91027
import R.IntegralLieBracketBasis_M20838
import R.SmoothPushforward_M01475
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.BlowupSequenceOpenCover_M27865
import R.MemSupportComapOfMemSupport_M09138
import R.TerminalSmoothPreimageCondition_M65510
import R.TerminalMapLocalEqSnd_M54978
import R.ComapVanishingIdeal_M22091
import R.CoverTopMapCompTerminal_M99161
import R.FiniteBlowupSequenceOfRelation_M95276
import R.CoverTerminalSquare_M68874
import R.ResolutionIffForallReduced_M57058
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def scheme_data_condition_1 (B : affine_blowup_sequence_family.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) (coordinate_condition_comp : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.LocallyOfFiniteType coordinate_condition_comp] [AlgebraicGeometry.QuasiCompact coordinate_condition_comp]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u],
    u ≫ self_adjoint_lie_projection_reindex = coordinate_condition_comp → compatible_blowup_sequences u (B k V coordinate_condition_comp) (B k Y self_adjoint_lie_projection_reindex)

theorem resolution_of_smooth_pushforward (A : scheme_data_type.{u})
    (hAlg : SmoothPushforward A) (hw : scheme_admissible A)
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_12420 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (hex : scheme_invariance_condition_1 A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous)
    (hcmp : scheme_tower_condition_1.{u}) :
    scheme_data_condition_1 (local_scheme_construction A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex) := by
  intro k _ _ Y V self_adjoint_lie_projection_reindex coordinate_condition_comp _ _ _ _ _ _ _ _ u r _ hu
  exact admissible_resolution_compatibility A hAlg hw h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex hcmp
    k Y V self_adjoint_lie_projection_reindex coordinate_condition_comp u r hu

private theorem smooth_dimension_comp_zero {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r f]
    [AlgebraicGeometry.SmoothOfRelativeDimension 0 g] :
    AlgebraicGeometry.SmoothOfRelativeDimension r (f ≫ g) := by
  have h : AlgebraicGeometry.SmoothOfRelativeDimension (r + 0) (f ≫ g) := inferInstance
  simpa using h

private theorem smooth_dimension_zero_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension 0 f]
    [AlgebraicGeometry.SmoothOfRelativeDimension r g] :
    AlgebraicGeometry.SmoothOfRelativeDimension r (f ≫ g) := by
  have h : AlgebraicGeometry.SmoothOfRelativeDimension (0 + r) (f ≫ g) := inferInstance
  simpa using h

private theorem image_le_preimage_of_comp {X Y : Scheme.{u}} (f : X ⟶ Y) (Z : X.Opens) (U₀ : Y.Opens)
    (W : Z.toScheme.Opens) (e : W ≤ (Z.ι ≫ f) ⁻¹ᵁ U₀) : Z.ι ''ᵁ W ≤ f ⁻¹ᵁ U₀ := by
  rintro x ⟨w, hw, rfl⟩
  simpa using e hw

private theorem smooth_relative_dim_respects_iso (r : ℕ) :
    MorphismProperty.RespectsIso
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u}) := by
  have hL : MorphismProperty.RespectsLeft
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u})
      (MorphismProperty.isomorphisms Scheme.{u}) := by
    constructor
    intro X Y Z i hi f hf
    have : CategoryTheory.IsIso i := hi
    have : AlgebraicGeometry.IsOpenImmersion i := inferInstance
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 i := inferInstance
    have := hf
    exact smooth_dimension_zero_comp i f r
  have hR : MorphismProperty.RespectsRight
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u})
      (MorphismProperty.isomorphisms Scheme.{u}) := by
    constructor
    intro X Y Z i hi f hf
    have : CategoryTheory.IsIso i := hi
    have : AlgebraicGeometry.IsOpenImmersion i := inferInstance
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 i := inferInstance
    have := hf
    exact smooth_dimension_comp_zero f i r
  exact ⟨⟩

private theorem smooth_relative_dim_of_open_cover (r : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type u} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (H : ∀ i, AlgebraicGeometry.SmoothOfRelativeDimension r ((U i).ι ≫ f)) :
    AlgebraicGeometry.SmoothOfRelativeDimension r f := by
  refine ⟨fun x => ?_⟩
  have htop : x ∈ (⊤ : X.Opens) := trivial
  rw [← hU] at htop
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp htop
  obtain ⟨H'⟩ := H i
  obtain ⟨U₀, hU₀, W, hW, hxW, e, eval2_smul_of_is_homogeneous⟩ := H' ⟨x, hi⟩
  have e' : (U i).ι ''ᵁ W ≤ f ⁻¹ᵁ U₀ := image_le_preimage_of_comp f (U i) U₀ W e
  have hle : W ≤ (U i).ι ⁻¹ᵁ ((U i).ι ''ᵁ W) := by
    intro w hw
    exact ⟨w, hw, rfl⟩
  refine ⟨U₀, hU₀, (U i).ι ''ᵁ W, hW.image_of_isOpenImmersion (U i).ι,
    ⟨⟨x, hi⟩, hxW, rfl⟩, e', ?_⟩
  have h1 := Scheme.Hom.appLE_comp_appLE (U i).ι f U₀ ((U i).ι ''ᵁ W) W e' hle
  have h2 := Scheme.Opens.ι_appLE (U i) ((U i).ι ''ᵁ W) W hle
  have h3 : X.presheaf.map (homOfLE (le_refl ((U i).ι ''ᵁ W))).op
      = 𝟙 (X.presheaf.obj (Opposite.op ((U i).ι ''ᵁ W))) := by
    simp
  have h23 := h2.trans h3
  have key : ((U i).ι ≫ f).appLE U₀ W e = f.appLE U₀ ((U i).ι ''ᵁ W) e' :=
    h1.symm.trans ((congrArg (fun m => f.appLE U₀ ((U i).ι ''ᵁ W) e' ≫ m) h23).trans
      (Category.comp_id _))
  exact Eq.mp (congrArg (fun m =>
    RingHom.IsStandardSmoothOfRelativeDimension r (CommRingCat.Hom.hom m)) key) eval2_smul_of_is_homogeneous

private theorem smooth_relative_dim_local_at_source (r : ℕ) :
    AlgebraicGeometry.IsZariskiLocalAtSource
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u}) := by
  have := smooth_relative_dim_respects_iso r
  refine AlgebraicGeometry.IsZariskiLocalAtSource.mk' ?_ ?_
  · intro X Y f U hf
    have := hf
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 U.ι := inferInstance
    exact smooth_dimension_zero_comp U.ι f r
  · intro X Y f ι U hU H
    exact smooth_relative_dim_of_open_cover r f U hU H

theorem smooth_relative_dim_of_refinement {X' X : Scheme.{u}} (φ : X' ⟶ X) (r : ℕ)
    [AlgebraicGeometry.SmoothOfRelativeDimension r φ] {ι κ : Type u}
    (U : ι → X.Opens) (V : κ → X'.Opens) (β : κ → ι)
    (hβ : ∀ a, V a ≤ φ ⁻¹ᵁ (U (β a))) :
    AlgebraicGeometry.SmoothOfRelativeDimension r (open_family_map φ U V β hβ) := by
  have := smooth_relative_dim_local_at_source r
  have h : ∀ a : κ, AlgebraicGeometry.SmoothOfRelativeDimension r
      (φ.resLE (U (β a)) (V a) (hβ a) ≫ Sigma.ι (fun i => (U i).toScheme) (β a)) := by
    intro a
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0
        (Sigma.ι (fun i => (U i).toScheme) (β a)) := inferInstance
    exact smooth_dimension_comp_zero _ _ r
  exact AlgebraicGeometry.IsZariskiLocalAtSource.sigmaDesc h

theorem resolution_base_change_reduced {k : Type u} [Field k]
    {X X' : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r φ]
    (hφ : φ ≫ f = f') :
    ∃ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
      (W' : Scheme.{u}) (q' : W' ⟶ Spec (CommRingCat.of k)) (c' : W' ⟶ X') (ψ : W' ⟶ W),
      AlgebraicGeometry.IsAffine W ∧ AlgebraicGeometry.IsReduced W ∧
        AlgebraicGeometry.LocallyOfFiniteType q ∧ AlgebraicGeometry.QuasiCompact q ∧
        AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ f = q ∧
      AlgebraicGeometry.IsAffine W' ∧ AlgebraicGeometry.IsReduced W' ∧
        AlgebraicGeometry.LocallyOfFiniteType q' ∧ AlgebraicGeometry.QuasiCompact q' ∧
        AlgebraicGeometry.Etale c' ∧ AlgebraicGeometry.Surjective c' ∧ c' ≫ f' = q' ∧
      AlgebraicGeometry.SmoothOfRelativeDimension r ψ ∧ ψ ≫ c = c' ≫ φ ∧ ψ ≫ q = q' := by
  have h_subset_83 : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace f
  have h_loc_25152 : CompactSpace ↥X' := QuasiCompact.compactSpace_of_compactSpace f'
  obtain ⟨ι, hι, U, h_loc_14748, h_loc_7411⟩ := exists_finite_affine_open_cover X
  have : Finite ι := hι
  obtain ⟨κ, hκ, V, β, h_loc_11180, hβ, h_ne_50⟩ := exists_affine_cover_refinement φ U h_loc_7411
  have : Finite κ := hκ
  have h_loc_20194 : AlgebraicGeometry.IsAffine (open_family_scheme X U) := affine_open_family X U h_loc_14748
  have h_loc_16376 : AlgebraicGeometry.IsAffine (open_family_scheme X' V) := affine_open_family X' V h_loc_11180
  have h_loc_17032 : CompactSpace ↥(open_family_scheme X U) := inferInstance
  have h_exists_157 : CompactSpace ↥(open_family_scheme X' V) := inferInstance
  exact ⟨open_family_scheme X U, open_family_morphism X U ≫ f, open_family_morphism X U,
    open_family_scheme X' V, open_family_morphism X' V ≫ f', open_family_morphism X' V,
    open_family_map φ U V β hβ,
    h_loc_20194, inferInstance, inferInstance,
    quasi_compact_of_subsingleton_target (open_family_morphism X U ≫ f), inferInstance,
    surjective_open_family_morphism X U h_loc_7411, rfl,
    h_loc_16376, inferInstance, inferInstance,
    quasi_compact_of_subsingleton_target (open_family_morphism X' V ≫ f'), inferInstance,
    surjective_open_family_morphism X' V h_ne_50, rfl,
    smooth_relative_dim_of_refinement φ r U V β hβ,
    open_family_naturality φ U V β hβ,
    (by rw [← Category.assoc, open_family_naturality, Category.assoc, hφ])⟩

theorem resolution_of_local_data (B : affine_blowup_sequence_family.{u})
    (hB : scheme_data_condition_1 B) (R : scheme_family.{u})
    (hR : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      [AlgebraicGeometry.IsReduced Y], blowup_sequence_condition B k Y p (R k Y p)) :
    scheme_rule_condition R := by
  intro k _ _ X X' f f' _ _ _ _ _ _ φ r _ hφ
  obtain ⟨W, q, c, W', q', c', ψ, h_loc_20194, h_arg_5363, h_arg_3878, h_arg_2391, h_loc_12729, h_arg_7049, h_loc_4405,
    h_loc_16376, h_arg_613, h_arg_264, h_arg_8377, h_arg_4242, h_arg_6562, h_arg_557, h_arg_5719, h_loc_9247, h_loc_5539⟩ :=
    resolution_base_change_reduced f f' φ r hφ
  have := h_loc_20194
  have := h_arg_5363
  have := h_arg_3878
  have := h_arg_2391
  have := h_loc_12729
  have := h_arg_7049
  have := h_loc_16376
  have := h_arg_613
  have := h_arg_264
  have := h_arg_8377
  have := h_arg_4242
  have := h_arg_6562
  have := h_arg_5719
  have h_loc_11038 : AlgebraicGeometry.Smooth φ :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth r φ
  have h_loc_8581 : AlgebraicGeometry.Smooth ψ :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth r ψ
  have h_loc_18505 : AlgebraicGeometry.Flat φ := inferInstance
  have h_loc_12671 : AlgebraicGeometry.Flat ψ := inferInstance
  have h_loc_15548 : AlgebraicGeometry.Flat c' := inferInstance
  have hcs : ∀ y : ↥X, ∃ w, c w = y := fun y => h_arg_7049.surj y
  have h_loc_24064 : ∀ y : ↥X', ∃ w, c' w = y := fun y => h_arg_6562.surj y
  have hA : scheme_data_compatible c (B k W q) (R k X f) := hR k X f W q c h_loc_4405 hcs
  have hA' : scheme_data_compatible c' (B k W' q') (R k X' f') := hR k X' f' W' q' c' h_arg_557 h_loc_24064
  have hC : compatible_blowup_sequences ψ (B k W' q') (B k W q) := hB k W W' q q' ψ r h_loc_5539
  have h1 : scheme_data_compatible φ ((R k X f).flat_pullback φ) (R k X f) :=
    flat_base_change_compatible (R k X f) φ
  have h2 : scheme_data_compatible c' (((R k X f).flat_pullback φ).flat_pullback c')
      ((R k X f).flat_pullback φ) :=
    flat_base_change_compatible ((R k X f).flat_pullback φ) c'
  have h3 : scheme_data_compatible (c' ≫ φ) (((R k X f).flat_pullback φ).flat_pullback c')
      (R k X f) := h2.comp h1
  have h4 : scheme_data_compatible ψ ((B k W q).flat_pullback ψ) (B k W q) :=
    flat_base_change_compatible (B k W q) ψ
  have h5 : scheme_data_compatible (c' ≫ φ) ((B k W q).flat_pullback ψ) (R k X f) := by
    have h_le_825 : scheme_data_compatible (ψ ≫ c) ((B k W q).flat_pullback ψ) (R k X f) := h4.comp hA
    rwa [h_loc_9247] at h_le_825
  have abv_100 := h3.plane_interpolation_bound h5
  have h7 := abv_100.compatible_blowup_step
  have h_loc_9582 : compatible_blowup_sequences ψ ((B k W q).flat_pullback ψ).compatible_blowup_step (B k W q) := h4.compatible_blowup_step_1
  have h_loc_102 := hC.option_equiv_marked_label h_loc_9582
  have hlo_156 := h_loc_102.trans h7.symm
  have h_loc_5274 := h2.compatible_blowup_step
  have h12 := hA'.ten_variable_degree_induction h_loc_5274 hlo_156
  have h13 : compatible_blowup_sequences φ ((R k X f).flat_pullback φ).compatible_blowup_step (R k X f) :=
    h1.compatible_blowup_step_1
  exact h13.finite_blowup_sequence_of_relation h12.symm

private theorem affine_resolution_compatibility (B : affine_blowup_sequence_family.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      admissible_blowup_sequence k Y p (B k Y p))
    (h_loc_11860 : scheme_relation_condition B)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    (s : BlowupSequence_1 Y) (hc : blowup_sequence_condition B k Y p s) :
    admissible_blowup_sequence k Y p s := by
  obtain ⟨W, q, g, h_loc_20194, h_arg_5363, h_arg_3878, h_arg_2391, h_loc_13102, hgsurj, hgq⟩ :=
    exists_reduced_affine_model Y p
  have := h_loc_20194
  have := h_arg_5363
  have := h_arg_3878
  have := h_arg_2391
  have := h_loc_13102
  have := hgsurj
  have : AlgebraicGeometry.Flat g := inferInstance
  have hsurj : ∀ y : ↥Y, ∃ w, g w = y := fun y => hgsurj.surj y
  have h1 : scheme_data_compatible g (B k W q) s := hc W q g hgq hsurj
  have h2 : scheme_data_compatible g (B k W q) (B k Y p) := h_loc_11860 k Y W p q g hgq hsurj
  exact admissible_blowup_sequence.finite_blowup_sequence_of_relation k Y p (h2.ten_variable_degree_induction h1 (BlowupSequence_1.blowup_sequence_compatible_refl _)) (hres k Y p)

private theorem affine_resolution_descent (B : affine_blowup_sequence_family.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      admissible_blowup_sequence k Y p (B k Y p))
    (h_loc_11860 : scheme_relation_condition B) (R : scheme_family.{u})
    (h_arg_10596 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      [AlgebraicGeometry.IsReduced Y], blowup_sequence_condition B k Y p (R k Y p))
    (h_loc_1982 : scheme_rule_condition R)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X] :
    admissible_blowup_sequence k X f (R k X f) := by
  have h_loc_11988 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsOpenImmersion (X.affineCover.f i) := fun _ => inferInstance
  have hA : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsAffine (X.affineCover.X i) := fun _ => inferInstance
  have h_loc_9872 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsReduced (X.affineCover.X i) := by
    intro i
    have := h_loc_11988 i
    exact inferInstance
  have h_loc_21229 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.LocallyOfFiniteType (X.affineCover.f i ≫ f) := by
    intro i
    have := h_loc_11988 i
    exact inferInstance
  have h_loc_15488 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.QuasiCompact (X.affineCover.f i ≫ f) := by
    intro i
    have := hA i
    have : CompactSpace ↥(X.affineCover.X i) := inferInstance
    exact quasi_compact_of_subsingleton_target (X.affineCover.f i ≫ f)
  have h_loc_22687 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.SmoothOfRelativeDimension 0 (X.affineCover.f i) := by
    intro i
    have := h_loc_11988 i
    exact inferInstance
  have d : BlowupSequenceOpenCover k f (R k X f) := by
    refine
      { cover := X.affineCover
        seq := fun i =>
          haveI := h_loc_21229 i
          haveI := h_loc_15488 i
          haveI := h_loc_9872 i
          R k (X.affineCover.X i) (X.affineCover.f i ≫ f)
        isPullback := ?_
        finiteType := h_loc_21229
        morphism_compatibility := ?_ }
    · intro i
      have := h_loc_21229 i
      have := h_loc_15488 i
      have := h_loc_9872 i
      have := h_loc_22687 i
      exact h_loc_1982 k X (X.affineCover.X i) f (X.affineCover.f i ≫ f)
        (X.affineCover.f i) 0 rfl
    · intro i
      have := hA i
      have := h_loc_21229 i
      have := h_loc_15488 i
      have := h_loc_9872 i
      exact affine_resolution_compatibility B hres h_loc_11860 k (X.affineCover.X i)
        (X.affineCover.f i ≫ f)
        (R k (X.affineCover.X i) (X.affineCover.f i ≫ f))
        (h_arg_10596 k (X.affineCover.X i) (X.affineCover.f i ≫ f))
  refine ⟨d.smooth_terminal_comp, d.proper_terminal_map, d.iso_terminal_map_on_smooth_locus, ?_,
    d.nonsmooth_locus_condition, d.terminal_preimage_ideal_condition⟩
  exact d.terminal_smooth_preimage_condition

theorem resolution_of_affine_resolution (B : affine_blowup_sequence_family.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      admissible_blowup_sequence k Y p (B k Y p))
    (h_loc_11860 : scheme_relation_condition B) (hopen : blowup_compatibility_of_affine_open B)
    (h_loc_7392 : scheme_family_admissible B) (hsmooth : scheme_data_condition_1 B) :
    scheme_resolution_condition.{u} := by
  have center_eq_comap_1 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y] (i : ℕ),
      i < (B k Y p).length → (B k Y p).center i ≠ ⊤ := by
    intro k _ _ Y p _ _ _ _ i hi
    exact affine_blowup_sequence_family.finite_type_scheme_reduction B hopen k Y p i hi
  have H := resolution_of_reduced_finite_type B center_eq_comap_1 h_loc_11860
  obtain ⟨R, h_arg_10596⟩ : ∃ R : scheme_family.{u},
      ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
        (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
        [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y],
        blowup_sequence_condition B k Y p (R k Y p) :=
    ⟨fun k _ _ Y p _ _ _ => (H k Y p).choose,
      fun k _ _ Y p _ _ _ => (H k Y p).choose_spec.2⟩
  have h_loc_1982 : scheme_rule_condition R :=
    resolution_of_local_data B hsmooth R h_arg_10596
  refine ⟨R, ?_, h_loc_1982, resolution_family_condition B hopen h_loc_7392 R h_arg_10596⟩
  refine (resolution_iff_forall_reduced R).mpr ?_
  intro k _ _ X f _ _ _
  exact affine_resolution_descent B hres h_loc_11860 R h_arg_10596 h_loc_1982 k X f

theorem scheme_resolution_of_compatibility (A : scheme_data_type.{u})
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_12420 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (hAlg : SmoothPushforward A) (hw : scheme_admissible A)
    (hex : scheme_invariance_condition_1 A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous) (hcmp : scheme_tower_condition_1.{u})
    (h_loc_18154 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      admissible_blowup_sequence k Y p (local_scheme_construction A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex k Y p)) :
    scheme_resolution_condition.{u} :=
  resolution_of_affine_resolution
    (local_scheme_construction A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex) h_loc_18154
    (resolution_invariance_of_admissible A hAlg hw h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex hcmp)
    (resolution_comparison_of_admissible A hAlg hw h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex hcmp)
    (resolution_condition_of_admissible A hAlg hw h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex hcmp)
    (resolution_of_smooth_pushforward A hAlg hw h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex hcmp)

end SchemeGeometry_7

end
