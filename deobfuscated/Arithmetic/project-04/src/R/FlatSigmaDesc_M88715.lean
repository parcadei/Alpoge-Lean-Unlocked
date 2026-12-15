import Mathlib
import R.LiftUnique_M92452
import R.IdealSheafConditionFlatComap_M77542
import R.CoordinateEqAppTop_M08729
import R.RelativeDimensionIffLocalCharts_M59985
import R.EtaleCoordinateChart_M97060
import R.SchemeHypothesis_M88821
import R.AffineCoordinatePrecomp_M25199
import R.SchemeResolutionCondition_M22456
import R.ReindexCompStructureMorphism_M43004
import R.AffineTargetData_M21731
import R.MarkedTransformPullback_M86067
import R.AffineCoordinateMap_M56705
import R.SectionInducedMorphismComp_M91250
import R.AffineTargetComparison_M45957
import R.AffineMorphismGerm_M50658
import R.MapBaseGlobalSection_M81111
import R.IsPullbackSigma_M16686
import R.KernelFlatBaseChange_M04974
import R.ExistsAffineOpenNeighborhood_M21671
import R.SchemeOverField_M99152
import R.HomCongruenceOfTraceNondegenerate_M31313

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem locally_finite_type_local_at_source :
    IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) := by
  have h_loc_1577 : HasRingHomProperty (@LocallyOfFiniteType.{u}) RingHom.FiniteType := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) _ h_loc_1577

private theorem flat_local_at_source :
    IsZariskiLocalAtSource (@Flat.{u}) := by
  have h_loc_1577 : HasRingHomProperty (@Flat.{u}) RingHom.Flat := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@Flat.{u}) _ h_loc_1577

private theorem locally_finite_type_sigma_desc {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, LocallyOfFiniteType (f i)) :
    LocallyOfFiniteType (Limits.Sigma.desc f) := by
  have := locally_finite_type_local_at_source
  exact IsZariskiLocalAtSource.sigmaDesc hf

private theorem flat_sigma_desc {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, Flat (f i)) : Flat (Limits.Sigma.desc f) := by
  have := flat_local_at_source
  exact IsZariskiLocalAtSource.sigmaDesc hf

private theorem scheme_resolution_of_empty_boundary (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (k : Type u) [Field k] [CharZero k]
    (h_loc_23664 : ∀ (A : Scheme.{u}) (q : A ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.Smooth q → ideal_sheaves_over_field q [])
    (Y V : Scheme.{u}) (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k))
    (coordinate_condition_comp : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.LocallyOfFiniteType coordinate_condition_comp] [AlgebraicGeometry.QuasiCompact coordinate_condition_comp]
    (G : AffineTargetData k Y self_adjoint_lie_projection_reindex) (P : AffineCoordinateMap G)
    (H : AffineTargetData k V coordinate_condition_comp) (Q : AffineCoordinateMap H)
    (u : V ⟶ Y) (r : ℕ) (hu : u ≫ self_adjoint_lie_projection_reindex = coordinate_condition_comp)
    (ι : Type u) [Fintype ι] [DecidableEq ι] (pt : ι → ↥V)
    (ch : ∀ i, AffineTargetComparison P H u r (pt i))
    (N : ℕ) (hN : ∀ i, (ch i).threshold ≤ N)
    (hcov : (⨆ i, (ch i).period_coordinate_locus) = ⊤) :
    ∃ (V'' : Scheme.{u}) (h_arg_5091 : V'' ⟶ Spec (CommRingCat.of k)) (c : V'' ⟶ V),
      AlgebraicGeometry.IsAffine V'' ∧ AlgebraicGeometry.IsReduced V'' ∧
      AlgebraicGeometry.LocallyOfFiniteType h_arg_5091 ∧ AlgebraicGeometry.QuasiCompact h_arg_5091 ∧
      AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ coordinate_condition_comp = h_arg_5091 ∧
      (∃ (G' : AffineTargetData k V'' h_arg_5091) (f : G'.base_scheme ⟶ G.base_scheme),
        Nonempty (AffineCoordinateMap G') ∧
        AlgebraicGeometry.Smooth f ∧ f ≫ G.structure_morphism_1 = G'.structure_morphism_1 ∧
        CategoryTheory.IsPullback G'.emb (c ≫ u) f G.emb) ∧
      (∃ (H' : AffineTargetData k V'' h_arg_5091) (g : H'.base_scheme ⟶ H.base_scheme),
        Nonempty (AffineCoordinateMap H') ∧
        AlgebraicGeometry.Smooth g ∧ g ≫ H.structure_morphism_1 = H'.structure_morphism_1 ∧
        CategoryTheory.IsPullback H'.emb c g H.emb) := by
  classical
  have h_loc_10062 : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have h_loc_15710 : ∀ i, IsAffine (((ch i).period_coordinate_locus).toScheme) := fun i =>
    (ch i).affine_germ_locus_is_affine
  have h_loc_18373 : ∀ i, IsAffine ((ch i).base_scheme) := fun i => (ch i).is_affine
  have h_loc_22940 : ∀ i, IsAffine ((H.base_scheme.basicOpen ((ch i).func)).toScheme) := fun i =>
    (isAffineOpen_top H.base_scheme).basicOpen ((ch i).func)
  have h_loc_11180 : IsAffine (open_family_scheme V fun i => (ch i).period_coordinate_locus) :=
    affine_open_family V _ fun i => (ch i).affine_germ_locus_is_affine
  have h_loc_20565 : CompactSpace ↥(open_family_scheme V fun i => (ch i).period_coordinate_locus) := inferInstance
  obtain ⟨e, he⟩ : ∃ e : ι → k, Function.Injective e := by
    refine ⟨fun i => ((Fintype.equivFin ι i : ℕ) : k), fun a b hab => ?_⟩
    have h2 : (Fintype.equivFin ι a : ℕ) = (Fintype.equivFin ι b : ℕ) := Nat.cast_injective hab
    exact (Fintype.equivFin ι).injective (Fin.eq_of_val_eq h2)
  refine ⟨open_family_scheme V (fun i => (ch i).period_coordinate_locus),
    (open_family_morphism V fun i => (ch i).period_coordinate_locus) ≫ coordinate_condition_comp,
    open_family_morphism V (fun i => (ch i).period_coordinate_locus),
    h_loc_11180, inferInstance, inferInstance,
    quasi_compact_of_subsingleton_target .., inferInstance,
    surjective_open_family_morphism V _ hcov, rfl, ?_, ?_⟩
  · have h_loc_7834 : IsPullback (Limits.Sigma.map fun i => (ch i).scalar_eq_zero_of_tangent_relation)
        ((open_family_morphism V fun i => (ch i).period_coordinate_locus) ≫ u)
        (Limits.Sigma.desc fun i => (ch i).restrict_basic_open) G.emb := by
      have h0 : IsPullback (Limits.Sigma.map fun i => (ch i).scalar_eq_zero_of_tangent_relation)
          (Limits.Sigma.desc fun i => ((ch i).period_coordinate_locus).ι ≫ u)
          (Limits.Sigma.desc fun i => (ch i).restrict_basic_open) G.emb :=
        is_pullback_sigma G.emb (fun i => (ch i).base_scheme)
          (fun i => ((ch i).period_coordinate_locus).toScheme) (fun i => (ch i).scalar_eq_zero_of_tangent_relation)
          (fun i => ((ch i).period_coordinate_locus).ι ≫ u) (fun i => (ch i).restrict_basic_open)
          (fun i => (ch i).isPullback)
      have h_loc_10877 : (Limits.Sigma.desc fun i => ((ch i).period_coordinate_locus).ι ≫ u)
          = (open_family_morphism V fun i => (ch i).period_coordinate_locus) ≫ u := by
        refine Limits.Sigma.hom_ext _ _ fun i => ?_
        simp
      rwa [h_loc_10877] at h0
    have h_loc_11325 : Smooth (Limits.Sigma.desc fun i => (ch i).restrict_basic_open) :=
      smooth_sigma_desc _ fun i => (ch i).instance_eq_inferred
    have h_loc_3404 : (Limits.Sigma.desc fun i => (ch i).restrict_basic_open) ≫ G.structure_morphism_1
        = Limits.Sigma.desc fun i => (ch i).structure_morphism_1 := by
      refine Limits.Sigma.hom_ext _ _ fun i => ?_
      simp [(ch i).comp_eq]
    have h_loc_4380 :
        Smooth ((Limits.Sigma.desc fun i => (ch i).restrict_basic_open) ≫ G.structure_morphism_1) := by
      rw [h_loc_3404]
      exact smooth_sigma_desc _ fun i => (ch i).smooth_morphism
    have h_finite_89 :
        LocallyOfFiniteType ((Limits.Sigma.desc fun i => (ch i).restrict_basic_open) ≫ G.structure_morphism_1) := by
      rw [h_loc_3404]
      exact locally_finite_type_sigma_desc _ fun i => (ch i).locally_of_finite_type
    have h_loc_3826 : IsAffine (∐ fun i => (ch i).base_scheme) := inferInstance
    have h_loc_19216 : CompactSpace ↥(∐ fun i => (ch i).base_scheme) := inferInstance
    have h_loc_4375 :
        QuasiCompact ((Limits.Sigma.desc fun i => (ch i).restrict_basic_open) ≫ G.structure_morphism_1) :=
      quasi_compact_of_subsingleton_target ..
    have h_loc_10398 : IsClosedImmersion (Limits.Sigma.map fun i => (ch i).scalar_eq_zero_of_tangent_relation) :=
      MorphismProperty.of_isPullback (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
        h_loc_7834.flip G.is_closed_immersion_1
    have h_loc_10792 : QuasiCompact G.emb := inferInstance
    have h_loc_24076 : QuasiCompact (Limits.Sigma.map fun i => (ch i).scalar_eq_zero_of_tangent_relation) :=
      quasi_compact_of_pullback h_loc_7834.flip
    have h_loc_10750 : Flat (Limits.Sigma.desc fun i => (ch i).restrict_basic_open) :=
      flat_sigma_desc _ fun i => inferInstance
    have h_loc_5094 : (Limits.Sigma.map fun i => (ch i).scalar_eq_zero_of_tangent_relation).ker
        = G.emb.ker.comap (Limits.Sigma.desc fun i => (ch i).restrict_basic_open) :=
      kernel_flat_base_change h_loc_7834.flip
    have h_loc_20593 : is_admissible_center (Limits.Sigma.map fun i => (ch i).scalar_eq_zero_of_tangent_relation).ker := by
      rw [h_loc_5094]
      exact is_admissible_center.ideal_sheaf_condition_flat_comap G.scheme_witness_spec _
    have h_loc_16177 : (Limits.Sigma.map fun i => (ch i).scalar_eq_zero_of_tangent_relation) ≫
        ((Limits.Sigma.desc fun i => (ch i).restrict_basic_open) ≫ G.structure_morphism_1)
        = (open_family_morphism V fun i => (ch i).period_coordinate_locus) ≫ coordinate_condition_comp := by
      rw [← Category.assoc, h_loc_7834.w, Category.assoc, G.comp_eq, Category.assoc, hu]
    refine ⟨relative_scheme_data (∐ fun i => (ch i).base_scheme)
        ((Limits.Sigma.desc fun i => (ch i).restrict_basic_open) ≫ G.structure_morphism_1)
        (Limits.Sigma.map fun i => (ch i).scalar_eq_zero_of_tangent_relation) h_loc_20593 h_loc_16177 (h_loc_23664 _ _ h_loc_4380),
      Limits.Sigma.desc fun i => (ch i).restrict_basic_open, ⟨?_⟩, h_loc_11325, rfl, h_loc_7834⟩
    have hpres : ∀ i, ∃ σ : (ch i).base_scheme ⟶ affine_space k (ULift.{u, 0} (Fin (P.dim + N + 1))),
        IsClosedImmersion σ ∧
        σ ≫ structure_morphism_2 k (ULift.{u, 0} (Fin (P.dim + N + 1))) = (ch i).structure_morphism_1 ∧
        relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin (P.dim + N + 1)))) σ
          (P.unit_value + (N - r) + 1) := fun i => (ch i).presentation N (hN i)
    choose σ h_arg_5644 h_arg_8138 h_arg_3559 using hpres
    have h_loc_17275 : ∀ i, IsClosedImmersion (σ i) := h_arg_5644
    have h_loc_6475 :
        IsClosedImmersion (coproduct_affine_map k (P.dim + N + 1) e (fun i => (ch i).base_scheme) σ) :=
      closed_immersion_affine_family k (P.dim + N + 1) e he (fun i => (ch i).base_scheme) σ
    have h_loc_12625 :
        IsClosedImmersion (coproduct_affine_embedding k (P.dim + N + 1) e (fun i => (ch i).base_scheme) σ) :=
      inferInstance
    refine ⟨P.unit_value + (N - r) + 1 + 1, P.dim + N + 1 + 1,
      coproduct_affine_embedding k (P.dim + N + 1) e (fun i => (ch i).base_scheme) σ, by omega, by omega,
      h_loc_12625, ?_, ?_⟩
    · refine sigma_structure_morphism_compatibility k (P.dim + N + 1) e (fun i => (ch i).base_scheme) σ _ ?_
      intro i
      show Limits.Sigma.ι (fun j => (ch j).base_scheme) i ≫
          ((Limits.Sigma.desc fun j => (ch j).restrict_basic_open) ≫ G.structure_morphism_1) =
          σ i ≫ structure_morphism_2 k (ULift.{u, 0} (Fin (P.dim + N + 1)))
      simp [(ch i).comp_eq, h_arg_8138 i]
    · exact affine_family_embedding_of_injective eval2_smul_of_is_homogeneous k (P.dim + N + 1)
        (P.unit_value + (N - r) + 1) e he (fun i => (ch i).base_scheme) σ h_arg_3559
  · have h_loc_11843 : IsPullback
        (Limits.Sigma.map fun i => (H.emb ∣_ H.base_scheme.basicOpen ((ch i).func)))
        (open_family_morphism V fun i => (ch i).period_coordinate_locus)
        (open_family_morphism H.base_scheme fun i => H.base_scheme.basicOpen ((ch i).func)) H.emb :=
      is_pullback_sigma H.emb
        (fun i => (H.base_scheme.basicOpen ((ch i).func)).toScheme)
        (fun i => ((ch i).period_coordinate_locus).toScheme)
        (fun i => H.emb ∣_ H.base_scheme.basicOpen ((ch i).func))
        (fun i => ((ch i).period_coordinate_locus).ι)
        (fun i => (H.base_scheme.basicOpen ((ch i).func)).ι)
        (fun i => (ch i).coordinate_locus_pullback)
    have h_loc_4832 : Smooth (open_family_morphism H.base_scheme fun i => H.base_scheme.basicOpen ((ch i).func)) :=
      smooth_sigma_desc _ fun i => inferInstance
    have h_finite_54 : LocallyOfFiniteType
        (open_family_morphism H.base_scheme fun i => H.base_scheme.basicOpen ((ch i).func)) :=
      inferInstance
    have h_loc_24302 : Flat (open_family_morphism H.base_scheme fun i => H.base_scheme.basicOpen ((ch i).func)) :=
      flat_sigma_desc _ fun i => inferInstance
    have h_loc_17624 : IsAffine (open_family_scheme H.base_scheme fun i => H.base_scheme.basicOpen ((ch i).func)) :=
      affine_open_family H.base_scheme _ fun i =>
        (isAffineOpen_top H.base_scheme).basicOpen ((ch i).func)
    have h_loc_13106 :
        CompactSpace ↥(open_family_scheme H.base_scheme fun i => H.base_scheme.basicOpen ((ch i).func)) :=
      inferInstance
    have h_loc_5035 : Smooth
        ((open_family_morphism H.base_scheme fun i => H.base_scheme.basicOpen ((ch i).func)) ≫
          H.structure_morphism_1) := inferInstance
    have h_finite_39 : LocallyOfFiniteType
        ((open_family_morphism H.base_scheme fun i => H.base_scheme.basicOpen ((ch i).func)) ≫
          H.structure_morphism_1) := inferInstance
    have h_loc_6675 : QuasiCompact
        ((open_family_morphism H.base_scheme fun i => H.base_scheme.basicOpen ((ch i).func)) ≫
          H.structure_morphism_1) := quasi_compact_of_subsingleton_target ..
    have h_loc_24062 : IsClosedImmersion
        (Limits.Sigma.map fun i => (H.emb ∣_ H.base_scheme.basicOpen ((ch i).func))) :=
      MorphismProperty.of_isPullback (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
        h_loc_11843.flip H.is_closed_immersion_1
    have h_loc_1995 : QuasiCompact H.emb := inferInstance
    have h_loc_7394 : QuasiCompact
        (Limits.Sigma.map fun i => (H.emb ∣_ H.base_scheme.basicOpen ((ch i).func))) :=
      quasi_compact_of_pullback h_loc_11843.flip
    have h_mem_283 :
        (Limits.Sigma.map fun i => (H.emb ∣_ H.base_scheme.basicOpen ((ch i).func))).ker
          = H.emb.ker.comap
            (open_family_morphism H.base_scheme fun i => H.base_scheme.basicOpen ((ch i).func)) :=
      kernel_flat_base_change h_loc_11843.flip
    have h_loc_19916 : is_admissible_center
        (Limits.Sigma.map fun i => (H.emb ∣_ H.base_scheme.basicOpen ((ch i).func))).ker := by
      rw [h_mem_283]
      exact is_admissible_center.ideal_sheaf_condition_flat_comap H.scheme_witness_spec _
    have h_loc_10828 :
        (Limits.Sigma.map fun i => (H.emb ∣_ H.base_scheme.basicOpen ((ch i).func))) ≫
          ((open_family_morphism H.base_scheme fun i => H.base_scheme.basicOpen ((ch i).func)) ≫
            H.structure_morphism_1)
          = (open_family_morphism V fun i => (ch i).period_coordinate_locus) ≫ coordinate_condition_comp := by
      rw [← Category.assoc, h_loc_11843.w, Category.assoc, H.comp_eq]
    refine ⟨relative_scheme_data
        (open_family_scheme H.base_scheme fun i => H.base_scheme.basicOpen ((ch i).func))
        ((open_family_morphism H.base_scheme fun i => H.base_scheme.basicOpen ((ch i).func)) ≫ H.structure_morphism_1)
        (Limits.Sigma.map fun i => (H.emb ∣_ H.base_scheme.basicOpen ((ch i).func)))
        h_loc_19916 h_loc_10828 (h_loc_23664 _ _ h_loc_5035),
      open_family_morphism H.base_scheme (fun i => H.base_scheme.basicOpen ((ch i).func)), ⟨?_⟩, h_loc_4832, rfl,
      h_loc_11843⟩
    have h_loc_24673 : ∀ i, IsClosedImmersion
        (basic_open_to_ambient k Q.dim Q.toAffine ((ch i).func) ≫
          (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) :=
      fun i => inferInstance
    have h_loc_17303 : ∀ i,
        (basic_open_to_ambient k Q.dim Q.toAffine ((ch i).func) ≫
          (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) ≫
            structure_morphism_2 k (ULift.{u, 0} (Fin (Q.dim + 1)))
          = (H.base_scheme.basicOpen ((ch i).func)).ι ≫ H.structure_morphism_1 := by
      intro i
      rw [Category.assoc, reindex_comp_structure_morphism]
      exact affine_chart_relative_dimension k Q.dim Q.toAffine ((ch i).func) H.structure_morphism_1
        Q.scheme_map_identity
    have h_loc_6613 : ∀ i,
        relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin (Q.dim + 1))))
          (basic_open_to_ambient k Q.dim Q.toAffine ((ch i).func) ≫
            (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
          (Q.unit_value + 1) :=
      fun i => affine_space_dimension_bound eval2_smul_of_is_homogeneous k Q.dim Q.unit_value Q.toAffine
        ((ch i).func) Q.homogeneous_smul_eq
    have h_loc_18527 : IsClosedImmersion
        (coproduct_affine_map k (Q.dim + 1) e (fun i => (H.base_scheme.basicOpen ((ch i).func)).toScheme)
          (fun i => basic_open_to_ambient k Q.dim Q.toAffine ((ch i).func) ≫
            (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)) :=
      closed_immersion_affine_family k (Q.dim + 1) e he
        (fun i => (H.base_scheme.basicOpen ((ch i).func)).toScheme)
        (fun i => basic_open_to_ambient k Q.dim Q.toAffine ((ch i).func) ≫
          (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
    have h_loc_7942 : IsClosedImmersion
        (coproduct_affine_embedding k (Q.dim + 1) e (fun i => (H.base_scheme.basicOpen ((ch i).func)).toScheme)
          (fun i => basic_open_to_ambient k Q.dim Q.toAffine ((ch i).func) ≫
            (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)) :=
      inferInstance
    refine ⟨Q.unit_value + 1 + 1, Q.dim + 1 + 1,
      coproduct_affine_embedding k (Q.dim + 1) e (fun i => (H.base_scheme.basicOpen ((ch i).func)).toScheme)
        (fun i => basic_open_to_ambient k Q.dim Q.toAffine ((ch i).func) ≫
          (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom),
      by omega, by omega, h_loc_7942, ?_, ?_⟩
    · refine sigma_structure_morphism_compatibility k (Q.dim + 1) e
        (fun i => (H.base_scheme.basicOpen ((ch i).func)).toScheme)
        (fun i => basic_open_to_ambient k Q.dim Q.toAffine ((ch i).func) ≫
          (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) _ ?_
      intro i
      show Limits.Sigma.ι (fun j => (H.base_scheme.basicOpen ((ch j).func)).toScheme) i ≫
          ((open_family_morphism H.base_scheme fun j => H.base_scheme.basicOpen ((ch j).func)) ≫
            H.structure_morphism_1) =
          (basic_open_to_ambient k Q.dim Q.toAffine ((ch i).func) ≫
            (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) ≫
            structure_morphism_2 k (ULift.{u, 0} (Fin (Q.dim + 1)))
      rw [h_loc_17303 i]
      simp
    · exact affine_family_embedding_of_injective eval2_smul_of_is_homogeneous k (Q.dim + 1) (Q.unit_value + 1) e he
        (fun i => (H.base_scheme.basicOpen ((ch i).func)).toScheme)
        (fun i => basic_open_to_ambient k Q.dim Q.toAffine ((ch i).func) ≫
          (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
        h_loc_6613

theorem smooth_empty_boundary
    (hS : scheme_resolution_condition_1.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (k : Type u) [Field k] [CharZero k]
    (h_loc_23664 : ∀ (A : Scheme.{u}) (q : A ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.Smooth q → ideal_sheaves_over_field q [])
    (Y V : Scheme.{u}) (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k))
    (coordinate_condition_comp : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.LocallyOfFiniteType coordinate_condition_comp] [AlgebraicGeometry.QuasiCompact coordinate_condition_comp]
    (G : AffineTargetData k Y self_adjoint_lie_projection_reindex) (P : AffineCoordinateMap G)
    (H : AffineTargetData k V coordinate_condition_comp) (Q : AffineCoordinateMap H)
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ self_adjoint_lie_projection_reindex = coordinate_condition_comp) :
    ∃ (V'' : Scheme.{u}) (h_arg_5091 : V'' ⟶ Spec (CommRingCat.of k)) (c : V'' ⟶ V),
      AlgebraicGeometry.IsAffine V'' ∧ AlgebraicGeometry.IsReduced V'' ∧
      AlgebraicGeometry.LocallyOfFiniteType h_arg_5091 ∧ AlgebraicGeometry.QuasiCompact h_arg_5091 ∧
      AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ coordinate_condition_comp = h_arg_5091 ∧
      (∃ (G' : AffineTargetData k V'' h_arg_5091) (f : G'.base_scheme ⟶ G.base_scheme),
        Nonempty (AffineCoordinateMap G') ∧
        AlgebraicGeometry.Smooth f ∧ f ≫ G.structure_morphism_1 = G'.structure_morphism_1 ∧
        CategoryTheory.IsPullback G'.emb (c ≫ u) f G.emb) ∧
      (∃ (H' : AffineTargetData k V'' h_arg_5091) (g : H'.base_scheme ⟶ H.base_scheme),
        Nonempty (AffineCoordinateMap H') ∧
        AlgebraicGeometry.Smooth g ∧ g ≫ H.structure_morphism_1 = H'.structure_morphism_1 ∧
        CategoryTheory.IsPullback H'.emb c g H.emb) := by
  classical
  have h_loc_20565 : CompactSpace ↥V := inferInstance
  have hch : ∀ y : ↥V, Nonempty (AffineTargetComparison P H u r y) := fun y =>
    coordinate_scheme_condition hS eval2_smul_of_is_homogeneous k Y V self_adjoint_lie_projection_reindex coordinate_condition_comp G P H u r hu y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y : ↥V => ((((hch y).some.period_coordinate_locus) : V.Opens) : Set ↥V))
    (fun y => ((hch y).some.period_coordinate_locus).isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, (hch x).some.mem_domain⟩)
  have hfin : Fintype { y : ↥V // y ∈ t } := FinsetCoe.fintype t
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i : { y : ↥V // y ∈ t }, ((hch i.1).some).threshold ≤ N :=
    ⟨Finset.univ.sup fun i : { y : ↥V // y ∈ t } => ((hch i.1).some).threshold,
      fun i => Finset.le_sup
        (f := fun i : { y : ↥V // y ∈ t } => ((hch i.1).some).threshold) (Finset.mem_univ i)⟩
  refine scheme_resolution_of_empty_boundary eval2_smul_of_is_homogeneous k h_loc_23664 Y V self_adjoint_lie_projection_reindex coordinate_condition_comp G P H Q u r hu
    { y : ↥V // y ∈ t } (fun i => i.1) (fun i => (hch i.1).some) N hN ?_
  refine TopologicalSpace.Opens.ext ?_
  rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
  refine Set.eq_univ_of_univ_subset fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩

end SchemeGeometry_7

end
