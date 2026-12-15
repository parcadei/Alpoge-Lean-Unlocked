import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.FlatModelMap_M64701
import R.ClosedUnionIrreducibleComponents_M46149
import R.MemComponentIffOfGeneralizing_M02424
import R.MarkedTransformPullback_M86067
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StageStructureEq_M37177
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StageMorphismEqSubschemeInclusion_M80076
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry_7

private theorem exists_comap_subscheme_pullback {X X' : Scheme.{u}} (f : X' ⟶ X)
    (I : X.IdealSheafData) :
    ∃ g : (I.comap f).subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = (I.comap f).subschemeι ≫ f ∧
        IsPullback g (I.comap f).subschemeι I.subschemeι f := by
  have exists_det_difference_representation : Scheme.Hom.ker (I.comap f).subschemeι
      = Scheme.Hom.ker (pullback.fst f I.subschemeι) :=
    (Scheme.IdealSheafData.ker_subschemeι _).trans rfl
  obtain ⟨u, h_arg_9966⟩ : ∃ u : (I.comap f).subscheme ⟶ pullback f I.subschemeι,
      u ≫ pullback.fst f I.subschemeι = (I.comap f).subschemeι :=
    ⟨IsClosedImmersion.lift _ _ exists_det_difference_representation.ge, IsClosedImmersion.lift_fac _ _ exists_det_difference_representation.ge⟩
  obtain ⟨v, h_arg_3937⟩ : ∃ v : pullback f I.subschemeι ⟶ (I.comap f).subscheme,
      v ≫ (I.comap f).subschemeι = pullback.fst f I.subschemeι :=
    ⟨IsClosedImmersion.lift _ _ exists_det_difference_representation.le, IsClosedImmersion.lift_fac _ _ exists_det_difference_representation.le⟩
  have huv : u ≫ v = 𝟙 _ := by
    apply (cancel_mono (I.comap f).subschemeι).1
    rw [Category.assoc, h_arg_3937, h_arg_9966, Category.id_comp]
  have hvu : v ≫ u = 𝟙 _ := by
    apply (cancel_mono (pullback.fst f I.subschemeι)).1
    rw [Category.assoc, h_arg_9966, h_arg_3937, Category.id_comp]
  have hw : (I.comap f).subschemeι ≫ f
      = (u ≫ pullback.snd f I.subschemeι) ≫ I.subschemeι := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, h_arg_9966]
  refine ⟨u ≫ pullback.snd f I.subschemeι, hw.symm, ?_⟩
  exact (IsPullback.of_iso_pullback ⟨hw⟩
    (⟨u, v, huv, hvu⟩ : (I.comap f).subscheme ≅ pullback f I.subschemeι) h_arg_9966 rfl).flip

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {h_arg_6751 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType h_arg_6751]

namespace AffineSchemeModel

theorem indexed_scheme_noetherian_1 (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (i : ℕ) (hi : i ≤ S.sum_nat_abs_coeff_le) :
    TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i) := by
  have : AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate i) := S.stage_is_noetherian i hi
  exact S.indexed_scheme_noetherian i inferInstance

theorem reduced_indexed_scheme (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) [AlgebraicGeometry.IsReduced Y]
    (i : ℕ) (hi : i ≤ S.sum_nat_abs_coeff_le) : AlgebraicGeometry.IsReduced (S.indexed_scheme i) :=
  S.indexed_scheme_reduced (fun j hj => S.stage_is_noetherian j hj) i hi

end AffineSchemeModel

namespace FlatModelMap

variable {S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex} {S' : AffineSchemeModel k' Y' h_arg_6751}

theorem reindex_mem_center_iff (F : FlatModelMap S S') (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le)
    (y : ↥(S'.indexed_scheme j)) :
    (S'.stage_morphism j) y ∈ (↑(S'.stage_ideal_sheaf_2 j).support : Set ↥(S'.hom_congruence_of_trace_nondegenerate j)) ↔
      (S.stage_morphism (F.reindex j)) ((F.reindexed_scheme_map j hj.le) y) ∈
        (↑(S.stage_ideal_sheaf_2 (F.reindex j)).support : Set ↥(S.hom_congruence_of_trace_nondegenerate (F.reindex j))) := by
  have hcomp : (S.stage_morphism (F.reindex j)) ((F.reindexed_scheme_map j hj.le) y)
      = (F.matrix_period_point j hj.le) ((S'.stage_morphism j) y) :=
    congrArg (fun f : S'.indexed_scheme j ⟶ S.hom_congruence_of_trace_nondegenerate (F.reindex j) => f y)
      (F.reindexed_stage_naturality j hj.le)
  rw [F.center_eq j hj, SchemeGeometry_7.support_comap_eq_preimage, Set.mem_preimage, hcomp]

theorem reindex_locus_eq_preimage (F : FlatModelMap S S') (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) :
    S'.indexed_scheme_locus j =
      (fun x : ↥(S'.indexed_scheme j) => (F.reindexed_scheme_map j hj.le) x) ⁻¹'
        S.indexed_scheme_locus (F.reindex j) := by
  have := F.flat_reindexed_scheme_map j hj.le
  have h_loc_2541 := F.reindex_mem_center_iff j hj
  have hclosed : IsClosed
      ((fun z : ↥(S.indexed_scheme (F.reindex j)) => (S.stage_morphism (F.reindex j)) z) ⁻¹'
        (↑(S.stage_ideal_sheaf_2 (F.reindex j)).support : Set ↥(S.hom_congruence_of_trace_nondegenerate (F.reindex j)))) := by
    rw [← SchemeGeometry_7.support_comap_eq_preimage]
    exact ((S.stage_ideal_sheaf_2 (F.reindex j)).comap (S.stage_morphism (F.reindex j))).support.2
  refine Set.ext fun x => ?_
  simp only [Set.mem_preimage, S'.indexed_locus_eq_union j, S.indexed_locus_eq_union (F.reindex j), Set.mem_sUnion]
  constructor
  · rintro ⟨C', hC', h_mem_794⟩
    rw [S'.center_image_subset_support] at hC'
    obtain ⟨hirr, hsub⟩ := hC'
    refine ⟨closure ((fun z : ↥(S'.indexed_scheme j) => (F.reindexed_scheme_map j hj.le) z) '' C'), ?_, ?_⟩
    · rw [S.center_image_subset_support]
      refine ⟨SchemeGeometry_7.closure_image_component_of_flat _ hirr, ?_⟩
      rw [Set.image_subset_iff]
      refine closure_minimal ?_ hclosed
      rintro _ ⟨y, hy, rfl⟩
      exact (h_loc_2541 y).1 (hsub ⟨y, hy, rfl⟩)
    · exact subset_closure ⟨x, h_mem_794, rfl⟩
  · rintro ⟨C, hC, hxC⟩
    rw [S.center_image_subset_support] at hC
    obtain ⟨hirr, hsub⟩ := hC
    obtain ⟨C', h_arg_5611, h_mem_794, nonvanishing_on_closed_ball_of_frequently⟩ :=
      (SchemeGeometry_7.mem_component_iff_of_flat (F.reindexed_scheme_map j hj.le) hirr x).1 hxC
    refine ⟨C', ?_, h_mem_794⟩
    rw [S'.center_image_subset_support]
    refine ⟨h_arg_5611, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine (h_loc_2541 y).2 ?_
    have hgy : (F.reindexed_scheme_map j hj.le) y ∈ C := by
      rw [← nonvanishing_on_closed_ball_of_frequently]
      exact subset_closure ⟨y, hy, rfl⟩
    exact hsub ⟨_, hgy, rfl⟩

theorem reindexed_closed_locus_preimage (F : FlatModelMap S S') (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) :
    (↑(S'.tower_closed_locus j) : Set ↥(S'.indexed_scheme j)) =
      (fun x : ↥(S'.indexed_scheme j) => (F.reindexed_scheme_map j hj.le) x) ⁻¹'
        (↑(S.tower_closed_locus (F.reindex j)) : Set ↥(S.indexed_scheme (F.reindex j))) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.indexed_scheme j) :=
    S'.indexed_scheme_noetherian_1 j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme (F.reindex j)) :=
    S.indexed_scheme_noetherian_1 (F.reindex j) (F.norm_submatrix_equiv_le hj.le)
  rw [S'.closed_locus_coe j, S.closed_locus_coe (F.reindex j), F.reindex_locus_eq_preimage j hj]

theorem reindex_stage_ideal (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) :
    S'.stage_ideal_3 j = (S.stage_ideal_3 (F.reindex j)).comap (F.reindexed_scheme_map j hj.le) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.indexed_scheme j) :=
    S'.indexed_scheme_noetherian_1 j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme (F.reindex j)) :=
    S.indexed_scheme_noetherian_1 (F.reindex j) (F.norm_submatrix_equiv_le hj.le)
  have := S'.reduced_indexed_scheme j hj.le
  have := S.reduced_indexed_scheme (F.reindex j) (F.norm_submatrix_equiv_le hj.le)
  have := F.flat_reindexed_scheme_map j hj.le
  have hS : S.stage_subsets (F.reindex j) ⊆
      irreducibleComponents ↥(S.indexed_scheme (F.reindex j)) :=
    fun C hC => ((S.center_image_subset_support (F.reindex j) C).1 hC).1
  have int_109 : (↑(S.tower_closed_locus (F.reindex j)) : Set ↥(S.indexed_scheme (F.reindex j)))
      = ⋃₀ S.stage_subsets (F.reindex j) := by
    rw [S.closed_locus_coe (F.reindex j)]
    exact S.indexed_locus_eq_union (F.reindex j)
  have hZ' : (↑(S'.tower_closed_locus j) : Set ↥(S'.indexed_scheme j))
      = ⇑(F.reindexed_scheme_map j hj.le).base ⁻¹' (⋃₀ S.stage_subsets (F.reindex j)) := by
    have h := F.reindexed_closed_locus_preimage j hj
    rw [S.closed_locus_coe (F.reindex j), S.indexed_locus_eq_union (F.reindex j)] at h
    exact h
  rw [S'.stage_ideal_eq_vanishing_ideal j, S.stage_ideal_eq_vanishing_ideal (F.reindex j)]
  exact (flat_preimage_components (F.reindexed_scheme_map j hj.le)
    (S := S.stage_subsets (F.reindex j)) (Z := S.tower_closed_locus (F.reindex j))
    (Z' := S'.tower_closed_locus j) hS int_109 hZ').symm

theorem reindexed_stage_structure_commutes (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) :
    ∃ g : S'.stage_scheme_1 j ⟶ S.stage_scheme_1 (F.reindex j),
      g ≫ S.stage_structure_map_1 (F.reindex j) = S'.stage_structure_map_1 j ≫ F.reindexed_scheme_map j hj.le ∧
        IsPullback g (S'.stage_structure_map_1 j) (S.stage_structure_map_1 (F.reindex j)) (F.reindexed_scheme_map j hj.le) := by
  have key : ∀ J : (S'.indexed_scheme j).IdealSheafData,
      J = (S.stage_ideal_3 (F.reindex j)).comap (F.reindexed_scheme_map j hj.le) →
      ∃ g : J.subscheme ⟶ (S.stage_ideal_3 (F.reindex j)).subscheme,
        g ≫ (S.stage_ideal_3 (F.reindex j)).subschemeι =
            J.subschemeι ≫ F.reindexed_scheme_map j hj.le ∧
          IsPullback g J.subschemeι (S.stage_ideal_3 (F.reindex j)).subschemeι
            (F.reindexed_scheme_map j hj.le) := by
    rintro J rfl
    exact exists_comap_subscheme_pullback _ _
  exact key (S'.stage_ideal_3 j) (F.reindex_stage_ideal j hj)

def reindexed_stage_morphism (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) :
    S'.stage_scheme_1 j ⟶ S.stage_scheme_1 (F.reindex j) :=
  (F.reindexed_stage_structure_commutes j hj).choose

theorem reindex_stage_square (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) :
    F.reindexed_stage_morphism j hj ≫ S.stage_structure_map_1 (F.reindex j) =
      S'.stage_structure_map_1 j ≫ F.reindexed_scheme_map j hj.le :=
  (F.reindexed_stage_structure_commutes j hj).choose_spec.1

theorem reindex_stage_square_assoc (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) {Z : Scheme.{u}}
    (h : S.indexed_scheme (F.reindex j) ⟶ Z) :
    F.reindexed_stage_morphism j hj ≫ S.stage_structure_map_1 (F.reindex j) ≫ h =
      S'.stage_structure_map_1 j ≫ F.reindexed_scheme_map j hj.le ≫ h := by
  rw [← Category.assoc, F.reindex_stage_square j hj, Category.assoc]

theorem reindex_stage_is_pullback (F : FlatModelMap S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) :
    IsPullback (F.reindexed_stage_morphism j hj) (S'.stage_structure_map_1 j) (S.stage_structure_map_1 (F.reindex j))
      (F.reindexed_scheme_map j hj.le) :=
  (F.reindexed_stage_structure_commutes j hj).choose_spec.2

theorem indexed_open_eq_preimage (F : FlatModelMap S S') (j : ℕ) (hj : j < S'.sum_nat_abs_coeff_le) :
    S'.indexed_open j = (F.reindexed_scheme_map j hj.le) ⁻¹ᵁ (S.indexed_open (F.reindex j)) := by
  refine TopologicalSpace.Opens.ext ?_
  have h1 : (↑(S'.indexed_open j) : Set ↥(S'.indexed_scheme j))
      = (↑(S'.tower_closed_locus j) : Set ↥(S'.indexed_scheme j))ᶜ := S'.tower_open_eq_compl j
  have h2 : (↑((F.reindexed_scheme_map j hj.le) ⁻¹ᵁ (S.indexed_open (F.reindex j)))
        : Set ↥(S'.indexed_scheme j))
      = (fun x : ↥(S'.indexed_scheme j) => (F.reindexed_scheme_map j hj.le) x) ⁻¹'
        (↑(S.indexed_open (F.reindex j)) : Set ↥(S.indexed_scheme (F.reindex j))) := rfl
  rw [h1, h2, S.tower_open_eq_compl (F.reindex j), Set.preimage_compl,
    F.reindexed_closed_locus_preimage j hj]

theorem reindex_stage_lift (F : FlatModelMap S S') (s : ℕ) (hs : s < S.sum_nat_abs_coeff_le)
    (h_ne_146 : ∀ j, j < S'.sum_nat_abs_coeff_le → F.reindex j ≠ s) (P : Scheme.{u})
    (q : P ⟶ S.stage_scheme_1 s) (p : P ⟶ S'.base_scheme)
    (hcomm : q ≫ S.stage_structure_map_1 s ≫ S.stage_morphism s ≫ S.blowup_sequence_1.structure_morphism_to_spec s = p ≫ F.scheme_map) :
    IsEmpty ↥P := by
  have : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme s) :=
    S.indexed_scheme_noetherian_1 s hs.le
  constructor
  intro x
  have h_loc_19875 : (q ≫ S.stage_structure_map_1 s ≫ S.stage_morphism s) ≫ S.blowup_sequence_1.structure_morphism_to_spec s = p ≫ F.scheme_map := by
    simp only [Category.assoc]
    exact hcomm
  have hpb := IsPullback.of_hasPullback (S.blowup_sequence_1.structure_morphism_to_spec s) F.scheme_map
  have hcomap := F.comap_eq_top_of_skipped s hs h_ne_146
    (pullback (S.blowup_sequence_1.structure_morphism_to_spec s) F.scheme_map)
    (pullback.fst (S.blowup_sequence_1.structure_morphism_to_spec s) F.scheme_map)
    (pullback.snd (S.blowup_sequence_1.structure_morphism_to_spec s) F.scheme_map) hpb
  have hwf : hpb.lift _ _ h_loc_19875 ≫ pullback.fst (S.blowup_sequence_1.structure_morphism_to_spec s) F.scheme_map
      = q ≫ S.stage_structure_map_1 s ≫ S.stage_morphism s := hpb.lift_fst _ _ h_loc_19875
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (pullback.fst (S.blowup_sequence_1.structure_morphism_to_spec s) F.scheme_map) ((hpb.lift _ _ h_loc_19875) x)
      = (S.stage_morphism s) ((S.stage_structure_map_1 s) (q x)) :=
    congrArg (fun f : P ⟶ S.hom_congruence_of_trace_nondegenerate s => f x) hwf
  have hfl : (S.stage_structure_map_1 s) (q x) ∈ S.indexed_scheme_locus s := by
    have h1 : (S.stage_structure_map_1 s) (q x) ∈ (↑(S.stage_ideal_3 s).support : Set ↥(S.indexed_scheme s)) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨q x, rfl⟩
    rw [S.stage_ideal_eq_vanishing_ideal s] at h1
    have h2 := (Scheme.IdealSheafData.coe_support_vanishingIdeal (S.tower_closed_locus s)).le h1
    rw [S.closed_locus_coe s] at h2
    exact h2
  have hmem : (S.stage_morphism s) ((S.stage_structure_map_1 s) (q x)) ∈
      (↑(S.stage_ideal_sheaf_2 s).support : Set ↥(S.hom_congruence_of_trace_nondegenerate s)) :=
    S.stage_locus_subset_support s ⟨_, hfl, rfl⟩
  have h_mem_378 : (hpb.lift _ _ h_loc_19875) x ∈ (↑((S.stage_ideal_sheaf_2 s).comap
      (pullback.fst (S.blowup_sequence_1.structure_morphism_to_spec s) F.scheme_map)).support
        : Set ↥(pullback (S.blowup_sequence_1.structure_morphism_to_spec s) F.scheme_map)) := by
    rw [SchemeGeometry_7.support_comap_eq_preimage, Set.mem_preimage, exists_ad_nilpotent_eigenvector_of_row_pairings]
    exact hmem
  rw [hcomap] at h_mem_378
  simp at h_mem_378

end FlatModelMap

end SchemeGeometry_7

end
