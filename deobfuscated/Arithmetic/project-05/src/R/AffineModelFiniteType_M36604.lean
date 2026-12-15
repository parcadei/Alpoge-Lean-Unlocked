import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.SchemeHypothesis_M88821
import R.CompBaseApply_M60657
import R.ReducedAffineComparison_M91866
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StageStructureEq_M75610
import R.StageIsClosedEmbedding_M69250
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem irreducible_subset_union_closed {W : Type*} [TopologicalSpace W] {s a b : Set W}
    (hs : IsIrreducible s) (ha : IsClosed a) (hb : IsClosed b) (h : s ⊆ a ∪ b) :
    s ⊆ a ∨ s ⊆ b :=
  isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 a b ha hb h

private theorem irreducible_subset_finset_sunion {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) (F : Finset (Set W))
    (nonvanishing_on_closed_ball_of_frequently : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ (F : Set (Set W))) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  revert nonvanishing_on_closed_ball_of_frequently hsub
  refine Finset.induction_on F ?_ ?_
  · intro _ h_loc_2927
    obtain ⟨x, hx⟩ := hs.1
    have hx' := h_loc_2927 hx
    simp at hx'
  · intro a G _ ih h_loc_19099 h_loc_2927
    have h_loc_10151 : IsClosed a := h_loc_19099 a (Finset.mem_insert_self a G)
    have h_mem_1715 : ∀ Z ∈ G, IsClosed Z := fun Z int_109 => h_loc_19099 Z (Finset.mem_insert_of_mem int_109)
    have h_loc_21381 : IsClosed (⋃₀ ((G : Finset (Set W)) : Set (Set W))) := by
      rw [Set.sUnion_eq_biUnion]
      exact Set.Finite.isClosed_biUnion G.finite_toSet (fun Z int_109 => h_mem_1715 Z int_109)
    have h_loc_20309 : s ⊆ a ∪ ⋃₀ ((G : Finset (Set W)) : Set (Set W)) := by
      intro y hy
      have hy' := h_loc_2927 hy
      rw [Finset.coe_insert, Set.sUnion_insert] at hy'
      exact hy'
    rcases irreducible_subset_union_closed hs h_loc_10151 h_loc_21381 h_loc_20309 with hh | hh
    · exact ⟨a, Finset.mem_insert_self a G, hh⟩
    · obtain ⟨Z, int_109, h_le_7113⟩ := ih h_mem_1715 hh
      exact ⟨Z, Finset.mem_insert_of_mem int_109, h_le_7113⟩

theorem irreducible_subset_finite_union {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) {F : Set (Set W)} (hF : F.Finite)
    (nonvanishing_on_closed_ball_of_frequently : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ F) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  obtain ⟨Z, int_109, h_ne_zero_1119⟩ :=
    irreducible_subset_finset_sunion hs hF.toFinset
      (fun Z int_109 => nonvanishing_on_closed_ball_of_frequently Z (hF.mem_toFinset.mp int_109))
      (by
        intro y hy
        obtain ⟨Z, h_loc_12230, h_loc_17408⟩ := hsub hy
        refine ⟨Z, ?_, h_loc_17408⟩
        simpa only [Finset.mem_coe, Set.Finite.mem_toFinset] using h_loc_12230)
  exact ⟨Z, hF.mem_toFinset.mp int_109, h_ne_zero_1119⟩

private theorem exists_open_preimage_closed_embedding {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} (hf : Topology.IsClosedEmbedding f) {u : Set X} (hu : IsOpen u) :
    ∃ U : Set Z, IsOpen U ∧ f ⁻¹' U = u :=
  hf.isInducing.isOpen_iff.mp hu

theorem preirreducible_preimage {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (h_mem_236 : t ⊆ Set.range f) (ht : IsPreirreducible t) :
    IsPreirreducible (f ⁻¹' t) := by
  intro u v hu wed_100 finite_family_of_valuation_bound intermediate_field_valuation_condition_holds_3
  obtain ⟨U, hU, h_loc_9715⟩ := exists_open_preimage_closed_embedding hf hu
  obtain ⟨V, hV, h_loc_21031⟩ := exists_open_preimage_closed_embedding hf wed_100
  obtain ⟨x, hxt, hxu⟩ := finite_family_of_valuation_bound
  obtain ⟨y, field_condition_of_dehomogenization_1, hyv⟩ := intermediate_field_valuation_condition_holds_3
  have hxU : f x ∈ U := by
    have hx' : x ∈ f ⁻¹' U := by rw [h_loc_9715]; exact hxu
    exact hx'
  have hyV : f y ∈ V := by
    have hy' : y ∈ f ⁻¹' V := by rw [h_loc_21031]; exact hyv
    exact hy'
  obtain ⟨z, hzt, h_loc_11508, hzV⟩ := ht U V hU hV ⟨f x, hxt, hxU⟩ ⟨f y, field_condition_of_dehomogenization_1, hyV⟩
  obtain ⟨w, rfl⟩ := h_mem_236 hzt
  refine ⟨w, hzt, ?_, ?_⟩
  · have hw : w ∈ f ⁻¹' U := h_loc_11508
    rw [h_loc_9715] at hw
    exact hw
  · have hw : w ∈ f ⁻¹' V := hzV
    rw [h_loc_21031] at hw
    exact hw

theorem irreducible_preimage_of_embedding_1 {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (h_mem_236 : t ⊆ Set.range f) (ht : IsIrreducible t) :
    IsIrreducible (f ⁻¹' t) := by
  refine ⟨?_, preirreducible_preimage hf h_mem_236 ht.2⟩
  obtain ⟨z, hz⟩ := ht.1
  obtain ⟨w, rfl⟩ := h_mem_236 hz
  exact ⟨w, hz⟩

theorem affine_model_finite_type (A : scheme_data_type.{u})
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_subsets i ⊆
      irreducibleComponents ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).indexed_scheme i) := by
  intro C hC
  exact (((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).center_image_subset_support i C).mp hC).1

theorem finite_type_scheme_compatibility (A : scheme_data_type.{u})
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    Topology.IsClosedEmbedding ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base :=
  AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
    ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_ideal_3 i).subschemeι

theorem finite_type_scheme_invariance (A : scheme_data_type.{u})
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ)
    (hi : i < (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).sum_nat_abs_coeff_le) :
    Set.range ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base =
      ⋃₀ ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_subsets i) := by
  have h_loc_20993 : TopologicalSpace.NoetherianSpace
      ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).indexed_scheme i) :=
    AffineSchemeModel.noetherian_space_indexed_scheme ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).assemble_scheme_data A)
      (dual_number_valuation_condition.assembled_scheme_noetherian (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) A) i
      (le_of_lt hi)
  have h1 : Set.range ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base =
      (((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_ideal_3 i).support :
        Set ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).indexed_scheme i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι
      ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_ideal_3 i)
  rw [h1, AffineEmbeddingData.stage_ideal_eq_vanishing_ideal, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    AffineEmbeddingData.closed_locus_coe, AffineEmbeddingData.indexed_locus_eq_union]

theorem compatibility_of_smooth_pushforward (A : scheme_data_type.{u}) (hA : SmoothPushforward A)
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) :
    scheme_stage_condition A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _
  show (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_ideal_sheaf_3
      (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).sum_nat_abs_coeff_le = ⊤
  have htop : (dual_number_valuation_condition.affine_target_construction k Y self_adjoint_lie_projection_reindex (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) A).ideal
      ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).assemble_scheme_data A).sum_nat_abs_coeff_le = ⊤ := by
    have h := hA.final_ideal_eq_top k (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).base_scheme
      (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).structure_morphism_1
      (AlgebraicGeometry.Scheme.Hom.ker (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).emb)
      (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).scheme_witness_spec
      ([] : List (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).base_scheme.IdealSheafData)
      (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).chosen_scheme_property
    rw [MarkedBlowupSequence.terminal_ideal_eq] at h
    exact h
  have hno : ∀ C : Set ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).indexed_scheme
        (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).sum_nat_abs_coeff_le),
      C ∉ irreducibleComponents ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).indexed_scheme
        (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).sum_nat_abs_coeff_le) := by
    intro C hC
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    have h_loc_5155 : IsClosed (⇑(((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).assemble_scheme_data A).stage_morphism
        ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).assemble_scheme_data A).sum_nat_abs_coeff_le).base '' C) :=
      (AffineSchemeModel.stage_is_closed_embedding
        ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).assemble_scheme_data A) _).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨-, h_loc_11950⟩ := dual_number_valuation_condition.assembled_stage_condition (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) A
      ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).assemble_scheme_data A).sum_nat_abs_coeff_le le_rfl C hC ξ hξ h_loc_5155
    rw [htop] at h_loc_11950
    have hei_103 : (0 : ℕ∞) = 1 := (ideal_order_top_1 _).symm.trans h_loc_11950
    simp at hei_103
  have : IsEmpty ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).indexed_scheme
      (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).sum_nat_abs_coeff_le) := by
    constructor
    intro x
    exact hno (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x)
  have hsupp : (((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_ideal_sheaf_3
      (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).sum_nat_abs_coeff_le).support :
      Set ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).hom_congruence_of_trace_nondegenerate
        (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).sum_nat_abs_coeff_le)) = ∅ := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
    exact Set.range_eq_empty _
  exact (Scheme.IdealSheafData.eq_top_iff_support_empty _).mpr hsupp

theorem scheme_invariance_of_compatibility (A : scheme_data_type.{u})
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) :
    scheme_component_condition A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _ i hi j hj C hC h_subset_50
  have hle : i ≤ (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).sum_nat_abs_coeff_le := le_of_lt hi
  have h_loc_20993 : TopologicalSpace.NoetherianSpace
      ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).indexed_scheme i) :=
    AffineSchemeModel.noetherian_space_indexed_scheme ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).assemble_scheme_data A)
      (dual_number_valuation_condition.assembled_scheme_noetherian (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) A) i hle
  have hfemb : Topology.IsClosedEmbedding
      ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base :=
    finite_type_scheme_compatibility A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex i
  have hrange : Set.range ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base =
      ⋃₀ ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_subsets i) :=
    finite_type_scheme_invariance A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex i hi
  have h_subset_20 : (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_subsets i ⊆
      irreducibleComponents ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).indexed_scheme i) :=
    affine_model_finite_type A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex i
  have hfin : ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_subsets i).Finite :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).subset h_subset_20
  have h_loc_18062 : IsIrreducible C := hC.1
  have h_irred_48 :
      IsIrreducible (⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base '' C) :=
    h_loc_18062.image _ hfemb.continuous.continuousOn
  obtain ⟨C₀, h_arg_4090, h_arg_3222⟩ :=
    irreducible_subset_finite_union h_irred_48 hfin
      (fun Z int_109 => isClosed_of_mem_irreducibleComponents _ (h_subset_20 int_109))
      (by rw [← hrange]; exact Set.image_subset_range _ _)
  have h_mem_107 : C₀ ∈ irreducibleComponents
      ↥((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).indexed_scheme i) := h_subset_20 h_arg_4090
  have h_subset_133 :
      C₀ ⊆ Set.range ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base := by
    rw [hrange]
    exact Set.subset_sUnion_of_mem h_arg_4090
  have hpre : IsIrreducible
      (⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base ⁻¹' C₀) :=
    irreducible_preimage_of_embedding_1 hfemb h_subset_133 h_mem_107.1
  have h_subset_78 : C ⊆ ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base ⁻¹' C₀ :=
    fun z hz => h_arg_3222 ⟨z, hz, rfl⟩
  have h_loc_20057 : ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base ⁻¹' C₀ ⊆ C :=
    hC.2 hpre h_subset_78
  have h_loc_2541 : ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base '' C = C₀ := by
    refine Set.Subset.antisymm h_arg_3222 ?_
    intro z hz
    obtain ⟨w, rfl⟩ := h_subset_133 hz
    exact ⟨w, h_loc_20057 hz, rfl⟩
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober h_mem_107.1 (isClosed_of_mem_irreducibleComponents _ h_mem_107)
  have h_mem_739 : ξ ∈ ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base '' C := by
    rw [h_loc_2541]
    exact hξ.mem
  obtain ⟨w, h_loc_23529, hw⟩ := h_mem_739
  have hmem : ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism i).base ξ ∈
      ⇑((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i ≫
        (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism i).base '' C := by
    refine ⟨w, h_loc_23529, ?_⟩
    show ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism i).base
        (((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_structure_map_1 i).base w) =
      ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).stage_morphism i).base ξ
    rw [hw]
  have hx := h_subset_50 hmem
  have h_loc_20170 := AffineSchemeModel.indexed_irreducible_component
    ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).assemble_scheme_data A)
    (dual_number_valuation_condition.assembled_scheme_noetherian (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) A) i hle
    C₀ h_mem_107 ξ hξ
  exact dual_number_valuation_condition.affine_target_boundary_property (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) A i hle
    (((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).boundary_1 i).get ⟨j, hj⟩)
    (List.get_mem ..) _ hx h_loc_20170

end SchemeGeometry_7

end
