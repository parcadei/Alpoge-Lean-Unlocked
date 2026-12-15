import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.SchemeHypothesis_M88821
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SmoothPushforward_M01475
import R.StageStructureEq_M75610
import R.AffineModelFiniteType_M36604
import R.StageIsClosedEmbedding_M69250
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem dense_of_contains_generic_points {X : Type*} [TopologicalSpace X] [QuasiSober X]
    {V : Set X} (h : ∀ C ∈ irreducibleComponents X, ∀ η : X, IsGenericPoint η C → η ∈ V) :
    Dense V := by
  intro x
  have hirr : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have nonvanishing_on_closed_ball_of_frequently : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  obtain ⟨η, hη⟩ := QuasiSober.sober hirr nonvanishing_on_closed_ball_of_frequently
  have hmem : η ∈ V :=
    h _ (irreducibleComponent_mem_irreducibleComponents x) η hη
  have hx : x ∈ closure ({η} : Set X) := by
    have complex_coordinates : closure ({η} : Set X) = irreducibleComponent x := hη
    rw [complex_coordinates]
    exact mem_irreducibleComponent
  exact closure_mono (Set.singleton_subset_iff.mpr hmem) hx

theorem generic_point_mem_dense_open {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {U : Set X} (hUo : IsOpen U) (pairwise_disjoint_1 : Dense U)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    η ∈ U := by
  obtain ⟨y, h_loc_14410, hyU⟩ := component_inter_dense_nonempty pairwise_disjoint_1 hC
  have hy : y ∈ closure ({η} : Set X) := by
    have complex_coordinates : closure ({η} : Set X) = C := hη
    rw [complex_coordinates]
    exact h_loc_14410
  obtain ⟨z, h_loc_11508, hz⟩ := mem_closure_iff.mp hy U hUo hyU
  rw [Set.mem_singleton_iff] at hz
  exact hz ▸ h_loc_11508

theorem generic_point_image_of_closed_image {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    {f : X → W} (hf : Continuous f) {C : Set X} {η : X} (hη : IsGenericPoint η C)
    (nonvanishing_on_closed_ball_of_frequently : IsClosed (f '' C)) :
    IsGenericPoint (f η) (f '' C) := by
  have complex_coordinates : closure ({η} : Set X) = C := hη
  have h_mem_1449 : η ∈ C := by
    rw [← complex_coordinates]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  show closure ({f η} : Set W) = f '' C
  apply Set.Subset.antisymm
  · exact nonvanishing_on_closed_ball_of_frequently.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ⟨η, h_mem_1449, rfl⟩)
  · have hcont : f '' closure ({η} : Set X) ⊆ closure (f '' ({η} : Set X)) :=
      image_closure_subset_closure_image hf
    rw [Set.image_singleton] at hcont
    rw [← complex_coordinates]
    exact hcont

theorem closed_embedding_component_image {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsClosedEmbedding f) {F : Set (Set W)}
    (hF : ∀ Z ∈ F, Z ∈ irreducibleComponents W) (h_loc_23147 : ⋃₀ F = Set.range f)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    ∃ Z ∈ F, IsGenericPoint (f η) Z := by
  have complex_coordinates : closure ({η} : Set X) = C := hη
  have h_mem_1449 : η ∈ C := by
    rw [← complex_coordinates]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  have hmem : f η ∈ ⋃₀ F := by
    rw [h_loc_23147]
    exact ⟨η, rfl⟩
  obtain ⟨Z, h_loc_12230, int_109⟩ := hmem
  refine ⟨Z, h_loc_12230, ?_⟩
  have h_mem_734 : Z ∈ irreducibleComponents W := hF Z h_loc_12230
  have h_mem_1063 : IsClosed Z := isClosed_of_mem_irreducibleComponents Z h_mem_734
  have h_subset_98 : Z ⊆ Set.range f := by
    intro w hw
    rw [← h_loc_23147]
    exact ⟨Z, h_loc_12230, hw⟩
  have hpre : IsIrreducible (f ⁻¹' Z) :=
    irreducible_preimage_of_embedding_1 hf h_subset_98 h_mem_734.1
  have hsub : C ⊆ f ⁻¹' Z := by
    rw [← complex_coordinates]
    exact (h_mem_1063.preimage hf.continuous).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr int_109)
  have heq : f ⁻¹' Z = C := Set.Subset.antisymm (hC.2 hpre hsub) hsub
  have h_loc_2541 : f '' C = Z := by
    rw [← heq, Set.image_preimage_eq_of_subset h_subset_98]
  have hgen : IsGenericPoint (f η) (f '' C) :=
    generic_point_image_of_closed_image hf.continuous hη (by rw [h_loc_2541]; exact h_mem_1063)
  rwa [h_loc_2541] at hgen

theorem open_embedding_preserves_generic_points {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsOpenEmbedding f)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    ∃ D ∈ irreducibleComponents W, IsGenericPoint (f η) D := by
  have complex_coordinates : closure ({η} : Set X) = C := hη
  have hmax : ∀ E : Set W, IsIrreducible E → closure ({f η} : Set W) ⊆ E →
      E ⊆ closure ({f η} : Set W) := by
    intro E hE hsub
    have h_mem_2359 : f η ∈ E := hsub (subset_closure (Set.mem_singleton_iff.mpr rfl))
    have eva_108 : (E ∩ Set.range f).Nonempty := ⟨f η, h_mem_2359, ⟨η, rfl⟩⟩
    have h_subset_149 : E ⊆ closure (E ∩ Set.range f) :=
      subset_closure_inter_of_isPreirreducible_of_isOpen hE.2 hf.isOpen_range eva_108
    have hpre : IsPreirreducible (f ⁻¹' E) := hE.2.preimage hf
    have h_mem_1370 : η ∈ f ⁻¹' E := h_mem_2359
    have h_irred_27 : IsIrreducible (closure (f ⁻¹' E)) :=
      ⟨⟨η, subset_closure h_mem_1370⟩, hpre.closure⟩
    have h_subset_78 : C ⊆ closure (f ⁻¹' E) := by
      rw [← complex_coordinates]
      exact closure_mono (Set.singleton_subset_iff.mpr h_mem_1370)
    have hlo_120 : closure (f ⁻¹' E) ⊆ C := hC.2 h_irred_27 h_subset_78
    have h1 : E ∩ Set.range f ⊆ f '' C := by
      rintro w ⟨h_le_923, x, rfl⟩
      exact ⟨x, hlo_120 (subset_closure h_le_923), rfl⟩
    have h2 : f '' C ⊆ closure ({f η} : Set W) := by
      have hcont : f '' closure ({η} : Set X) ⊆ closure (f '' ({η} : Set X)) :=
        image_closure_subset_closure_image hf.continuous
      rw [Set.image_singleton] at hcont
      rw [← complex_coordinates]
      exact hcont
    calc E ⊆ closure (E ∩ Set.range f) := h_subset_149
      _ ⊆ closure (f '' C) := closure_mono h1
      _ ⊆ closure (closure ({f η} : Set W)) := closure_mono h2
      _ = closure ({f η} : Set W) := closure_closure
  exact ⟨closure ({f η} : Set W),
    ⟨isIrreducible_singleton.closure, fun E hE hsub => hmax E hE hsub⟩, rfl⟩

theorem affine_embedding_scheme_property {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) :
    AlgebraicGeometry.IsOpenImmersion S.initial_scheme_morphism := by
  have h0 : CategoryTheory.IsIso
      (Limits.coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) :=
    (Limits.coprod.rightUnitor (S.indexed_scheme 0)).isIso_inv
  have hiso : CategoryTheory.IsIso S.initial_scheme_morphism := by
    rw [AffineEmbeddingData.initial_map_eq_inl_comp]
    infer_instance
  infer_instance

private theorem affine_embedding_component_property {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex)
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j)) (n : ℕ) :
    n ≤ S.sum_nat_abs_coeff_le → ∀ (C : Set ↥(S.indexed_scheme n)),
      C ∈ irreducibleComponents ↥(S.indexed_scheme n) → ∀ η : ↥(S.indexed_scheme n),
      IsGenericPoint η C →
      ∃ D ∈ irreducibleComponents ↥(S.indexed_scheme 0),
        IsGenericPoint ((S.transition_morphism_1 n).base η) D := by
  induction n with
  | zero =>
    intro _ C hC η hη
    exact ⟨C, hC, hη⟩
  | succ m ih =>
    intro hn C hC η hη
    have hm : m < S.sum_nat_abs_coeff_le := hn
    obtain ⟨C', hC', h_loc_18392, -⟩ :=
      AffineSchemeModel.successor_irreducible_component_property S.assemble_scheme_data (fun j hj => hN j hj) m hm C hC η hη
    obtain ⟨D, hD, h_arg_8760⟩ := ih (le_of_lt hm) C' hC' ((S.stage_transition m).base η) h_loc_18392
    exact ⟨D, hD, h_arg_8760⟩

theorem scheme_criterion_of_invariance (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) :
    scheme_lifting_condition_1 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _ i hi
  have hY : AlgebraicGeometry.IsNoetherian Y := noetherian_of_quasi_compact_locally_finite_type self_adjoint_lie_projection_reindex
  apply dense_of_contains_generic_points
  intro C hC η hη
  obtain ⟨Z, int_109, h_arg_9802⟩ :=
    closed_embedding_component_image
      (finite_type_scheme_compatibility A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex i)
      (affine_model_finite_type A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex i)
      (finite_type_scheme_invariance A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex i hi).symm hC hη
  have hZc := affine_model_finite_type A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex i int_109
  obtain ⟨D, hD, h_arg_8760⟩ :=
    affine_embedding_component_property (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex)
      (fun j hj =>
        affine_embedding_stage_bound (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) j hj)
      i (le_of_lt hi) Z hZc _ h_arg_9802
  have := affine_embedding_scheme_property (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex)
  obtain ⟨E, hE, h_arg_7284⟩ :=
    open_embedding_preserves_generic_points
      (Scheme.Hom.isOpenEmbedding
        (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).initial_scheme_morphism)
      hD h_arg_8760
  have h_loc_17519 : Dense ((self_adjoint_lie_projection_reindex.smoothLocus : Set ↥Y)) := self_adjoint_lie_projection_reindex.dense_smoothLocus_of_perfectField
  have hmem := generic_point_mem_dense_open
    (U := (self_adjoint_lie_projection_reindex.smoothLocus : Set ↥Y)) (self_adjoint_lie_projection_reindex.smoothLocus).isOpen h_loc_17519 hE h_arg_7284
  rw [Set.mem_preimage, AffineEmbeddingData.stage_morphism_factorization_1]
  exact hmem

end SchemeGeometry_7

end
