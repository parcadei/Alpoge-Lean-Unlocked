import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.CompatibleBlowupStep_M30114
import R.IdealSheafPullbackEqComap_M66304
import R.CoordinateEqAppTop_M08729
import R.EtaleCoordinateChart_M97060
import R.SchemeHypothesis_M88821
import R.MemSupportComapOfMemSupport_M17658
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry_7

structure AffineEmbeddingData (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] : Type (u + 1) where
  exists_nonunit_dvd_of_mem_ker : scheme_data_type.{u}
  dim : ℕ
  emb : Y ⟶ affine_space k (ULift.{u} (Fin dim))
  is_closed_immersion_2 : AlgebraicGeometry.IsClosedImmersion emb
  embedding_kernel_data : is_admissible_center (Scheme.Hom.ker emb)
  emb_comp_eq_reindex : emb ≫ structure_morphism_2 k (ULift.{u} (Fin dim)) = self_adjoint_lie_projection_reindex
  smooth_affine_space : AlgebraicGeometry.Smooth (structure_morphism_2 k (ULift.{u} (Fin dim)))
  coordinate_ideal_condition_2 : ideal_sheaves_over_field (structure_morphism_2 k (ULift.{u} (Fin dim)))
      ([] : List (affine_space k (ULift.{u} (Fin dim))).IdealSheafData)

namespace AffineEmbeddingData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
  (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex)

abbrev base_scheme : Scheme.{u} := affine_space k (ULift.{u} (Fin S.dim))

abbrev structure_morphism_1 : S.base_scheme ⟶ Spec (CommRingCat.of k) :=
  structure_morphism_2 k (ULift.{u} (Fin S.dim))

def initial_embedded_data : MarkedBlowupSequence S.structure_morphism_1 (Scheme.Hom.ker S.emb)
    ([] : List S.base_scheme.IdealSheafData) :=
  haveI := S.smooth_affine_space
  S.exists_nonunit_dvd_of_mem_ker k S.base_scheme S.structure_morphism_1 (Scheme.Hom.ker S.emb) S.embedding_kernel_data []
    S.coordinate_ideal_condition_2

def blowup_sequence_1 : BlowupSequence_1 S.base_scheme := S.initial_embedded_data.toBlowupSequence_1

abbrev sum_nat_abs_coeff_le : ℕ := S.blowup_sequence_1.length

abbrev hom_congruence_of_trace_nondegenerate (i : ℕ) : Scheme.{u} := S.blowup_sequence_1.extend_by_product i

abbrev transition_morphism (i : ℕ) : S.hom_congruence_of_trace_nondegenerate (i + 1) ⟶ S.hom_congruence_of_trace_nondegenerate i := S.blowup_sequence_1.transition_map i

abbrev stage_ideal_sheaf_2 (i : ℕ) : (S.hom_congruence_of_trace_nondegenerate i).IdealSheafData := S.blowup_sequence_1.center i

def stage_ideal_sheaf_3 (i : ℕ) : (S.hom_congruence_of_trace_nondegenerate i).IdealSheafData :=
  Nat.rec (motive := fun j => (S.hom_congruence_of_trace_nondegenerate j).IdealSheafData)
    (Scheme.Hom.ker (S.emb ≫ S.blowup_sequence_1.isoZero.inv))
    (fun j ih => transform_ideal_sheaf (S.transition_morphism j) (S.stage_ideal_sheaf_2 j) ih) i

@[simp] theorem image_ideal_zero :
    S.stage_ideal_sheaf_3 0 = Scheme.Hom.ker (S.emb ≫ S.blowup_sequence_1.isoZero.inv) := rfl

@[simp] theorem stage_ideal_succ (i : ℕ) :
    S.stage_ideal_sheaf_3 (i + 1) =
      transform_ideal_sheaf (S.transition_morphism i) (S.stage_ideal_sheaf_2 i) (S.stage_ideal_sheaf_3 i) := rfl

abbrev indexed_scheme (i : ℕ) : Scheme.{u} := (S.stage_ideal_sheaf_3 i).subscheme

abbrev stage_morphism (i : ℕ) : S.indexed_scheme i ⟶ S.hom_congruence_of_trace_nondegenerate i := (S.stage_ideal_sheaf_3 i).subschemeι

theorem noetherian_space_stage (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate i)] :
    TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i) :=
  noetherian_space_subscheme (S.stage_ideal_sheaf_3 i)

theorem exists_stage_transition (i : ℕ) :
    ∃ f : S.indexed_scheme (i + 1) ⟶ S.indexed_scheme i,
      f ≫ S.stage_morphism i = S.stage_morphism (i + 1) ≫ S.transition_morphism i := by
  have hle : S.stage_ideal_sheaf_3 i ≤ (S.stage_ideal_sheaf_3 (i + 1)).map (S.transition_morphism i) := by
    refine le_trans (Scheme.IdealSheafData.le_map_comap (S.stage_ideal_sheaf_3 i) (S.transition_morphism i)) ?_
    exact Scheme.IdealSheafData.map_mono (S.transition_morphism i)
      (comap_le_transform (S.transition_morphism i) (S.stage_ideal_sheaf_2 i) (S.stage_ideal_sheaf_3 i))
  exact ⟨(S.stage_ideal_sheaf_3 (i + 1)).subschemeMap (S.stage_ideal_sheaf_3 i) (S.transition_morphism i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ hle⟩

def stage_transition (i : ℕ) : S.indexed_scheme (i + 1) ⟶ S.indexed_scheme i := (S.exists_stage_transition i).choose

theorem transition_comp_stage (i : ℕ) :
    S.stage_transition i ≫ S.stage_morphism i = S.stage_morphism (i + 1) ≫ S.transition_morphism i :=
  (S.exists_stage_transition i).choose_spec

def stage_subsets (i : ℕ) : Set (Set ↥(S.indexed_scheme i)) :=
  {C | C ∈ irreducibleComponents ↥(S.indexed_scheme i) ∧
    (S.stage_morphism i).base '' C ⊆ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))}

theorem center_image_subset_support (i : ℕ) (C : Set ↥(S.indexed_scheme i)) :
    C ∈ S.stage_subsets i ↔
      C ∈ irreducibleComponents ↥(S.indexed_scheme i) ∧
        (S.stage_morphism i).base '' C ⊆ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := Iff.rfl

def indexed_scheme_locus (i : ℕ) : Set ↥(S.indexed_scheme i) := ⋃₀ (S.stage_subsets i)

theorem indexed_locus_eq_union (i : ℕ) : S.indexed_scheme_locus i = ⋃₀ (S.stage_subsets i) := rfl

theorem is_closed_stage_locus (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i)] :
    IsClosed (S.indexed_scheme_locus i) := by
  have hfin : (irreducibleComponents ↥(S.indexed_scheme i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : S.stage_subsets i ⊆ irreducibleComponents ↥(S.indexed_scheme i) := fun C hC =>
    ((S.center_image_subset_support i C).mp hC).1
  have h_loc_13710 : (S.stage_subsets i).Finite := Set.Finite.subset hfin hsub
  show IsClosed (⋃₀ (S.stage_subsets i))
  rw [Set.sUnion_eq_biUnion]
  exact Set.Finite.isClosed_biUnion h_loc_13710
    (fun C hC => isClosed_of_mem_irreducibleComponents C (hsub hC))

def tower_closed_locus (i : ℕ) : TopologicalSpace.Closeds ↥(S.indexed_scheme i) :=
  ⟨closure (S.indexed_scheme_locus i), isClosed_closure⟩

theorem closed_locus_coe (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i)] :
    (S.tower_closed_locus i : Set ↥(S.indexed_scheme i)) = S.indexed_scheme_locus i := by
  show closure (S.indexed_scheme_locus i) = S.indexed_scheme_locus i
  exact (S.is_closed_stage_locus i).closure_eq

def stage_ideal_3 (i : ℕ) : (S.indexed_scheme i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (S.tower_closed_locus i)

theorem stage_ideal_eq_vanishing_ideal (i : ℕ) :
    S.stage_ideal_3 i = Scheme.IdealSheafData.vanishingIdeal (S.tower_closed_locus i) := rfl

abbrev stage_scheme_1 (i : ℕ) : Scheme.{u} := (S.stage_ideal_3 i).subscheme

abbrev stage_structure_map_1 (i : ℕ) : S.stage_scheme_1 i ⟶ S.indexed_scheme i := (S.stage_ideal_3 i).subschemeι

def indexed_open (i : ℕ) : (S.indexed_scheme i).Opens := (S.tower_closed_locus i).compl

theorem tower_open_eq_compl (i : ℕ) :
    ((S.indexed_open i : (S.indexed_scheme i).Opens) : Set ↥(S.indexed_scheme i)) =
      (S.tower_closed_locus i : Set ↥(S.indexed_scheme i))ᶜ := rfl

def stage_ideal_sheaf (i : ℕ) : (S.indexed_scheme i).IdealSheafData :=
  (S.stage_ideal_sheaf_2 i).comap (S.stage_morphism i)

theorem stage_ideal_eq_comap_1 (i : ℕ) :
    S.stage_ideal_sheaf i = (S.stage_ideal_sheaf_2 i).comap (S.stage_morphism i) := rfl

def stage_ideal_2 (i : ℕ) : (S.indexed_scheme i).IdealSheafData :=
  Scheme.Hom.ker
    (((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subschemeι ≫ (S.indexed_open i).ι)

theorem stage_ideal_eq_kernel (i : ℕ) :
    S.stage_ideal_2 i =
      Scheme.Hom.ker
        (((S.stage_ideal_sheaf i).comap (S.indexed_open i).ι).subschemeι ≫
          (S.indexed_open i).ι) := rfl

def stage_scheme (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ S.stage_scheme_1 j) i

@[simp] theorem stage_zero_eq_initial : S.stage_scheme 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem stage_scheme_succ (i : ℕ) :
    S.stage_scheme (i + 1) = (S.stage_scheme i ⨿ S.stage_scheme_1 i) := rfl

abbrev stage_scheme_2 (i : ℕ) : Scheme.{u} := S.indexed_scheme i ⨿ S.stage_scheme i

def uniform_bound_of_monic_family (i : ℕ) : S.stage_scheme_2 (i + 1) ⟶ S.stage_scheme_2 i :=
  coprod.desc (S.stage_transition i ≫ coprod.inl)
    (coprod.desc (coprod.inr : S.stage_scheme i ⟶ S.stage_scheme_2 i)
        (S.stage_structure_map_1 i ≫ coprod.inl) :
      S.stage_scheme i ⨿ S.stage_scheme_1 i ⟶ S.stage_scheme_2 i)

theorem coprod_inl_transition (i : ℕ) :
    (coprod.inl : S.indexed_scheme (i + 1) ⟶ S.stage_scheme_2 (i + 1)) ≫ S.uniform_bound_of_monic_family i =
      S.stage_transition i ≫ (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i) := by
  exact coprod.inl_desc _ _

def stage_ideal_sheaf_1 (i : ℕ) : (S.stage_scheme_2 i).IdealSheafData :=
  Scheme.Hom.ker
    ((S.stage_ideal_2 i).subschemeι ≫ (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i))

theorem stage_ideal_eq_kernel_inl (i : ℕ) :
    S.stage_ideal_sheaf_1 i =
      Scheme.Hom.ker
        ((S.stage_ideal_2 i).subschemeι ≫
          (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)) := rfl

private theorem coprod_initial_iso_subscheme {Z W : Scheme.{u}} (I : Z.IdealSheafData)
    (g : W ⟶ Z) (e0 : W ≅ I.subscheme) (he0 : e0.hom ≫ I.subschemeι = g) :
    ∃ e : (I.subscheme ⨿ (⊥_ Scheme.{u})) ≅ W,
      (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫ e.hom ≫ g =
        I.subschemeι := by
  refine ⟨(coprod.rightUnitor I.subscheme).trans e0.symm, ?_⟩
  have hunit : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      (coprod.rightUnitor I.subscheme).hom = 𝟙 I.subscheme := coprod.inl_desc _ _
  have h1 : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      ((coprod.rightUnitor I.subscheme).trans e0.symm).hom = e0.inv := by
    rw [Iso.trans_hom, ← Category.assoc, hunit, Category.id_comp, Iso.symm_hom]
  rw [← Category.assoc, h1, ← he0, ← Category.assoc, e0.inv_hom_id, Category.id_comp]

private theorem iso_kernel_subscheme {W V : Scheme.{u}} (f : W ⟶ V)
    [AlgebraicGeometry.IsClosedImmersion f] :
    ∃ e : W ≅ (Scheme.Hom.ker f).subscheme,
      e.hom ≫ (Scheme.Hom.ker f).subschemeι = f := by
  have h_loc_1987 : AlgebraicGeometry.IsClosedImmersion (Scheme.Hom.ker f).subschemeι := inferInstance
  have hk : Scheme.Hom.ker (Scheme.Hom.ker f).subschemeι = Scheme.Hom.ker f :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hα : AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f
      (le_of_eq hk) ≫ (Scheme.Hom.ker f).subschemeι = f :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hβ : AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι
      (le_of_eq hk.symm) ≫ f = (Scheme.Hom.ker f).subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hm1 : CategoryTheory.Mono f := inferInstance
  have par_101 : CategoryTheory.Mono (Scheme.Hom.ker f).subschemeι := inferInstance
  refine ⟨⟨AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f (le_of_eq hk),
      AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι (le_of_eq hk.symm),
      ?_, ?_⟩, hα⟩
  · rw [← cancel_mono f, Category.assoc, hβ, hα, Category.id_comp]
  · rw [← cancel_mono (Scheme.Hom.ker f).subschemeι, Category.assoc, hα, hβ, Category.id_comp]

theorem initial_inclusion_comp :
    ∃ e : S.stage_scheme_2 0 ≅ Y,
      (coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) ≫ e.hom ≫
          (S.emb ≫ S.blowup_sequence_1.isoZero.inv) = S.stage_morphism 0 := by
  have := S.is_closed_immersion_2
  have hci : AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.blowup_sequence_1.isoZero.inv) :=
    inferInstance
  obtain ⟨e0, he0⟩ := iso_kernel_subscheme (S.emb ≫ S.blowup_sequence_1.isoZero.inv)
  exact coprod_initial_iso_subscheme (Scheme.Hom.ker (S.emb ≫ S.blowup_sequence_1.isoZero.inv))
    (S.emb ≫ S.blowup_sequence_1.isoZero.inv) e0 he0

def initial_scheme_iso : S.stage_scheme_2 0 ≅ Y := S.initial_inclusion_comp.choose

theorem initial_comp_embedding_eq_stage :
    (coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) ≫ S.initial_scheme_iso.hom ≫
        (S.emb ≫ S.blowup_sequence_1.isoZero.inv) = S.stage_morphism 0 :=
  S.initial_inclusion_comp.choose_spec

def scheme_tower_functor : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (S.uniform_bound_of_monic_family i).op)).leftOp

theorem tower_obj_eq_stage (i : ℕ) : S.scheme_tower_functor.obj (Opposite.op i) = S.stage_scheme_2 i := rfl

theorem tower_map_succ_op (i : ℕ) :
    S.scheme_tower_functor.map (homOfLE (Nat.le_succ i)).op = S.uniform_bound_of_monic_family i := by
  show ((Functor.ofSequence fun j => (S.uniform_bound_of_monic_family j).op).map (homOfLE (Nat.le_succ i))).unop
      = S.uniform_bound_of_monic_family i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def ideal_sheaf_resolution_condition : Prop :=
  ∀ i, i < S.sum_nat_abs_coeff_le → ideal_morphism_condition (S.scheme_tower_functor.map (homOfLE (Nat.le_succ i)).op) (S.stage_ideal_sheaf_1 i)

def blowup_sequence (h : S.ideal_sheaf_resolution_condition) : BlowupSequence_1 Y where
  length := S.sum_nat_abs_coeff_le
  tower_1 := S.scheme_tower_functor
  isoZero := S.initial_scheme_iso
  center := S.stage_ideal_sheaf_1
  boundary_lt_eq := h

@[simp] theorem blowup_sequence_length (h : S.ideal_sheaf_resolution_condition) : (S.blowup_sequence h).length = S.sum_nat_abs_coeff_le := rfl

@[simp] theorem blowup_sequence_tower (h : S.ideal_sheaf_resolution_condition) : (S.blowup_sequence h).tower_1 = S.scheme_tower_functor := rfl

theorem blowup_sequence_initial_iso (h : S.ideal_sheaf_resolution_condition) : (S.blowup_sequence h).isoZero = S.initial_scheme_iso := rfl

@[simp] theorem blowup_sequence_center (h : S.ideal_sheaf_resolution_condition) (i : ℕ) :
    (S.blowup_sequence h).center i = S.stage_ideal_sheaf_1 i := rfl

def blowup_sequence_of_resolution (h : S.ideal_sheaf_resolution_condition) : BlowupSequence_1 Y := (S.blowup_sequence h).compatible_blowup_step

end AffineEmbeddingData

def AffineEmbeddingData.affine_base_change_data (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] :
    AffineEmbeddingData k Y self_adjoint_lie_projection_reindex where
  exists_nonunit_dvd_of_mem_ker := A
  dim := (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose
  emb := (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose_spec.choose
  is_closed_immersion_2 := (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose_spec.choose_spec.1
  embedding_kernel_data := (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose_spec.choose_spec.2.1
  emb_comp_eq_reindex := (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose_spec.choose_spec.2.2
  smooth_affine_space := eval2_smul_of_is_homogeneous k ((h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose)
  coordinate_ideal_condition_2 := h_loc_23664 k ((h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose)

def scheme_invariance_condition_1 (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).ideal_sheaf_resolution_condition

def local_scheme_construction (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (h : scheme_invariance_condition_1 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous) : affine_blowup_sequence_family.{u} := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _
  exact (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).blowup_sequence_of_resolution (h k Y self_adjoint_lie_projection_reindex)

end SchemeGeometry_7

end
