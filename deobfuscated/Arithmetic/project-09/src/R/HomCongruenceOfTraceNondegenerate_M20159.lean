import Mathlib
import R.LiftUnique_M92452
import R.CompatibleBlowupStep_M30114
import R.IdealSheafPullbackEqComap_M66304
import R.CoordinateEqAppTop_M08729
import R.SchemeHypothesis_M88821
import R.AffineTargetData_M21731
import R.SmoothPushforward_M01475
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry_7

structure AffineSchemeModel (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] : Type (u + 1) where
  base_scheme : Scheme.{u}
  structure_morphism_1 : base_scheme ⟶ Spec (CommRingCat.of k)
  is_affine : AlgebraicGeometry.IsAffine base_scheme
  smooth_morphism : AlgebraicGeometry.Smooth structure_morphism_1
  locally_of_finite_type : AlgebraicGeometry.LocallyOfFiniteType structure_morphism_1
  quasi_compact_1 : AlgebraicGeometry.QuasiCompact structure_morphism_1
  emb : Y ⟶ base_scheme
  is_closed_immersion_1 : AlgebraicGeometry.IsClosedImmersion emb
  emb_comp_eq_reindex : emb ≫ structure_morphism_1 = self_adjoint_lie_projection_reindex
  blowup_sequence_1 : BlowupSequence_1 base_scheme

namespace AffineSchemeModel

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]

instance is_affine_base_scheme (T : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) :
    AlgebraicGeometry.IsAffine T.base_scheme := T.is_affine

instance smooth_structure_morphism (T : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) :
    AlgebraicGeometry.Smooth T.structure_morphism_1 := T.smooth_morphism

instance locally_of_finite_type_structure (T : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) :
    AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_1 :=
  T.locally_of_finite_type

instance quasi_compact_structure (T : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) :
    AlgebraicGeometry.QuasiCompact T.structure_morphism_1 := T.quasi_compact_1

instance closed_immersion_model_embedding (T : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) :
    AlgebraicGeometry.IsClosedImmersion T.emb := T.is_closed_immersion_1

variable (T : AffineSchemeModel k Y self_adjoint_lie_projection_reindex)

abbrev sum_nat_abs_coeff_le : ℕ := T.blowup_sequence_1.length

abbrev hom_congruence_of_trace_nondegenerate (i : ℕ) : Scheme.{u} := T.blowup_sequence_1.extend_by_product i

abbrev transition_morphism (i : ℕ) : T.hom_congruence_of_trace_nondegenerate (i + 1) ⟶ T.hom_congruence_of_trace_nondegenerate i := T.blowup_sequence_1.transition_map i

abbrev stage_ideal_sheaf_2 (i : ℕ) : (T.hom_congruence_of_trace_nondegenerate i).IdealSheafData := T.blowup_sequence_1.center i

def stage_ideal_sheaf_3 (i : ℕ) : (T.hom_congruence_of_trace_nondegenerate i).IdealSheafData :=
  Nat.rec (motive := fun j => (T.hom_congruence_of_trace_nondegenerate j).IdealSheafData)
    (Scheme.Hom.ker (T.emb ≫ T.blowup_sequence_1.isoZero.inv))
    (fun j ih => transform_ideal_sheaf (T.transition_morphism j) (T.stage_ideal_sheaf_2 j) ih) i

@[simp] theorem image_ideal_zero :
    T.stage_ideal_sheaf_3 0 = Scheme.Hom.ker (T.emb ≫ T.blowup_sequence_1.isoZero.inv) := rfl

@[simp] theorem stage_ideal_succ (i : ℕ) :
    T.stage_ideal_sheaf_3 (i + 1) =
      transform_ideal_sheaf (T.transition_morphism i) (T.stage_ideal_sheaf_2 i) (T.stage_ideal_sheaf_3 i) := rfl

abbrev indexed_scheme (i : ℕ) : Scheme.{u} := (T.stage_ideal_sheaf_3 i).subscheme

abbrev stage_morphism (i : ℕ) : T.indexed_scheme i ⟶ T.hom_congruence_of_trace_nondegenerate i := (T.stage_ideal_sheaf_3 i).subschemeι

theorem comap_stage_ideal_le_succ (i : ℕ) :
    (T.stage_ideal_sheaf_3 i).comap (T.transition_morphism i) ≤ T.stage_ideal_sheaf_3 (i + 1) :=
  comap_le_transform _ _ _

theorem exists_stage_transition (i : ℕ) :
    ∃ f : T.indexed_scheme (i + 1) ⟶ T.indexed_scheme i,
      f ≫ T.stage_morphism i = T.stage_morphism (i + 1) ≫ T.transition_morphism i := by
  have hle : T.stage_ideal_sheaf_3 i ≤ (T.stage_ideal_sheaf_3 (i + 1)).map (T.transition_morphism i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (T.comap_stage_ideal_le_succ i)
  exact ⟨(T.stage_ideal_sheaf_3 (i + 1)).subschemeMap (T.stage_ideal_sheaf_3 i) (T.transition_morphism i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι (T.stage_ideal_sheaf_3 (i + 1)) (T.stage_ideal_sheaf_3 i)
      (T.transition_morphism i) hle⟩

def stage_transition (i : ℕ) : T.indexed_scheme (i + 1) ⟶ T.indexed_scheme i := (T.exists_stage_transition i).choose

theorem transition_comp_stage (i : ℕ) :
    T.stage_transition i ≫ T.stage_morphism i = T.stage_morphism (i + 1) ≫ T.transition_morphism i :=
  (T.exists_stage_transition i).choose_spec

def stage_subsets (i : ℕ) : Set (Set ↥(T.indexed_scheme i)) :=
  {C | C ∈ irreducibleComponents ↥(T.indexed_scheme i) ∧
    (T.stage_morphism i).base '' C ⊆ ((T.stage_ideal_sheaf_2 i).support : Set ↥(T.hom_congruence_of_trace_nondegenerate i))}

theorem center_image_subset_support (i : ℕ) (C : Set ↥(T.indexed_scheme i)) :
    C ∈ T.stage_subsets i ↔
      C ∈ irreducibleComponents ↥(T.indexed_scheme i) ∧
        (T.stage_morphism i).base '' C ⊆ ((T.stage_ideal_sheaf_2 i).support : Set ↥(T.hom_congruence_of_trace_nondegenerate i)) := Iff.rfl

def indexed_scheme_locus (i : ℕ) : Set ↥(T.indexed_scheme i) := ⋃₀ (T.stage_subsets i)

theorem indexed_locus_eq_union (i : ℕ) : T.indexed_scheme_locus i = ⋃₀ (T.stage_subsets i) := rfl

theorem is_closed_stage_locus (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.indexed_scheme i)] :
    IsClosed (T.indexed_scheme_locus i) := by
  have h_le_1228 : (irreducibleComponents ↥(T.indexed_scheme i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : T.stage_subsets i ⊆ irreducibleComponents ↥(T.indexed_scheme i) :=
    fun C hC => ((T.center_image_subset_support i C).mp hC).1
  have hfin : (T.stage_subsets i).Finite := h_le_1228.subset hsub
  rw [T.indexed_locus_eq_union i, Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion fun C hC => isClosed_of_mem_irreducibleComponents _ (hsub hC)

def tower_closed_locus (i : ℕ) : TopologicalSpace.Closeds ↥(T.indexed_scheme i) :=
  ⟨closure (T.indexed_scheme_locus i), isClosed_closure⟩

theorem closed_locus_coe (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.indexed_scheme i)] :
    (T.tower_closed_locus i : Set ↥(T.indexed_scheme i)) = T.indexed_scheme_locus i := by
  show closure (T.indexed_scheme_locus i) = T.indexed_scheme_locus i
  exact (T.is_closed_stage_locus i).closure_eq

def stage_ideal_3 (i : ℕ) : (T.indexed_scheme i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (T.tower_closed_locus i)

theorem stage_ideal_eq_vanishing_ideal (i : ℕ) :
    T.stage_ideal_3 i = Scheme.IdealSheafData.vanishingIdeal (T.tower_closed_locus i) := rfl

abbrev stage_scheme_1 (i : ℕ) : Scheme.{u} := (T.stage_ideal_3 i).subscheme

abbrev stage_structure_map_1 (i : ℕ) : T.stage_scheme_1 i ⟶ T.indexed_scheme i := (T.stage_ideal_3 i).subschemeι

def indexed_open (i : ℕ) : (T.indexed_scheme i).Opens := (T.tower_closed_locus i).compl

theorem tower_open_eq_compl (i : ℕ) :
    ((T.indexed_open i : (T.indexed_scheme i).Opens) : Set ↥(T.indexed_scheme i)) =
      (T.tower_closed_locus i : Set ↥(T.indexed_scheme i))ᶜ := rfl

def stage_ideal_sheaf (i : ℕ) : (T.indexed_scheme i).IdealSheafData :=
  (T.stage_ideal_sheaf_2 i).comap (T.stage_morphism i)

theorem stage_ideal_eq_comap_1 (i : ℕ) :
    T.stage_ideal_sheaf i = (T.stage_ideal_sheaf_2 i).comap (T.stage_morphism i) := rfl

def stage_ideal_2 (i : ℕ) : (T.indexed_scheme i).IdealSheafData :=
  Scheme.Hom.ker
    (((T.stage_ideal_sheaf i).comap (T.indexed_open i).ι).subschemeι ≫ (T.indexed_open i).ι)

theorem stage_ideal_eq_kernel (i : ℕ) :
    T.stage_ideal_2 i =
      Scheme.Hom.ker
        (((T.stage_ideal_sheaf i).comap (T.indexed_open i).ι).subschemeι ≫
          (T.indexed_open i).ι) := rfl

def stage_scheme (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ T.stage_scheme_1 j) i

@[simp] theorem stage_zero_eq_initial : T.stage_scheme 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem stage_scheme_succ (i : ℕ) :
    T.stage_scheme (i + 1) = (T.stage_scheme i ⨿ T.stage_scheme_1 i) := rfl

abbrev stage_scheme_2 (i : ℕ) : Scheme.{u} := T.indexed_scheme i ⨿ T.stage_scheme i

def uniform_bound_of_monic_family (i : ℕ) : T.stage_scheme_2 (i + 1) ⟶ T.stage_scheme_2 i :=
  coprod.desc (T.stage_transition i ≫ coprod.inl)
    (coprod.desc (coprod.inr : T.stage_scheme i ⟶ T.stage_scheme_2 i)
        (T.stage_structure_map_1 i ≫ coprod.inl) :
      T.stage_scheme i ⨿ T.stage_scheme_1 i ⟶ T.stage_scheme_2 i)

theorem coprod_inl_transition (i : ℕ) :
    (coprod.inl : T.indexed_scheme (i + 1) ⟶ T.stage_scheme_2 (i + 1)) ≫ T.uniform_bound_of_monic_family i =
      T.stage_transition i ≫ (coprod.inl : T.indexed_scheme i ⟶ T.stage_scheme_2 i) := by
  exact coprod.inl_desc (T.stage_transition i ≫ (coprod.inl : T.indexed_scheme i ⟶ T.stage_scheme_2 i))
    (coprod.desc (coprod.inr : T.stage_scheme i ⟶ T.stage_scheme_2 i)
      (T.stage_structure_map_1 i ≫ (coprod.inl : T.indexed_scheme i ⟶ T.stage_scheme_2 i)) :
      T.stage_scheme i ⨿ T.stage_scheme_1 i ⟶ T.stage_scheme_2 i)

theorem stage_inclusion_eq_inr (i : ℕ) :
    (coprod.inl : T.stage_scheme i ⟶ T.stage_scheme (i + 1)) ≫
        (coprod.inr : T.stage_scheme (i + 1) ⟶ T.stage_scheme_2 (i + 1)) ≫ T.uniform_bound_of_monic_family i =
      (coprod.inr : T.stage_scheme i ⟶ T.stage_scheme_2 i) := by
  have h : (coprod.inr : T.stage_scheme (i + 1) ⟶ T.stage_scheme_2 (i + 1)) ≫ T.uniform_bound_of_monic_family i =
      (coprod.desc (coprod.inr : T.stage_scheme i ⟶ T.stage_scheme_2 i)
          (T.stage_structure_map_1 i ≫ (coprod.inl : T.indexed_scheme i ⟶ T.stage_scheme_2 i)) :
        T.stage_scheme i ⨿ T.stage_scheme_1 i ⟶ T.stage_scheme_2 i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.stage_scheme (i + 1) ⟶ T.stage_scheme_2 i =>
        (coprod.inl : T.stage_scheme i ⟶ T.stage_scheme (i + 1)) ≫ f) h)
    (coprod.inl_desc (coprod.inr : T.stage_scheme i ⟶ T.stage_scheme_2 i)
      (T.stage_structure_map_1 i ≫ (coprod.inl : T.indexed_scheme i ⟶ T.stage_scheme_2 i)))

theorem stage_map_eq_comp_inl (i : ℕ) :
    (coprod.inr : T.stage_scheme_1 i ⟶ T.stage_scheme (i + 1)) ≫
        (coprod.inr : T.stage_scheme (i + 1) ⟶ T.stage_scheme_2 (i + 1)) ≫ T.uniform_bound_of_monic_family i =
      T.stage_structure_map_1 i ≫ (coprod.inl : T.indexed_scheme i ⟶ T.stage_scheme_2 i) := by
  have h1 : (coprod.inr : T.stage_scheme (i + 1) ⟶ T.stage_scheme_2 (i + 1)) ≫ T.uniform_bound_of_monic_family i =
      (coprod.desc (coprod.inr : T.stage_scheme i ⟶ T.stage_scheme_2 i)
          (T.stage_structure_map_1 i ≫ (coprod.inl : T.indexed_scheme i ⟶ T.stage_scheme_2 i)) :
        T.stage_scheme i ⨿ T.stage_scheme_1 i ⟶ T.stage_scheme_2 i) :=
    coprod.inr_desc _ _
  have h2 : (coprod.inr : T.stage_scheme_1 i ⟶ T.stage_scheme i ⨿ T.stage_scheme_1 i) ≫
      (coprod.desc (coprod.inr : T.stage_scheme i ⟶ T.stage_scheme_2 i)
          (T.stage_structure_map_1 i ≫ (coprod.inl : T.indexed_scheme i ⟶ T.stage_scheme_2 i)) :
        T.stage_scheme i ⨿ T.stage_scheme_1 i ⟶ T.stage_scheme_2 i) =
      T.stage_structure_map_1 i ≫ (coprod.inl : T.indexed_scheme i ⟶ T.stage_scheme_2 i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.stage_scheme (i + 1) ⟶ T.stage_scheme_2 i =>
        (coprod.inr : T.stage_scheme_1 i ⟶ T.stage_scheme (i + 1)) ≫ f) h1)
    h2

def stage_ideal_sheaf_1 (i : ℕ) : (T.stage_scheme_2 i).IdealSheafData :=
  Scheme.Hom.ker
    ((T.stage_ideal_2 i).subschemeι ≫ (coprod.inl : T.indexed_scheme i ⟶ T.stage_scheme_2 i))

theorem stage_ideal_eq_kernel_inl (i : ℕ) :
    T.stage_ideal_sheaf_1 i =
      Scheme.Hom.ker
        ((T.stage_ideal_2 i).subschemeι ≫
          (coprod.inl : T.indexed_scheme i ⟶ T.stage_scheme_2 i)) := rfl

private theorem exists_iso_kernel_subscheme_2 {X Z : Scheme.{u}} (g : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι :=
  ⟨(asIso g.toImage).symm, by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, Scheme.Hom.toImage_imageι]⟩

private theorem exists_coprod_iso_of_left_iso {A B Z : Scheme.{u}}
    (hB : IsInitial B) (u : A ≅ Z) :
    ∃ e : (A ⨿ B) ≅ Z, (coprod.inl : A ⟶ A ⨿ B) ≫ e.hom = u.hom := by
  refine ⟨⟨coprod.desc u.hom (hB.to Z), u.inv ≫ coprod.inl, ?_, ?_⟩, coprod.inl_desc _ _⟩
  · refine coprod.hom_ext ?_ ?_
    · calc (coprod.inl : A ⟶ A ⨿ B) ≫ (coprod.desc u.hom (hB.to Z) ≫ (u.inv ≫ coprod.inl))
          = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) ≫
              (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) := (Category.assoc _ _ _).symm
        _ = u.hom ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) :=
            congrArg (fun t => t ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B))) (coprod.inl_desc _ _)
        _ = (u.hom ≫ u.inv) ≫ (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
        _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
            congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) u.hom_inv_id
        _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
        _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm
    · exact hB.hom_ext _ _
  · calc (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) ≫ coprod.desc u.hom (hB.to Z)
        = u.inv ≫ ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) :=
          Category.assoc _ _ _
      _ = u.inv ≫ u.hom := congrArg (fun t => u.inv ≫ t) (coprod.inl_desc _ _)
      _ = 𝟙 Z := u.inv_hom_id

theorem initial_inclusion_comp :
    ∃ e : T.stage_scheme_2 0 ≅ Y,
      (coprod.inl : T.indexed_scheme 0 ⟶ T.stage_scheme_2 0) ≫ e.hom ≫
          (T.emb ≫ T.blowup_sequence_1.isoZero.inv) = T.stage_morphism 0 := by
  have : AlgebraicGeometry.IsClosedImmersion (T.emb ≫ T.blowup_sequence_1.isoZero.inv) := inferInstance
  obtain ⟨u, hu⟩ := exists_iso_kernel_subscheme_2
    (T.emb ≫ T.blowup_sequence_1.isoZero.inv)
  have hB : IsInitial (T.stage_scheme 0) := initialIsInitial
  obtain ⟨e, he⟩ :=
    exists_coprod_iso_of_left_iso (A := T.indexed_scheme 0) (B := T.stage_scheme 0) (Z := Y) hB u
  refine ⟨e, ?_⟩
  refine Eq.trans ?_ hu
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact congrArg (fun t => t ≫ (T.emb ≫ T.blowup_sequence_1.isoZero.inv)) he

def initial_scheme_iso : T.stage_scheme_2 0 ≅ Y := T.initial_inclusion_comp.choose

theorem initial_comp_embedding_eq_stage :
    (coprod.inl : T.indexed_scheme 0 ⟶ T.stage_scheme_2 0) ≫ T.initial_scheme_iso.hom ≫
        (T.emb ≫ T.blowup_sequence_1.isoZero.inv) = T.stage_morphism 0 :=
  T.initial_inclusion_comp.choose_spec

def scheme_tower_functor : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (T.uniform_bound_of_monic_family i).op)).leftOp

theorem tower_obj_eq_stage (i : ℕ) : T.scheme_tower_functor.obj (Opposite.op i) = T.stage_scheme_2 i := rfl

theorem tower_map_succ_op (i : ℕ) :
    T.scheme_tower_functor.map (homOfLE (Nat.le_succ i)).op = T.uniform_bound_of_monic_family i := by
  show ((Functor.ofSequence (fun j => (T.uniform_bound_of_monic_family j).op)).map
      (homOfLE (Nat.le_succ i))).unop = T.uniform_bound_of_monic_family i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def ideal_sheaf_resolution_condition : Prop :=
  ∀ i, i < T.sum_nat_abs_coeff_le → ideal_morphism_condition (T.scheme_tower_functor.map (homOfLE (Nat.le_succ i)).op) (T.stage_ideal_sheaf_1 i)

def blowup_sequence (h : T.ideal_sheaf_resolution_condition) : BlowupSequence_1 Y where
  length := T.sum_nat_abs_coeff_le
  tower_1 := T.scheme_tower_functor
  isoZero := T.initial_scheme_iso
  center := T.stage_ideal_sheaf_1
  boundary_lt_eq := h

@[simp] theorem blowup_sequence_length (h : T.ideal_sheaf_resolution_condition) : (T.blowup_sequence h).length = T.sum_nat_abs_coeff_le := rfl

@[simp] theorem blowup_sequence_tower (h : T.ideal_sheaf_resolution_condition) : (T.blowup_sequence h).tower_1 = T.scheme_tower_functor := rfl

theorem blowup_sequence_initial_iso (h : T.ideal_sheaf_resolution_condition) : (T.blowup_sequence h).isoZero = T.initial_scheme_iso := rfl

@[simp] theorem blowup_sequence_center (h : T.ideal_sheaf_resolution_condition) (i : ℕ) :
    (T.blowup_sequence h).center i = T.stage_ideal_sheaf_1 i := rfl

def blowup_sequence_of_resolution (h : T.ideal_sheaf_resolution_condition) : BlowupSequence_1 Y := (T.blowup_sequence h).compatible_blowup_step

end AffineSchemeModel

private theorem affine_space_locally_of_finite_type (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.LocallyOfFiniteType (structure_morphism_2 k (ULift.{u} (Fin n))) := by
  unfold structure_morphism_2
  infer_instance

private theorem affine_space_quasi_compact (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.QuasiCompact (structure_morphism_2 k (ULift.{u} (Fin n))) := by
  unfold structure_morphism_2
  infer_instance

namespace AffineEmbeddingData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]

def assemble_scheme_data (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) : AffineSchemeModel k Y self_adjoint_lie_projection_reindex where
  base_scheme := S.base_scheme
  structure_morphism_1 := S.structure_morphism_1
  is_affine := inferInstance
  smooth_morphism := S.smooth_affine_space
  locally_of_finite_type := affine_space_locally_of_finite_type k S.dim
  quasi_compact_1 := affine_space_quasi_compact k S.dim
  emb := S.emb
  is_closed_immersion_1 := S.is_closed_immersion_2
  emb_comp_eq_reindex := S.emb_comp_eq_reindex
  blowup_sequence_1 := S.blowup_sequence_1

theorem assemble_base_scheme (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) :
    S.assemble_scheme_data.base_scheme = S.base_scheme := rfl

theorem assemble_embedding (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) :
    S.assemble_scheme_data.emb = S.emb := rfl

theorem chosen_scheme_tower_eq (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) :
    S.assemble_scheme_data.blowup_sequence_1 = S.blowup_sequence_1 := rfl

theorem assemble_stage_morphism (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) (i : ℕ) :
    S.assemble_scheme_data.hom_congruence_of_trace_nondegenerate i = S.hom_congruence_of_trace_nondegenerate i := rfl

theorem assemble_stage_ideal (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) (i : ℕ) :
    S.assemble_scheme_data.stage_ideal_sheaf_3 i = S.stage_ideal_sheaf_3 i := rfl

theorem assembled_resolution_iff (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) :
    S.assemble_scheme_data.ideal_sheaf_resolution_condition ↔ S.ideal_sheaf_resolution_condition := Iff.rfl

theorem blowup_sequence_of_scheme_data (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) (h : S.ideal_sheaf_resolution_condition) :
    S.assemble_scheme_data.blowup_sequence ((assembled_resolution_iff S).mpr h) = S.blowup_sequence h := rfl

theorem assemble_resolution_map (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) (h : S.ideal_sheaf_resolution_condition) :
    S.assemble_scheme_data.blowup_sequence_of_resolution ((assembled_resolution_iff S).mpr h) = S.blowup_sequence_of_resolution h := by
  show (S.assemble_scheme_data.blowup_sequence ((assembled_resolution_iff S).mpr h)).compatible_blowup_step
      = (S.blowup_sequence h).compatible_blowup_step
  exact congrArg BlowupSequence_1.compatible_blowup_step (blowup_sequence_of_scheme_data S h)

end AffineEmbeddingData

namespace AffineTargetData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]

def assemble_scheme_data (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u}) : AffineSchemeModel k Y self_adjoint_lie_projection_reindex where
  base_scheme := D.base_scheme
  structure_morphism_1 := D.structure_morphism_1
  is_affine := D.is_affine
  smooth_morphism := D.smooth_morphism
  locally_of_finite_type := D.locally_of_finite_type
  quasi_compact_1 := D.quasi_compact_1
  emb := D.emb
  is_closed_immersion_1 := D.is_closed_immersion_1
  emb_comp_eq_reindex := D.comp_eq
  blowup_sequence_1 :=
    (A k D.base_scheme D.structure_morphism_1 (Scheme.Hom.ker D.emb) D.scheme_witness_spec
      ([] : List D.base_scheme.IdealSheafData) D.chosen_scheme_property).toBlowupSequence_1

theorem assemble_base_scheme (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u}) :
    (D.assemble_scheme_data A).base_scheme = D.base_scheme := rfl

theorem assemble_embedding (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u}) :
    (D.assemble_scheme_data A).emb = D.emb := rfl

theorem chosen_scheme_tower_eq (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u}) :
    (D.assemble_scheme_data A).blowup_sequence_1 =
      (A k D.base_scheme D.structure_morphism_1 (Scheme.Hom.ker D.emb) D.scheme_witness_spec
        ([] : List D.base_scheme.IdealSheafData) D.chosen_scheme_property).toBlowupSequence_1 := rfl

end AffineTargetData

def scheme_admissible (A : scheme_data_type.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex),
    (D.assemble_scheme_data A).ideal_sheaf_resolution_condition

def scheme_of_admissible_data (A : scheme_data_type.{u}) (h : scheme_admissible A) : scheme_tower_data.{u} := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _ D
  exact (D.assemble_scheme_data A).blowup_sequence_of_resolution (h k Y self_adjoint_lie_projection_reindex D)

theorem admissible_scheme_finite_type_case (A : scheme_data_type.{u}) (h : scheme_admissible A)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) :
    scheme_of_admissible_data A h k Y self_adjoint_lie_projection_reindex D = (D.assemble_scheme_data A).blowup_sequence_of_resolution (h k Y self_adjoint_lie_projection_reindex D) := rfl

def affine_chart_of_local_conditions (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] :
    AffineTargetData k Y self_adjoint_lie_projection_reindex where
  base_scheme := affine_space k (ULift.{u} (Fin (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose))
  structure_morphism_1 := structure_morphism_2 k (ULift.{u} (Fin (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose))
  emb := (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose_spec.choose
  is_affine := inferInstance
  smooth_morphism := eval2_smul_of_is_homogeneous k ((h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose)
  locally_of_finite_type :=
    affine_space_locally_of_finite_type k ((h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose)
  quasi_compact_1 :=
    affine_space_quasi_compact k ((h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose)
  is_closed_immersion_1 := (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose_spec.choose_spec.1
  scheme_witness_spec := (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose_spec.choose_spec.2.1
  comp_eq := (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose_spec.choose_spec.2.2
  chosen_scheme_property := h_loc_23664 k ((h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose)

theorem affine_model_compatibility (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] :
    (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).assemble_scheme_data A =
      (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).assemble_scheme_data := rfl

def resolution_of_compatibility (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) :
    resolution_data_type.{u} := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _
  exact affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex

theorem scheme_compatibility_of_invariance (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    resolution_of_compatibility h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex = affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex := rfl

theorem admissible_scheme_compatibility_1 (A : scheme_data_type.{u}) (h : scheme_admissible A)
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (hw : scheme_invariance_condition_1 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    scheme_of_admissible_data A h k Y self_adjoint_lie_projection_reindex (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) =
      local_scheme_construction A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous hw k Y self_adjoint_lie_projection_reindex := by
  have hT := affine_model_compatibility A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex
  have key : ∀ (T₁ T₂ : AffineSchemeModel k Y self_adjoint_lie_projection_reindex), T₁ = T₂ →
      ∀ (h₁ : T₁.ideal_sheaf_resolution_condition) (h₂ : T₂.ideal_sheaf_resolution_condition),
        T₁.blowup_sequence_of_resolution h₁ = T₂.blowup_sequence_of_resolution h₂ := by
    rintro T₁ T₂ rfl h₁ h₂
    rfl
  calc scheme_of_admissible_data A h k Y self_adjoint_lie_projection_reindex (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex)
      = ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).assemble_scheme_data A).blowup_sequence_of_resolution
          (h k Y self_adjoint_lie_projection_reindex (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex)) :=
        admissible_scheme_finite_type_case A h k Y self_adjoint_lie_projection_reindex (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex)
    _ = ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).assemble_scheme_data).blowup_sequence_of_resolution
          ((AffineEmbeddingData.assembled_resolution_iff
            (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex)).mpr (hw k Y self_adjoint_lie_projection_reindex)) :=
        key _ _ hT _ _
    _ = (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).blowup_sequence_of_resolution (hw k Y self_adjoint_lie_projection_reindex) :=
        AffineEmbeddingData.assemble_resolution_map (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex)
          (hw k Y self_adjoint_lie_projection_reindex)
    _ = local_scheme_construction A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous hw k Y self_adjoint_lie_projection_reindex := rfl

end SchemeGeometry_7

end
