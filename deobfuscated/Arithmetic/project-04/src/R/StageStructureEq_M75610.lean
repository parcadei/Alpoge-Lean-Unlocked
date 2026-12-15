import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.SchemeResolutionProperty_M25534
import R.IsIsoRestrictComp_M89938
import R.IsNoetherianOfIdealMorphism_M73586
import R.CompatibleBlowupStep_M30114
import R.TransitionIsBlowup_M98547
import R.EtaleCoordinateChart_M97060
import R.ComapVanishingIdeal_M89764
import R.SchemeHypothesis_M88821
import R.RightInjectionRangeEqualsLeftComplemen_M83389
import R.MemSupportComapOfMemSupport_M17658
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.ResolutionIffForallReduced_M57058
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry_7

namespace AffineEmbeddingData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
  (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex)

def stage_structure_morphism (i : ℕ) : S.hom_congruence_of_trace_nondegenerate i ⟶ Spec (CommRingCat.of k) :=
  S.blowup_sequence_1.structure_morphism_to_spec i ≫ S.structure_morphism_1

@[simp] theorem stage_structure_eq (i : ℕ) :
    S.stage_structure_morphism i = S.blowup_sequence_1.structure_morphism_to_spec i ≫ S.structure_morphism_1 := rfl

def boundary_1 (i : ℕ) : List (S.hom_congruence_of_trace_nondegenerate i).IdealSheafData := S.initial_embedded_data.boundary i

theorem boundary_eq_initial_boundary (i : ℕ) : S.boundary_1 i = S.initial_embedded_data.boundary i := rfl

def transition_morphism_1 (i : ℕ) : S.indexed_scheme i ⟶ S.indexed_scheme 0 :=
  Nat.rec (motive := fun j => S.indexed_scheme j ⟶ S.indexed_scheme 0) (𝟙 _)
    (fun j ih => S.stage_transition j ≫ ih) i

@[simp] theorem transition_zero : S.transition_morphism_1 0 = 𝟙 (S.indexed_scheme 0) := rfl

@[simp] theorem transition_succ (i : ℕ) :
    S.transition_morphism_1 (i + 1) = S.stage_transition i ≫ S.transition_morphism_1 i := rfl

def initial_scheme_morphism : S.indexed_scheme 0 ⟶ Y :=
  (coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) ≫ S.initial_scheme_iso.hom

theorem initial_map_eq_inl_comp :
    S.initial_scheme_morphism = (coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) ≫ S.initial_scheme_iso.hom := rfl

theorem initial_stage_structure_comp : S.initial_scheme_morphism ≫ self_adjoint_lie_projection_reindex = S.stage_morphism 0 ≫ S.stage_structure_morphism 0 := by
  have h_loc_6245 : S.emb ≫ S.structure_morphism_1 = self_adjoint_lie_projection_reindex := S.emb_comp_eq_reindex
  have hz : S.blowup_sequence_1.structure_morphism_to_spec 0 = S.blowup_sequence_1.isoZero.hom :=
    BlowupSequence_1.structure_morphism_zero S.blowup_sequence_1
  have hspec := S.initial_comp_embedding_eq_stage
  calc S.initial_scheme_morphism ≫ self_adjoint_lie_projection_reindex
      = (coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) ≫ S.initial_scheme_iso.hom ≫ self_adjoint_lie_projection_reindex := by
        rw [initial_map_eq_inl_comp, Category.assoc]
    _ = ((coprod.inl : S.indexed_scheme 0 ⟶ S.stage_scheme_2 0) ≫ S.initial_scheme_iso.hom ≫
          (S.emb ≫ S.blowup_sequence_1.isoZero.inv)) ≫
          (S.blowup_sequence_1.isoZero.hom ≫ S.structure_morphism_1) := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, h_loc_6245]
    _ = S.stage_morphism 0 ≫ S.stage_structure_morphism 0 := by
        rw [hspec, stage_structure_eq, hz]

def stage_morphism_1 (i : ℕ) : S.stage_scheme_1 i ⟶ Y :=
  S.stage_structure_map_1 i ≫ S.transition_morphism_1 i ≫ S.initial_scheme_morphism

theorem stage_morphism_factorization_1 (i : ℕ) :
    S.stage_morphism_1 i = S.stage_structure_map_1 i ≫ S.transition_morphism_1 i ≫ S.initial_scheme_morphism := rfl

def scheme_resolution_criterion : Prop := S.stage_ideal_sheaf_3 S.sum_nat_abs_coeff_le = ⊤

def local_resolution_property : Prop :=
  ∀ i, i < S.sum_nat_abs_coeff_le →
    AlgebraicGeometry.Smooth (S.stage_structure_map_1 i ≫ S.stage_morphism i ≫ S.stage_structure_morphism i)

def ideal_resolution_property : Prop :=
  ∀ i, i < S.sum_nat_abs_coeff_le →
    Dense ((S.stage_morphism_1 i).base ⁻¹' (self_adjoint_lie_projection_reindex.smoothLocus : Set ↥Y))

def resolution_compatibility_1 (h : S.ideal_sheaf_resolution_condition) : Prop :=
  (S.blowup_sequence h).blowup_over_subset ((nonsmooth_locus self_adjoint_lie_projection_reindex : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def global_resolution_property : Prop :=
  ∀ i, i < S.sum_nat_abs_coeff_le →
    ∃ (T : (S.stage_ideal_sheaf_2 i).subscheme.Opens),
      IsClosed ((T : Set ↥((S.stage_ideal_sheaf_2 i).subscheme))) ∧
      ∃ e : S.stage_scheme_1 i ≅ T.toScheme,
        e.hom ≫ T.ι ≫ (S.stage_ideal_sheaf_2 i).subschemeι = S.stage_structure_map_1 i ≫ S.stage_morphism i

def scheme_selection_property : Prop :=
  ∀ i, i < S.sum_nat_abs_coeff_le → ∀ (j : ℕ) (hj : j < (S.boundary_1 i).length),
    ∀ C ∈ irreducibleComponents ↥(S.stage_scheme_1 i),
      ¬ ((S.stage_structure_map_1 i ≫ S.stage_morphism i).base '' C ⊆
        ((((S.boundary_1 i).get ⟨j, hj⟩).support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i)) :
          Set ↥(S.hom_congruence_of_trace_nondegenerate i)))

def scheme_transition_condition : Prop :=
  ∀ i, i < S.sum_nat_abs_coeff_le →
    (S.stage_morphism_1 i).base ⁻¹' ((nonsmooth_locus self_adjoint_lie_projection_reindex : TopologicalSpace.Closeds ↥Y) : Set ↥Y) =
      (S.stage_structure_map_1 i ≫ S.stage_morphism i).base ⁻¹'
        (⋃ D ∈ S.boundary_1 i,
          ((D.support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i)) : Set ↥(S.hom_congruence_of_trace_nondegenerate i)))

def scheme_tower_condition_2 : Prop :=
  ∀ i, i < S.sum_nat_abs_coeff_le → boundary_resolution_condition (S.stage_structure_morphism i) (S.stage_ideal_sheaf_2 i) (S.boundary_1 i)

def scheme_specialization_property : Prop :=
  ∀ i, i ≤ S.sum_nat_abs_coeff_le → AlgebraicGeometry.Smooth (S.stage_structure_morphism i)

def scheme_center_condition_2 : Prop :=
  ∀ i, i ≤ S.sum_nat_abs_coeff_le → ideal_sheaves_over_field (S.stage_structure_morphism i) (S.boundary_1 i)

theorem structure_map_transition (h : S.ideal_sheaf_resolution_condition) (j : ℕ) :
    (coprod.inl : S.indexed_scheme j ⟶ S.stage_scheme_2 j) ≫ (S.blowup_sequence h).structure_morphism_to_spec j =
      S.transition_morphism_1 j ≫ S.initial_scheme_morphism := by
  induction j with
  | zero =>
    have h0 : (S.blowup_sequence h).structure_morphism_to_spec 0 = S.initial_scheme_iso.hom :=
      BlowupSequence_1.structure_morphism_zero (S.blowup_sequence h)
    rw [h0, S.transition_zero, Category.id_comp, S.initial_map_eq_inl_comp]
  | succ j ih =>
    have h_loc_3218 : (S.blowup_sequence h).exists_prime_le_of_derivative_det_not_mem (Nat.le_succ j) = S.uniform_bound_of_monic_family j := by
      rw [BlowupSequence_1.descend_eq_tower_map]
      exact S.tower_map_succ_op j
    have hd := (S.blowup_sequence h).transition_comp_structure_morphism (Nat.le_succ j)
    rw [h_loc_3218] at hd
    have e1 : (coprod.inl : S.indexed_scheme (j + 1) ⟶ S.stage_scheme_2 (j + 1)) ≫
          (S.blowup_sequence h).structure_morphism_to_spec (j + 1)
        = ((coprod.inl : S.indexed_scheme (j + 1) ⟶ S.stage_scheme_2 (j + 1)) ≫ S.uniform_bound_of_monic_family j)
            ≫ (S.blowup_sequence h).structure_morphism_to_spec j :=
      ((Category.assoc (coprod.inl : S.indexed_scheme (j + 1) ⟶ S.stage_scheme_2 (j + 1))
            (S.uniform_bound_of_monic_family j) ((S.blowup_sequence h).structure_morphism_to_spec j)).trans
        (congrArg (fun f : S.stage_scheme_2 (j + 1) ⟶ Y =>
          (coprod.inl : S.indexed_scheme (j + 1) ⟶ S.stage_scheme_2 (j + 1)) ≫ f) hd)).symm
    have e2 : ((coprod.inl : S.indexed_scheme (j + 1) ⟶ S.stage_scheme_2 (j + 1)) ≫ S.uniform_bound_of_monic_family j)
            ≫ (S.blowup_sequence h).structure_morphism_to_spec j
        = (S.stage_transition j ≫ (coprod.inl : S.indexed_scheme j ⟶ S.stage_scheme_2 j))
            ≫ (S.blowup_sequence h).structure_morphism_to_spec j :=
      congrArg (fun g : S.indexed_scheme (j + 1) ⟶ S.stage_scheme_2 j =>
        g ≫ (S.blowup_sequence h).structure_morphism_to_spec j) (S.coprod_inl_transition j)
    have spe_100 : (S.stage_transition j ≫ (coprod.inl : S.indexed_scheme j ⟶ S.stage_scheme_2 j))
                 ≫ (S.blowup_sequence h).structure_morphism_to_spec j
        = S.stage_transition j ≫ ((coprod.inl : S.indexed_scheme j ⟶ S.stage_scheme_2 j)
            ≫ (S.blowup_sequence h).structure_morphism_to_spec j) :=
      Category.assoc _ _ _
    have finite_prime_condition_of_max_valuation_diff : S.stage_transition j ≫ ((coprod.inl : S.indexed_scheme j ⟶ S.stage_scheme_2 j)
                 ≫ (S.blowup_sequence h).structure_morphism_to_spec j)
        = S.stage_transition j ≫ (S.transition_morphism_1 j ≫ S.initial_scheme_morphism) :=
      congrArg (fun g : S.indexed_scheme j ⟶ Y => S.stage_transition j ≫ g) ih
    have integral_polynomial_hypothesis_of_aux_conditions : S.stage_transition j ≫ (S.transition_morphism_1 j ≫ S.initial_scheme_morphism)
        = S.transition_morphism_1 (j + 1) ≫ S.initial_scheme_morphism := by
      rw [S.transition_succ j, Category.assoc]
    exact e1.trans (e2.trans (spe_100.trans (finite_prime_condition_of_max_valuation_diff.trans integral_polynomial_hypothesis_of_aux_conditions)))

end AffineEmbeddingData

def scheme_stage_condition (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).scheme_resolution_criterion

def scheme_invariance_condition (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).local_resolution_property

def scheme_lifting_condition_1 (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).ideal_resolution_property

def scheme_selection_condition (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (h_arg_9915 : scheme_invariance_condition_1 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).resolution_compatibility_1 (h_arg_9915 k Y self_adjoint_lie_projection_reindex)

def scheme_invariance_criterion (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).global_resolution_property

def scheme_component_condition (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).scheme_selection_property

def scheme_locus_criterion (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).scheme_transition_condition

def scheme_invariance_condition_2 (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).scheme_tower_condition_2

def scheme_reduction_condition (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).scheme_specialization_property

def scheme_comparison_condition_1 (A : scheme_data_type.{u}) (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).scheme_center_condition_2

private theorem smooth_from_initial {Z : Scheme.{u}} (f : (⊥_ Scheme.{u}) ⟶ Z) :
    AlgebraicGeometry.Smooth f := by
  have hf : f = initial.to Z := initial.hom_ext _ _
  rw [hf]
  infer_instance

private theorem base_preimage_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (W : Set ↥C) :
    (f ≫ g).base ⁻¹' W = f.base ⁻¹' (g.base ⁻¹' W) := by
  ext x
  simp

private theorem dense_of_is_empty {α : Type u} [TopologicalSpace α] [IsEmpty α]
    (T : Set α) : Dense T := fun x => isEmptyElim x

private theorem ideal_condition_of_is_empty {X : Scheme.{u}} (hX : IsEmpty ↥X)
    (D : X.IdealSheafData) : ideal_sheaf_condition_2 D := fun x => (hX.false x).elim

private theorem smooth_of_eq {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth f := by
  rw [h]
  exact hg

private theorem dense_preimage_of_factor {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g) (W : Set ↥Z)
    (hg : Dense (g.base ⁻¹' W)) : Dense (f.base ⁻¹' W) := by
  rw [h]
  exact hg

private theorem preimage_ideal_condition_of_factor {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (W : TopologicalSpace.Closeds ↥Z) (hg : ideal_sheaf_condition_2 (preimage_ideal_sheaf g W)) :
    ideal_sheaf_condition_2 (preimage_ideal_sheaf f W) := by
  rw [h]
  exact hg

private theorem dense_of_coprod_inclusions {A B : Scheme.{u}} (T : Set ↥(A ⨿ B))
    (hA : Dense ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' T))
    (hB : Dense ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' T)) : Dense T := by
  rw [dense_iff_inter_open]
  intro U hU eva_108
  obtain ⟨z, hz⟩ := eva_108
  by_cases h_le_1280 : z ∈ Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base
  · obtain ⟨a, ha⟩ := h_le_1280
    have hopen : IsOpen ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨a, ?_⟩
      rw [Set.mem_preimage, ha]
      exact hz
    obtain ⟨x, hxU, h_loc_6446⟩ := (dense_iff_inter_open.mp hA) _ hopen hne2
    exact ⟨(coprod.inl : A ⟶ A ⨿ B).base x, hxU, h_loc_6446⟩
  · have hzr : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [right_injection_range_equals_left_complement]
      exact h_le_1280
    obtain ⟨b, hb⟩ := hzr
    have hopen : IsOpen ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨b, ?_⟩
      rw [Set.mem_preimage, hb]
      exact hz
    obtain ⟨x, hxU, h_loc_6446⟩ := (dense_iff_inter_open.mp hB) _ hopen hne2
    exact ⟨(coprod.inr : B ⟶ A ⨿ B).base x, hxU, h_loc_6446⟩

private theorem dense_preimage_of_coprod {A B Z : Scheme.{u}} (g : A ⨿ B ⟶ Z) (W : Set ↥Z)
    (hA : Dense (((coprod.inl : A ⟶ A ⨿ B) ≫ g).base ⁻¹' W))
    (hB : Dense (((coprod.inr : B ⟶ A ⨿ B) ≫ g).base ⁻¹' W)) :
    Dense (g.base ⁻¹' W) := by
  refine dense_of_coprod_inclusions _ ?_ ?_
  · rwa [base_preimage_comp] at hA
  · rwa [base_preimage_comp] at hB

private theorem dense_preimage_coprod_desc {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : Set ↥Z) (ha : Dense (a.base ⁻¹' W)) (hb : Dense (b.base ⁻¹' W)) :
    Dense ((coprod.desc a b).base ⁻¹' W) := by
  refine dense_preimage_of_coprod (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem preimage_ideal_condition_coprod_desc {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z)
    (ha : ideal_sheaf_condition_2 (preimage_ideal_sheaf a W)) (hb : ideal_sheaf_condition_2 (preimage_ideal_sheaf b W)) :
    ideal_sheaf_condition_2 (preimage_ideal_sheaf (coprod.desc a b) W) := by
  refine ideal_sheaf_condition_2.preimage_ideal_condition_of_coprod (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem smooth_of_coprod_restrictions {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (hA : IsEmpty ↥A)
    (hP : AlgebraicGeometry.Smooth ((coprod.inr : P ⟶ A ⨿ P) ≫ g)) :
    AlgebraicGeometry.Smooth g := by
  have hdesc : coprod.desc ((coprod.inl : A ⟶ A ⨿ P) ≫ g)
      ((coprod.inr : P ⟶ A ⨿ P) ≫ g) = g :=
    coprod.hom_ext (by rw [coprod.inl_desc]) (by rw [coprod.inr_desc])
  have hA' : AlgebraicGeometry.Smooth ((coprod.inl : A ⟶ A ⨿ P) ≫ g) := by
    have := hA
    exact smooth_of_empty _
  exact smooth_of_eq hdesc.symm (smooth_coprod_desc _ _ hA' hP)

private theorem dense_preimage_of_coprod_restrictions {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (W : Set ↥Z)
    (hA : IsEmpty ↥A)
    (hP : Dense (((coprod.inr : P ⟶ A ⨿ P) ≫ g).base ⁻¹' W)) : Dense (g.base ⁻¹' W) := by
  have := hA
  exact dense_preimage_of_coprod g W (dense_of_is_empty _) hP

private theorem preimage_ideal_condition_of_coprod_1 {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z) (hA : IsEmpty ↥A)
    (hP : ideal_sheaf_condition_2 (preimage_ideal_sheaf ((coprod.inr : P ⟶ A ⨿ P) ≫ g) W)) :
    ideal_sheaf_condition_2 (preimage_ideal_sheaf g W) :=
  ideal_sheaf_condition_2.preimage_ideal_condition_of_coprod g W (ideal_condition_of_is_empty hA _) hP

private theorem smooth_eq_to_hom_comp {X₁ X₂ Z W : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (p : Z ⟶ W) (hg : AlgebraicGeometry.Smooth (g ≫ p)) :
    AlgebraicGeometry.Smooth ((eqToHom e ≫ g) ≫ p) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem proper_eq_to_hom_comp {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (hg : AlgebraicGeometry.IsProper g) : AlgebraicGeometry.IsProper (eqToHom e ≫ g) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem dense_preimage_eq_to_hom_comp {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (W : Set ↥Z) (hg : Dense (g.base ⁻¹' W)) : Dense ((eqToHom e ≫ g).base ⁻¹' W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem preimage_ideal_condition_eq_to_hom {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂)
    (g : X₂ ⟶ Z) (W : TopologicalSpace.Closeds ↥Z) (hg : ideal_sheaf_condition_2 (preimage_ideal_sheaf g W)) :
    ideal_sheaf_condition_2 (preimage_ideal_sheaf (eqToHom e ≫ g) W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem irreducible_component_of_retraction {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    {C : Set β} (hC : C ∈ irreducibleComponents β) :
    g '' C ∈ irreducibleComponents α := by
  obtain ⟨hirr, hmax⟩ := hC
  refine ⟨hirr.image g hg.continuousOn, ?_⟩
  intro b hb hsub
  have hb' : IsIrreducible (f '' b) := hb.image f hf.continuousOn
  have h_subset_78 : C ⊆ f '' b := by
    intro y hy
    exact ⟨g y, hsub ⟨y, hy, rfl⟩, hfg y⟩
  have h_loc_2442 := hmax hb' h_subset_78
  intro x hx
  exact ⟨f x, h_loc_2442 ⟨x, hx, rfl⟩, hgf x⟩

private theorem boundary_support_condition {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ((L.prod.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ⋃ D ∈ L, ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  induction L with
  | nil =>
      rw [nil_prod_eq_top]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_top]
  | cons D E ih =>
      rw [ideal_prod_cons]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_mul, ih]

private theorem support_comap_eq_preimage_2 {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) :
    (((I.comap f).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = f.base ⁻¹' ((I.support : TopologicalSpace.Closeds ↥Z) : Set ↥Z) := by
  simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]

private theorem tower_structure_map_proper (h_loc_6127 : blowup_compatibility.{u}) {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] (s : BlowupSequence_1 X) :
    ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsProper (s.structure_morphism_to_spec i) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [BlowupSequence_1.structure_morphism_zero s]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < s.length := hn
      have : AlgebraicGeometry.IsNoetherian (s.extend_by_product n) :=
        noetherian_extend_by_product s n (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.structure_morphism_to_spec n) := ih (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.transition_map n) :=
        h_loc_6127 _ _ _ _ (s.transition_is_blowup n hlt)
      have h1 : s.transition_map n ≫ s.structure_morphism_to_spec n = s.structure_morphism_to_spec (n + 1) := by
        rw [BlowupSequence_1.transition_map_eq_descend]
        exact s.transition_comp_structure_morphism (Nat.le_succ n)
      rw [← h1]
      infer_instance

private theorem affine_embedding_transitions {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) :
    ∀ i : ℕ, S.transition_morphism_1 i ≫ S.stage_morphism 0 ≫ S.stage_structure_morphism 0 = S.stage_morphism i ≫ S.stage_structure_morphism i := by
  intro i
  induction i with
  | zero => rw [S.transition_zero, Category.id_comp]
  | succ j ih =>
      have h2 : S.transition_morphism j ≫ S.blowup_sequence_1.structure_morphism_to_spec j = S.blowup_sequence_1.structure_morphism_to_spec (j + 1) := by
        rw [show S.transition_morphism j = S.blowup_sequence_1.transition_map j from rfl, BlowupSequence_1.transition_map_eq_descend]
        exact S.blowup_sequence_1.transition_comp_structure_morphism (Nat.le_succ j)
      have h1 : S.transition_morphism j ≫ S.stage_structure_morphism j = S.stage_structure_morphism (j + 1) := by
        rw [S.stage_structure_eq j, S.stage_structure_eq (j + 1), ← Category.assoc, h2]
      calc S.transition_morphism_1 (j + 1) ≫ S.stage_morphism 0 ≫ S.stage_structure_morphism 0
          = S.stage_transition j ≫ (S.transition_morphism_1 j ≫ S.stage_morphism 0 ≫ S.stage_structure_morphism 0) := by
            rw [S.transition_succ j, Category.assoc]
        _ = S.stage_transition j ≫ S.stage_morphism j ≫ S.stage_structure_morphism j := by rw [ih]
        _ = (S.stage_transition j ≫ S.stage_morphism j) ≫ S.stage_structure_morphism j := by rw [Category.assoc]
        _ = (S.stage_morphism (j + 1) ≫ S.transition_morphism j) ≫ S.stage_structure_morphism j := by rw [S.transition_comp_stage]
        _ = S.stage_morphism (j + 1) ≫ (S.transition_morphism j ≫ S.stage_structure_morphism j) := by rw [Category.assoc]
        _ = S.stage_morphism (j + 1) ≫ S.stage_structure_morphism (j + 1) := by rw [h1]

private theorem stage_morphism_formula {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) (i : ℕ) :
    S.stage_morphism_1 i ≫ self_adjoint_lie_projection_reindex = S.stage_structure_map_1 i ≫ S.stage_morphism i ≫ S.stage_structure_morphism i := by
  rw [S.stage_morphism_factorization_1 i, Category.assoc, Category.assoc, S.initial_stage_structure_comp,
    affine_embedding_transitions S i]

private theorem coproduct_inclusion_comp {A₁ A₀ P Q Z : Scheme.{u}} (φ : Q ⟶ A₀)
    (τ : (A₁ ⨿ (P ⨿ Q)) ⟶ (A₀ ⨿ P)) (u : (A₁ ⨿ (P ⨿ Q)) ⟶ Z) (v : (A₀ ⨿ P) ⟶ Z)
    (w : Q ⟶ Z)
    (hτ : (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ τ
        = coprod.desc (coprod.inr : P ⟶ (A₀ ⨿ P)) (φ ≫ (coprod.inl : A₀ ⟶ (A₀ ⨿ P))))
    (wed_100 : τ ≫ v = u)
    (hw : φ ≫ ((coprod.inl : A₀ ⟶ (A₀ ⨿ P)) ≫ v) = w) :
    (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ u
      = coprod.desc ((coprod.inr : P ⟶ (A₀ ⨿ P)) ≫ v) w := by
  rw [← hw, ← wed_100, ← Category.assoc (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) τ v, hτ]
  apply coprod.hom_ext <;> simp

private theorem embedding_stage_condition {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex)
    (h_arg_10879 : S.global_resolution_property) (h_arg_10107 : S.scheme_selection_property)
    (h_arg_10837 : S.scheme_transition_condition) (h_arg_97 : S.scheme_tower_condition_2) (h_arg_14591 : S.scheme_center_condition_2)
    (h_arg_9010 : S.scheme_specialization_property) (h_arg_5197 : scheme_specialization_condition.{u})
    (i : ℕ) (hi : i < S.sum_nat_abs_coeff_le) :
    ideal_sheaf_condition_2 (preimage_ideal_sheaf (S.stage_morphism_1 i) (nonsmooth_locus self_adjoint_lie_projection_reindex)) := by
  obtain ⟨T, h_arg_7057, e, he⟩ := h_arg_10879 i hi
  have : AlgebraicGeometry.Smooth (S.stage_structure_morphism i) := h_arg_9010 i (le_of_lt hi)
  have h_loc_16264 : AlgebraicGeometry.IsOpenImmersion e.inv := inferInstance
  have hgf : ∀ x : ↥(S.stage_scheme_1 i), e.inv.base (e.hom.base x) = x := by
    intro x
    simp
  have hfg : ∀ x : ↥(T.toScheme), e.hom.base (e.inv.base x) = x := by
    intro x
    simp
  have h_loc_13633 : e.inv ≫ (S.stage_structure_map_1 i ≫ S.stage_morphism i) = T.ι ≫ (S.stage_ideal_sheaf_2 i).subschemeι := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hbase : ∀ x : ↥(T.toScheme),
      (S.stage_structure_map_1 i ≫ S.stage_morphism i).base (e.inv.base x)
        = (T.ι ≫ (S.stage_ideal_sheaf_2 i).subschemeι).base x := by
    intro x
    have hh := congrArg (fun f : T.toScheme ⟶ S.hom_congruence_of_trace_nondegenerate i => f.base x) h_loc_13633
    simpa using hh
  have h_exists_120 : ∀ D ∈ S.boundary_1 i, ∀ C ∈ irreducibleComponents ↥(T.toScheme),
      ¬ ((T.ι ≫ (S.stage_ideal_sheaf_2 i).subschemeι).base '' C ⊆
        ((D.support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i)) : Set ↥(S.hom_congruence_of_trace_nondegenerate i))) := by
    intro D hD C hC hsub
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hD
    have hC' : e.inv.base '' C ∈ irreducibleComponents ↥(S.stage_scheme_1 i) :=
      irreducible_component_of_retraction e.hom.base e.inv.base
        (Scheme.Hom.continuous _) (Scheme.Hom.continuous _) hgf hfg hC
    have h_loc_2541 : (S.stage_structure_map_1 i ≫ S.stage_morphism i).base '' (e.inv.base '' C)
        = (T.ι ≫ (S.stage_ideal_sheaf_2 i).subschemeι).base '' C := by
      rw [Set.image_image]
      exact Set.image_congr (fun x _ => hbase x)
    have hoff := h_arg_10107 i hi j hj (e.inv.base '' C) hC'
    rw [List.get_eq_getElem] at hoff
    exact hoff (by rw [h_loc_2541]; exact hsub)
  have h_loc_8348 := h_arg_5197 k (S.hom_congruence_of_trace_nondegenerate i) (S.stage_structure_morphism i) (S.boundary_1 i) (S.stage_ideal_sheaf_2 i)
      (h_arg_14591 i (le_of_lt hi)) (h_arg_97 i hi) T h_arg_7057 h_exists_120
  have hpre : ∀ W : Set ↥(S.hom_congruence_of_trace_nondegenerate i),
      (T.ι ≫ (S.stage_ideal_sheaf_2 i).subschemeι).base ⁻¹' W
        = e.inv.base ⁻¹' ((S.stage_structure_map_1 i ≫ S.stage_morphism i).base ⁻¹' W) := by
    intro W
    ext x
    simp only [Set.mem_preimage]
    rw [← hbase x]
  have h_loc_7482 : (((((S.boundary_1 i).prod.comap
        (T.ι ≫ (S.stage_ideal_sheaf_2 i).subschemeι)).support) :
          TopologicalSpace.Closeds ↥(T.toScheme)) : Set ↥(T.toScheme))
      = (T.ι ≫ (S.stage_ideal_sheaf_2 i).subschemeι).base ⁻¹'
        (⋃ D ∈ S.boundary_1 i,
          ((D.support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate i)) : Set ↥(S.hom_congruence_of_trace_nondegenerate i))) := by
    rw [support_comap_eq_preimage_2, boundary_support_condition]
  have hrp : preimage_ideal_sheaf (e.inv ≫ S.stage_morphism_1 i) (nonsmooth_locus self_adjoint_lie_projection_reindex)
      = ((S.boundary_1 i).prod.comap (T.ι ≫ (S.stage_ideal_sheaf_2 i).subschemeι)).radical := by
    refine preimage_ideal_eq_radical _ _ _ ?_
    rw [h_loc_7482, hpre, ← h_arg_10837 i hi, base_preimage_comp]
  refine ideal_sheaf_condition_2.ideal_sheaf_condition_of_open_cover (preimage_ideal_sheaf (S.stage_morphism_1 i) (nonsmooth_locus self_adjoint_lie_projection_reindex))
      (fun _ : Unit => T.toScheme) (fun _ => e.inv) (fun _ => h_loc_16264) ?_ ?_
  · intro x
    exact ⟨(), e.hom.base x, hgf x⟩
  · intro _
    rw [preimage_ideal_comap_open e.inv (S.stage_morphism_1 i) (nonsmooth_locus self_adjoint_lie_projection_reindex), hrp]
    exact h_loc_8348

private theorem embedding_stage_family {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex)
    (G : ∀ j, S.stage_scheme j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.stage_morphism_1 j))
    (h_loc_15878 : S.local_resolution_property) :
    ∀ j, j ≤ S.sum_nat_abs_coeff_le → AlgebraicGeometry.Smooth (G j ≫ self_adjoint_lie_projection_reindex) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact smooth_from_initial (G 0 ≫ self_adjoint_lie_projection_reindex)
  | succ j ih =>
      intro hj
      have hj' : j < S.sum_nat_abs_coeff_le := hj
      have e1 : G (j + 1) ≫ self_adjoint_lie_projection_reindex
          = coprod.desc (G j ≫ self_adjoint_lie_projection_reindex) (S.stage_morphism_1 j ≫ self_adjoint_lie_projection_reindex) :=
        (congrArg (fun t : S.stage_scheme (j + 1) ⟶ Y => t ≫ self_adjoint_lie_projection_reindex) (hG j)).trans
          (coprod.desc_comp self_adjoint_lie_projection_reindex (G j) (S.stage_morphism_1 j))
      refine smooth_of_eq e1 ?_
      refine smooth_coprod_desc _ _ (ih (le_of_lt hj')) ?_
      exact smooth_of_eq (stage_morphism_formula S j) (h_loc_15878 j hj')

private theorem embedding_stage_family_compatibility {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex)
    (G : ∀ j, S.stage_scheme j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.stage_morphism_1 j))
    (h_loc_4235 : S.ideal_resolution_property) :
    ∀ j, j ≤ S.sum_nat_abs_coeff_le → Dense ((G j).base ⁻¹' (self_adjoint_lie_projection_reindex.smoothLocus : Set ↥Y)) := by
  intro j
  induction j with
  | zero =>
      intro _
      have : IsEmpty ↥(S.stage_scheme 0) := (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
      exact dense_of_is_empty _
  | succ j ih =>
      intro hj
      have hj' : j < S.sum_nat_abs_coeff_le := hj
      refine dense_preimage_of_factor (hG j) _ ?_
      exact dense_preimage_coprod_desc _ _ _ (ih (le_of_lt hj')) (h_loc_4235 j hj')

private theorem embedding_stage_transition {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) (G : ∀ j, S.stage_scheme j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.stage_morphism_1 j))
    (h_arg_10879 : S.global_resolution_property) (h_arg_10107 : S.scheme_selection_property)
    (h_arg_10837 : S.scheme_transition_condition) (h_arg_97 : S.scheme_tower_condition_2) (h_arg_14591 : S.scheme_center_condition_2)
    (h_arg_9010 : S.scheme_specialization_property) (h_arg_5197 : scheme_specialization_condition.{u}) :
    ∀ j, j ≤ S.sum_nat_abs_coeff_le → ideal_sheaf_condition_2 (preimage_ideal_sheaf (G j) (nonsmooth_locus self_adjoint_lie_projection_reindex)) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact ideal_condition_of_is_empty (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
        (preimage_ideal_sheaf (G 0) (nonsmooth_locus self_adjoint_lie_projection_reindex))
  | succ j ih =>
      intro hj
      have hj' : j < S.sum_nat_abs_coeff_le := hj
      refine preimage_ideal_condition_of_factor (hG j) _ ?_
      exact preimage_ideal_condition_coprod_desc _ _ _ (ih (le_of_lt hj'))
        (embedding_stage_condition S h_arg_10879 h_arg_10107 h_arg_10837 h_arg_97 h_arg_14591 h_arg_9010
          h_arg_5197 j hj')

private theorem embedding_stage_resolution {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    (S : AffineEmbeddingData k Y self_adjoint_lie_projection_reindex) (h : S.ideal_sheaf_resolution_condition)
    (h_arg_2976 : S.scheme_resolution_criterion) (h_loc_15878 : S.local_resolution_property) (h_loc_4235 : S.ideal_resolution_property)
    (h_loc_2613 : S.resolution_compatibility_1 h) (h_arg_10879 : S.global_resolution_property)
    (h_arg_10107 : S.scheme_selection_property) (h_arg_10837 : S.scheme_transition_condition)
    (h_arg_97 : S.scheme_tower_condition_2) (h_arg_9010 : S.scheme_specialization_property) (h_arg_14591 : S.scheme_center_condition_2)
    (h_arg_5197 : scheme_specialization_condition.{u}) (h_loc_6127 : blowup_compatibility.{u}) :
    admissible_blowup_sequence k Y self_adjoint_lie_projection_reindex (S.blowup_sequence_of_resolution h) := by
  have : IsNoetherianRing ↑(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian Y := noetherian_of_quasi_compact_locally_finite_type self_adjoint_lie_projection_reindex
  have h_lt_1145 : ∀ j : ℕ, S.uniform_bound_of_monic_family j ≫ (S.blowup_sequence h).structure_morphism_to_spec j
      = (S.blowup_sequence h).structure_morphism_to_spec (j + 1) := by
    intro j
    have h_loc_3218 : (S.blowup_sequence h).exists_prime_le_of_derivative_det_not_mem (Nat.le_succ j) = S.uniform_bound_of_monic_family j := by
      rw [BlowupSequence_1.descend_eq_tower_map]
      exact S.tower_map_succ_op j
    have hd := (S.blowup_sequence h).transition_comp_structure_morphism (Nat.le_succ j)
    rw [h_loc_3218] at hd
    exact hd
  have h_loc_15393 : ∀ j : ℕ, S.stage_structure_map_1 j ≫ ((coprod.inl : S.indexed_scheme j ⟶ S.stage_scheme_2 j) ≫
      (S.blowup_sequence h).structure_morphism_to_spec j) = S.stage_morphism_1 j := by
    intro j
    rw [S.structure_map_transition h j]
    exact (S.stage_morphism_factorization_1 j).symm
  have h_loc_11510 : ∀ j : ℕ,
      ((coprod.inr : S.stage_scheme (j + 1) ⟶ S.stage_scheme_2 (j + 1)) ≫
          (S.blowup_sequence h).structure_morphism_to_spec (j + 1))
        = coprod.desc ((coprod.inr : S.stage_scheme j ⟶ S.stage_scheme_2 j) ≫
            (S.blowup_sequence h).structure_morphism_to_spec j) (S.stage_morphism_1 j) := fun j =>
    coproduct_inclusion_comp (S.stage_structure_map_1 j) (S.uniform_bound_of_monic_family j) ((S.blowup_sequence h).structure_morphism_to_spec (j + 1))
      ((S.blowup_sequence h).structure_morphism_to_spec j) (S.stage_morphism_1 j) (coprod.inr_desc _ _) (h_lt_1145 j) (h_loc_15393 j)
  have h_loc_11766 : IsEmpty ↥(S.indexed_scheme S.sum_nat_abs_coeff_le) := by
    have h2 : Set.range ⇑(S.stage_morphism S.sum_nat_abs_coeff_le)
        = (((S.stage_ideal_sheaf_3 S.sum_nat_abs_coeff_le).support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate S.sum_nat_abs_coeff_le)) :
          Set ↥(S.hom_congruence_of_trace_nondegenerate S.sum_nat_abs_coeff_le)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι _
    have h3 : (((S.stage_ideal_sheaf_3 S.sum_nat_abs_coeff_le).support : TopologicalSpace.Closeds ↥(S.hom_congruence_of_trace_nondegenerate S.sum_nat_abs_coeff_le)) :
        Set ↥(S.hom_congruence_of_trace_nondegenerate S.sum_nat_abs_coeff_le)) = ∅ := by
      have h1 : S.stage_ideal_sheaf_3 S.sum_nat_abs_coeff_le = ⊤ := h_arg_2976
      simp [h1, AlgebraicGeometry.Scheme.IdealSheafData.support_top]
    rw [h3] at h2
    exact Set.range_eq_empty_iff.mp h2
  have htop : (S.blowup_sequence_of_resolution h).terminal_tower_map
      = eqToHom (BlowupSequence_1.compressed_top_eq (S.blowup_sequence h)) ≫ (S.blowup_sequence h).terminal_tower_map :=
    BlowupSequence_1.compressed_terminal_map (S.blowup_sequence h)
  have h_loc_21247 : (S.blowup_sequence h).terminal_tower_map = (S.blowup_sequence h).structure_morphism_to_spec S.sum_nat_abs_coeff_le :=
    BlowupSequence_1.terminal_tower_map_eq_structure_morphism (S.blowup_sequence h)
  have h_loc_10392 : AlgebraicGeometry.Smooth
      (((coprod.inr : S.stage_scheme S.sum_nat_abs_coeff_le ⟶ S.stage_scheme_2 S.sum_nat_abs_coeff_le) ≫
        (S.blowup_sequence h).structure_morphism_to_spec S.sum_nat_abs_coeff_le) ≫ self_adjoint_lie_projection_reindex) :=
    embedding_stage_family S
      (fun j => (coprod.inr : S.stage_scheme j ⟶ S.stage_scheme_2 j) ≫ (S.blowup_sequence h).structure_morphism_to_spec j)
      h_loc_11510 h_loc_15878 S.sum_nat_abs_coeff_le le_rfl
  have h_loc_6840 : Dense ((((coprod.inr : S.stage_scheme S.sum_nat_abs_coeff_le ⟶ S.stage_scheme_2 S.sum_nat_abs_coeff_le) ≫
      (S.blowup_sequence h).structure_morphism_to_spec S.sum_nat_abs_coeff_le)).base ⁻¹' (self_adjoint_lie_projection_reindex.smoothLocus : Set ↥Y)) :=
    embedding_stage_family_compatibility S
      (fun j => (coprod.inr : S.stage_scheme j ⟶ S.stage_scheme_2 j) ≫ (S.blowup_sequence h).structure_morphism_to_spec j)
      h_loc_11510 h_loc_4235 S.sum_nat_abs_coeff_le le_rfl
  have h_loc_13887 : ideal_sheaf_condition_2 (preimage_ideal_sheaf
      ((coprod.inr : S.stage_scheme S.sum_nat_abs_coeff_le ⟶ S.stage_scheme_2 S.sum_nat_abs_coeff_le) ≫
        (S.blowup_sequence h).structure_morphism_to_spec S.sum_nat_abs_coeff_le) (nonsmooth_locus self_adjoint_lie_projection_reindex)) :=
    embedding_stage_transition S
      (fun j => (coprod.inr : S.stage_scheme j ⟶ S.stage_scheme_2 j) ≫ (S.blowup_sequence h).structure_morphism_to_spec j)
      h_loc_11510 h_arg_10879 h_arg_10107 h_arg_10837 h_arg_97 h_arg_14591 h_arg_9010 h_arg_5197 S.sum_nat_abs_coeff_le le_rfl
  have h_loc_4400 : AlgebraicGeometry.Smooth ((S.blowup_sequence h).structure_morphism_to_spec S.sum_nat_abs_coeff_le ≫ self_adjoint_lie_projection_reindex) := by
    refine smooth_of_coprod_restrictions (A := S.indexed_scheme S.sum_nat_abs_coeff_le) (P := S.stage_scheme S.sum_nat_abs_coeff_le)
      ((S.blowup_sequence h).structure_morphism_to_spec S.sum_nat_abs_coeff_le ≫ self_adjoint_lie_projection_reindex) h_loc_11766 ?_
    exact smooth_of_eq (Category.assoc _ _ _).symm h_loc_10392
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htop, h_loc_21247]
    refine smooth_eq_to_hom_comp _ _ _ ?_
    exact h_loc_4400
  · rw [htop, h_loc_21247]
    exact proper_eq_to_hom_comp _ _
      (tower_structure_map_proper h_loc_6127 (S.blowup_sequence h) S.sum_nat_abs_coeff_le le_rfl)
  · exact terminal_map_iso_on_smooth_locus self_adjoint_lie_projection_reindex _ (BlowupSequence_1.compressed_sequence_condition _ h_loc_2613)
  · rw [htop, h_loc_21247]
    refine dense_preimage_eq_to_hom_comp _ _ _ ?_
    exact dense_preimage_of_coprod_restrictions (A := S.indexed_scheme S.sum_nat_abs_coeff_le) (P := S.stage_scheme S.sum_nat_abs_coeff_le)
      _ _ h_loc_11766 h_loc_6840
  · exact BlowupSequence_1.compressed_sequence_condition _ h_loc_2613
  · rw [htop, h_loc_21247]
    refine preimage_ideal_condition_eq_to_hom _ _ _ ?_
    exact preimage_ideal_condition_of_coprod_1 (A := S.indexed_scheme S.sum_nat_abs_coeff_le)
      (P := S.stage_scheme S.sum_nat_abs_coeff_le) _ _ h_loc_11766 h_loc_13887

theorem scheme_compatibility_of_smooth (A : scheme_data_type.{u})
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (h_arg_9915 : scheme_invariance_condition_1 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (h_arg_2976 : scheme_stage_condition A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (h_loc_15878 : scheme_invariance_condition A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (h_loc_4235 : scheme_lifting_condition_1 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (h_loc_2613 : scheme_selection_condition A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous h_arg_9915)
    (h_arg_10879 : scheme_invariance_criterion A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (h_arg_10107 : scheme_component_condition A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (h_arg_10837 : scheme_locus_criterion A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (h_arg_97 : scheme_invariance_condition_2 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (h_arg_9010 : scheme_reduction_condition A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (h_arg_14591 : scheme_comparison_condition_1 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous)
    (h_arg_5197 : scheme_specialization_condition.{u}) (h_loc_6127 : blowup_compatibility.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
      [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y],
      admissible_blowup_sequence k Y self_adjoint_lie_projection_reindex
        ((AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).blowup_sequence_of_resolution (h_arg_9915 k Y self_adjoint_lie_projection_reindex)) := by
  intro k _ _ Y self_adjoint_lie_projection_reindex _ _ _ _
  exact embedding_stage_resolution (AffineEmbeddingData.affine_base_change_data A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex)
    (h_arg_9915 k Y self_adjoint_lie_projection_reindex) (h_arg_2976 k Y self_adjoint_lie_projection_reindex) (h_loc_15878 k Y self_adjoint_lie_projection_reindex) (h_loc_4235 k Y self_adjoint_lie_projection_reindex) (h_loc_2613 k Y self_adjoint_lie_projection_reindex)
    (h_arg_10879 k Y self_adjoint_lie_projection_reindex) (h_arg_10107 k Y self_adjoint_lie_projection_reindex) (h_arg_10837 k Y self_adjoint_lie_projection_reindex) (h_arg_97 k Y self_adjoint_lie_projection_reindex) (h_arg_9010 k Y self_adjoint_lie_projection_reindex)
    (h_arg_14591 k Y self_adjoint_lie_projection_reindex) h_arg_5197 h_loc_6127

end SchemeGeometry_7

end
