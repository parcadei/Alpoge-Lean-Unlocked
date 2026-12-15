import Mathlib
import R.LiftUnique_M92452
import R.ComapSupportComplementEqTop_M17303
import R.SchemeResolutionProperty_M25534
import R.TransitionIsBlowup_M98547
import R.QuasiCompactIdealInclusion_M43716
import R.SupportComapEqPreimage_M12810
import R.StageStructureEq_M37177
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StageMorphismEqSubschemeInclusion_M80076
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem component_inter_dense_nonempty
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    {V : Set X} (hV : Dense V) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    (C ∩ V).Nonempty := by
  classical
  have hfin : (irreducibleComponents X).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have h_loc_13710 : (irreducibleComponents X \ {C}).Finite := hfin.subset (fun _ h => h.1)
  have h_loc_18062 : IsIrreducible C := hC.1
  have h_loc_14209 : IsClosed (⋃₀ (irreducibleComponents X \ {C})) := by
    rw [Set.sUnion_eq_biUnion]
    exact h_loc_13710.isClosed_biUnion fun C' hC' => isClosed_of_mem_irreducibleComponents _ hC'.1
  have h_subset_36 : ¬ C ⊆ ⋃₀ (irreducibleComponents X \ {C}) := by
    intro hsub
    have h_loc_2927 : C ⊆ ⋃₀ (↑h_loc_13710.toFinset : Set (Set X)) := by
      rwa [Set.Finite.coe_toFinset]
    obtain ⟨z, hz, h_loc_13822⟩ := isIrreducible_iff_sUnion_isClosed.mp h_loc_18062 h_loc_13710.toFinset
      (fun z hz => isClosed_of_mem_irreducibleComponents _ (h_loc_13710.mem_toFinset.mp hz).1) h_loc_2927
    have hz' : z ∈ irreducibleComponents X \ {C} := h_loc_13710.mem_toFinset.mp hz
    have h_irred_50 : IsIrreducible z := hz'.1.1
    have hzC : z ⊆ C := hC.2 h_irred_50 h_loc_13822
    exact hz'.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm hzC h_loc_13822))
  obtain ⟨x, hxC, hxF⟩ := Set.not_subset.mp h_subset_36
  have h_loc_11555 : (⋃₀ (irreducibleComponents X \ {C}))ᶜ ⊆ C := by
    intro y hy
    by_contra h_loc_14410
    have eva_108 : irreducibleComponent y ≠ C := by
      intro h
      apply h_loc_14410
      rw [← h]
      exact mem_irreducibleComponent
    have hmem : irreducibleComponent y ∈ irreducibleComponents X \ {C} :=
      ⟨irreducibleComponent_mem_irreducibleComponents y,
        fun hmm => eva_108 (Set.mem_singleton_iff.mp hmm)⟩
    exact hy (Set.mem_sUnion.mpr ⟨irreducibleComponent y, hmem, mem_irreducibleComponent⟩)
  obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.mp (hV x) _ h_loc_14209.isOpen_compl hxF
  exact ⟨y, h_loc_11555 hyU, hyV⟩

namespace AffineSchemeModel

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]

variable (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex)

theorem stage_is_closed_embedding (i : ℕ) :
    Topology.IsClosedEmbedding ⇑(S.stage_morphism i).base := by
  have hrange : Set.range ⇑(S.stage_morphism i).base
      = ((S.stage_ideal_sheaf_3 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  refine ⟨(S.stage_morphism i).isEmbedding, ?_⟩
  rw [hrange]
  exact (S.stage_ideal_sheaf_3 i).support.2

theorem noetherian_space_indexed_scheme
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j)) (i : ℕ) (hi : i ≤ S.sum_nat_abs_coeff_le) :
    TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme i) := by
  have := hN i hi
  exact S.indexed_scheme_noetherian i inferInstance

theorem generic_point_not_mem_stage_support (i : ℕ) (C : Set ↥(S.indexed_scheme i))
    (hC : C ∈ irreducibleComponents ↥(S.indexed_scheme i)) (hfr : C ∉ S.stage_subsets i)
    (η : ↥(S.indexed_scheme i)) (hη : IsGenericPoint η C) :
    (S.stage_morphism i).base η ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
  intro hmem
  have h_loc_8659 : closure ({η} : Set ↥(S.indexed_scheme i)) = C := hη
  have hclosed : IsClosed
      (⇑(S.stage_morphism i).base ⁻¹' ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))) :=
    IsClosed.preimage (S.stage_morphism i).base.hom.continuous ((S.stage_ideal_sheaf_2 i).support).2
  have h_loc_11548 : η ∈ ⇑(S.stage_morphism i).base ⁻¹' ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) :=
    hmem
  have hsub : C ⊆ ⇑(S.stage_morphism i).base ⁻¹' ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
    rw [← h_loc_8659]
    exact hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h_loc_11548)
  exact hfr ((S.center_image_subset_support i C).mpr ⟨hC, Set.image_subset_iff.mpr hsub⟩)

theorem stage_range_succ [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j)) (i : ℕ) (hi : i < S.sum_nat_abs_coeff_le) :
    Set.range ⇑(S.stage_morphism (i + 1)).base =
      closure (⇑(S.transition_morphism i).base ⁻¹'
        (((S.stage_ideal_sheaf_3 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) \
          ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)))) := by
  have h_loc_11437 : AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate (i + 1)) := hN (i + 1) hi
  have hns : TopologicalSpace.NoetherianSpace ↥(S.hom_congruence_of_trace_nondegenerate (i + 1)) := inferInstance
  have hqc := S.stage_ideal_inclusion i hns
  have h1 : Set.range ⇑(S.stage_morphism (i + 1)).base
      = ((S.stage_ideal_sheaf_3 (i + 1)).support : Set ↥(S.hom_congruence_of_trace_nondegenerate (i + 1))) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  rw [h1]
  exact support_transform_eq_closure_1 (S.transition_morphism i) (S.stage_ideal_sheaf_2 i) (S.stage_ideal_sheaf_3 i)

abbrev stage_open_1 (i : ℕ) : (S.hom_congruence_of_trace_nondegenerate i).Opens := (S.stage_ideal_sheaf_2 i).support.compl

@[simp] theorem mem_stage_open_iff (i : ℕ) (x : ↥(S.hom_congruence_of_trace_nondegenerate i)) :
    x ∈ S.stage_open_1 i ↔ x ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := Iff.rfl

theorem is_iso_transition_restrict (i : ℕ) (hi : i < S.sum_nat_abs_coeff_le) :
    CategoryTheory.IsIso (S.transition_morphism i ∣_ S.stage_open_1 i) := by
  have h : ideal_morphism_condition (S.transition_morphism i) (S.stage_ideal_sheaf_2 i) :=
    S.blowup_sequence_1.transition_is_blowup i hi
  have h1 := h.exists_algebraically_closed_lift (S.stage_ideal_sheaf_2 i).support.compl
  rw [comap_support_complement_eq_top (S.stage_ideal_sheaf_2 i)] at h1
  exact h1.is_iso_of_top_ideal

def stage_open (i : ℕ) : (S.indexed_scheme i).Opens :=
  (TopologicalSpace.Opens.map (S.stage_morphism i).base).obj (S.stage_open_1 i)

@[simp] theorem stage_image_outside_support (i : ℕ) (x : ↥(S.indexed_scheme i)) :
    x ∈ S.stage_open i ↔
      (S.stage_morphism i).base x ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := Iff.rfl

theorem transition_image_outside_support [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j)) (i : ℕ) (hi : i < S.sum_nat_abs_coeff_le)
    (x : ↥(S.indexed_scheme (i + 1)))
    (hx : (S.stage_morphism i).base ((S.stage_transition i).base x) ∉
      ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)))
    (ξ : ↥(S.indexed_scheme i)) (hξ : ξ ⤳ (S.stage_transition i).base x) :
    ∃ z : ↥(S.indexed_scheme (i + 1)), z ⤳ x ∧ (S.stage_transition i).base z = ξ := by
  classical
  have h_loc_1430 : CategoryTheory.IsIso (S.transition_morphism i ∣_ S.stage_open_1 i) :=
    S.is_iso_transition_restrict i hi
  have h_cont_72 : Continuous ⇑(S.stage_morphism i).base := (S.stage_morphism i).base.hom.continuous
  have h_cont_4 : Continuous ⇑(Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i)).base :=
    (Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i)).base.hom.continuous
  have h_cont_104 : Continuous ⇑(CategoryTheory.inv (S.transition_morphism i ∣_ S.stage_open_1 i)).base :=
    (CategoryTheory.inv (S.transition_morphism i ∣_ S.stage_open_1 i)).base.hom.continuous
  have hcomm : ∀ w : ↥(S.indexed_scheme (i + 1)),
      (S.stage_morphism i).base ((S.stage_transition i).base w)
        = (S.transition_morphism i).base ((S.stage_morphism (i + 1)).base w) := by
    intro w
    have h2 : (S.stage_transition i ≫ S.stage_morphism i).base w
        = (S.stage_morphism (i + 1) ≫ S.transition_morphism i).base w := by
      rw [S.transition_comp_stage i]
    exact h2
  have h_loc_14132 : Set.range ⇑(S.stage_morphism i).base
      = ((S.stage_ideal_sheaf_3 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have h_loc_9467 : Set.range ⇑(S.stage_morphism (i + 1)).base
      = closure (⇑(S.transition_morphism i).base ⁻¹'
        (((S.stage_ideal_sheaf_3 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) \
          ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)))) :=
    S.stage_range_succ hN i hi
  have h_loc_15563 : Topology.IsClosedEmbedding ⇑(S.stage_morphism (i + 1)).base :=
    S.stage_is_closed_embedding (i + 1)
  have h_loc_12689 : Topology.IsClosedEmbedding ⇑(S.stage_morphism i).base := S.stage_is_closed_embedding i
  have h_loc_5218 : Set.range ⇑(Scheme.Opens.ι (S.stage_open_1 i)).base
      = ((S.stage_open_1 i : (S.hom_congruence_of_trace_nondegenerate i).Opens) : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
    rw [Scheme.Opens.range_ι]
  have h_le_4630 : Set.range ⇑(Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i)).base
      = ((S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i : (S.hom_congruence_of_trace_nondegenerate (i + 1)).Opens) :
          Set ↥(S.hom_congruence_of_trace_nondegenerate (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have h_inj_60 : Function.Injective ⇑(Scheme.Opens.ι (S.stage_open_1 i)).base :=
    (Scheme.Opens.ι (S.stage_open_1 i)).isEmbedding.injective
  have h_loc_5918 : IsOpenMap ⇑(Scheme.Opens.ι (S.stage_open_1 i)).base := by
    refine (Scheme.Opens.ι (S.stage_open_1 i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [h_loc_5218]
    exact (S.stage_open_1 i).2
  have h_loc_21140 : ∀ w : ↥((S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i).toScheme),
      (Scheme.Opens.ι (S.stage_open_1 i)).base
          ((S.transition_morphism i ∣_ S.stage_open_1 i).base w)
        = (S.transition_morphism i).base
          ((Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i)).base w) := by
    intro w
    have h2 : ((S.transition_morphism i ∣_ S.stage_open_1 i) ≫
          Scheme.Opens.ι (S.stage_open_1 i)).base w
        = (Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i) ≫ S.transition_morphism i).base w := by
      rw [morphismRestrict_ι]
    exact h2
  have h_loc_22757 : ∀ y : ↥((S.stage_open_1 i).toScheme),
      (S.transition_morphism i ∣_ S.stage_open_1 i).base
          ((CategoryTheory.inv (S.transition_morphism i ∣_ S.stage_open_1 i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.transition_morphism i ∣_ S.stage_open_1 i) ≫
        (S.transition_morphism i ∣_ S.stage_open_1 i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have h_loc_13259 : ∀ w : ↥((S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i).toScheme),
      (CategoryTheory.inv (S.transition_morphism i ∣_ S.stage_open_1 i)).base
          ((S.transition_morphism i ∣_ S.stage_open_1 i).base w) = w := by
    intro w
    have h2 : ((S.transition_morphism i ∣_ S.stage_open_1 i) ≫
        CategoryTheory.inv (S.transition_morphism i ∣_ S.stage_open_1 i)).base w = w := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.hom_congruence_of_trace_nondegenerate i),
      c ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) →
      ∃ c' : ↥(S.hom_congruence_of_trace_nondegenerate (i + 1)), (S.transition_morphism i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.stage_open_1 i)).base := by
      rw [h_loc_5218]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i)).base
      ((CategoryTheory.inv (S.transition_morphism i ∣_ S.stage_open_1 i)).base y), ?_⟩
    rw [← h_loc_21140, h_loc_22757, hy]
  have hK2 : ∀ c' e' : ↥(S.hom_congruence_of_trace_nondegenerate (i + 1)),
      (S.transition_morphism i).base c' ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) →
      (S.transition_morphism i).base e' ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) →
      (S.transition_morphism i).base e'
          ∈ closure ({(S.transition_morphism i).base c'} : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) →
      e' ∈ closure ({c'} : Set ↥(S.hom_congruence_of_trace_nondegenerate (i + 1))) := by
    intro c' e' hc' lie_bracket_eq_zero_of_ne commuting_matrix_polynomial_relation
    have combined_constant_le : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i)).base := by
      rw [h_le_4630]
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i)).base := by
      rw [h_le_4630]
      exact lie_bracket_eq_zero_of_ne
    obtain ⟨w₁, hw₁⟩ := combined_constant_le
    obtain ⟨w₂, hw₂⟩ := he''
    have h_loc_4963 : (Scheme.Opens.ι (S.stage_open_1 i)).base
          ((S.transition_morphism i ∣_ S.stage_open_1 i).base w₂)
        ∈ closure ({(Scheme.Opens.ι (S.stage_open_1 i)).base
          ((S.transition_morphism i ∣_ S.stage_open_1 i).base w₁)} : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
      rw [h_loc_21140 w₂, h_loc_21140 w₁, hw₁, hw₂]
      exact commuting_matrix_polynomial_relation
    have h_loc_10378 := IsOpenMap.mem_closure_of_injective_embedding h_loc_5918 h_inj_60 h_loc_4963
    have h_loc_8443 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_loc_10378).map h_cont_104)
    rw [h_loc_13259 w₂, h_loc_13259 w₁] at h_loc_8443
    have h_loc_23270 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_loc_8443).map h_cont_4)
    rw [hw₁, hw₂] at h_loc_23270
    exact h_loc_23270
  have h_mem_1407 : (S.stage_transition i).base x ∈ closure ({ξ} : Set ↥(S.indexed_scheme i)) :=
    specializes_iff_mem_closure.mp hξ
  have h1 : (S.stage_morphism i).base ((S.stage_transition i).base x)
      ∈ closure ({(S.stage_morphism i).base ξ} : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) :=
    specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr h_mem_1407).map h_cont_72)
  have h_mem_920 : (S.stage_morphism i).base ξ ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
    obtain ⟨t, htc, polynomial_criterion_of_level_bounds⟩ := (mem_closure_iff.mp h1)
      (((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))ᶜ)
      ((S.stage_ideal_sheaf_2 i).support.2).isOpen_compl hx
    rw [Set.mem_singleton_iff] at polynomial_criterion_of_level_bounds
    rwa [polynomial_criterion_of_level_bounds] at htc
  obtain ⟨c', hc'⟩ := hK1 ((S.stage_morphism i).base ξ) h_mem_920
  have h_mem_556 : c' ∈ ⇑(S.transition_morphism i).base ⁻¹'
      (((S.stage_ideal_sheaf_3 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) \
        ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))) := by
    have h5 : (S.transition_morphism i).base c' ∈ (((S.stage_ideal_sheaf_3 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) \
        ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))) := by
      rw [hc']
      refine ⟨?_, h_mem_920⟩
      rw [← h_loc_14132]
      exact Set.mem_range_self ξ
    exact h5
  have h_mem_1732 : c' ∈ Set.range ⇑(S.stage_morphism (i + 1)).base := by
    rw [h_loc_9467]
    exact subset_closure h_mem_556
  obtain ⟨z, hz⟩ := h_mem_1732
  have hfz : (S.stage_transition i).base z = ξ := by
    apply h_loc_12689.injective
    rw [hcomm z, hz, hc']
  refine ⟨z, ?_, hfz⟩
  have hspec : (S.transition_morphism i).base ((S.stage_morphism (i + 1)).base x)
      ∈ closure ({(S.transition_morphism i).base c'} : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
    rw [hc', ← hcomm x]
    exact h1
  have exists_square_parameter_configuration := hK2 c' ((S.stage_morphism (i + 1)).base x) (by rw [hc']; exact h_mem_920)
    (by rw [← hcomm x]; exact hx) hspec
  rw [← hz] at exists_square_parameter_configuration
  exact h_loc_15563.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr exists_square_parameter_configuration)

abbrev successor_stage_open (i : ℕ) : (S.indexed_scheme (i + 1)).Opens :=
  (TopologicalSpace.Opens.map (S.stage_transition i).base).obj (S.stage_open i)

theorem stage_point_not_mem_support (i : ℕ) (x : ↥(S.indexed_scheme (i + 1))) :
    x ∈ S.successor_stage_open i ↔
      (S.stage_morphism i).base ((S.stage_transition i).base x) ∉
        ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := Iff.rfl

theorem successor_irreducible_component_property [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j)) (i : ℕ) (hi : i < S.sum_nat_abs_coeff_le)
    (C : Set ↥(S.indexed_scheme (i + 1))) (hC : C ∈ irreducibleComponents ↥(S.indexed_scheme (i + 1)))
    (η : ↥(S.indexed_scheme (i + 1))) (hη : IsGenericPoint η C) :
    ∃ C' : Set ↥(S.indexed_scheme i), C' ∈ irreducibleComponents ↥(S.indexed_scheme i) ∧
      IsGenericPoint ((S.stage_transition i).base η) C' ∧ C' ∉ S.stage_subsets i := by
  classical
  have h_loc_20103 : TopologicalSpace.NoetherianSpace ↥(S.indexed_scheme (i + 1)) :=
    S.noetherian_space_indexed_scheme hN (i + 1) hi
  have h_loc_1430 : CategoryTheory.IsIso (S.transition_morphism i ∣_ S.stage_open_1 i) :=
    S.is_iso_transition_restrict i hi
  have h_cont_72 : Continuous ⇑(S.stage_morphism i).base := (S.stage_morphism i).base.hom.continuous
  have h_cont_74 : Continuous ⇑(S.stage_transition i).base := (S.stage_transition i).base.hom.continuous
  have h_cont_4 : Continuous ⇑(Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i)).base :=
    (Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i)).base.hom.continuous
  have h_cont_104 : Continuous ⇑(CategoryTheory.inv (S.transition_morphism i ∣_ S.stage_open_1 i)).base :=
    (CategoryTheory.inv (S.transition_morphism i ∣_ S.stage_open_1 i)).base.hom.continuous
  have hcomm : ∀ x : ↥(S.indexed_scheme (i + 1)),
      (S.stage_morphism i).base ((S.stage_transition i).base x)
        = (S.transition_morphism i).base ((S.stage_morphism (i + 1)).base x) := by
    intro x
    have h2 : (S.stage_transition i ≫ S.stage_morphism i).base x
        = (S.stage_morphism (i + 1) ≫ S.transition_morphism i).base x := by
      rw [S.transition_comp_stage i]
    exact h2
  have h_loc_14132 : Set.range ⇑(S.stage_morphism i).base
      = ((S.stage_ideal_sheaf_3 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have h_loc_9467 : Set.range ⇑(S.stage_morphism (i + 1)).base
      = closure (⇑(S.transition_morphism i).base ⁻¹'
        (((S.stage_ideal_sheaf_3 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) \
          ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)))) :=
    S.stage_range_succ hN i hi
  have h_loc_15563 : Topology.IsClosedEmbedding ⇑(S.stage_morphism (i + 1)).base :=
    S.stage_is_closed_embedding (i + 1)
  have h_loc_12689 : Topology.IsClosedEmbedding ⇑(S.stage_morphism i).base := S.stage_is_closed_embedding i
  have h_loc_5218 : Set.range ⇑(Scheme.Opens.ι (S.stage_open_1 i)).base
      = ((S.stage_open_1 i : (S.hom_congruence_of_trace_nondegenerate i).Opens) : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
    rw [Scheme.Opens.range_ι]
  have h_le_4630 : Set.range ⇑(Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i)).base
      = ((S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i : (S.hom_congruence_of_trace_nondegenerate (i + 1)).Opens) :
          Set ↥(S.hom_congruence_of_trace_nondegenerate (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have h_inj_60 : Function.Injective ⇑(Scheme.Opens.ι (S.stage_open_1 i)).base :=
    (Scheme.Opens.ι (S.stage_open_1 i)).isEmbedding.injective
  have h_loc_5918 : IsOpenMap ⇑(Scheme.Opens.ι (S.stage_open_1 i)).base := by
    refine (Scheme.Opens.ι (S.stage_open_1 i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [h_loc_5218]
    exact (S.stage_open_1 i).2
  have h_loc_21140 : ∀ x : ↥((S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i).toScheme),
      (Scheme.Opens.ι (S.stage_open_1 i)).base
          ((S.transition_morphism i ∣_ S.stage_open_1 i).base x)
        = (S.transition_morphism i).base
          ((Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i)).base x) := by
    intro x
    have h2 : ((S.transition_morphism i ∣_ S.stage_open_1 i) ≫
          Scheme.Opens.ι (S.stage_open_1 i)).base x
        = (Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i) ≫ S.transition_morphism i).base x := by
      rw [morphismRestrict_ι]
    exact h2
  have h_loc_22757 : ∀ y : ↥((S.stage_open_1 i).toScheme),
      (S.transition_morphism i ∣_ S.stage_open_1 i).base
          ((CategoryTheory.inv (S.transition_morphism i ∣_ S.stage_open_1 i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.transition_morphism i ∣_ S.stage_open_1 i) ≫
        (S.transition_morphism i ∣_ S.stage_open_1 i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have h_loc_13259 : ∀ x : ↥((S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i).toScheme),
      (CategoryTheory.inv (S.transition_morphism i ∣_ S.stage_open_1 i)).base
          ((S.transition_morphism i ∣_ S.stage_open_1 i).base x) = x := by
    intro x
    have h2 : ((S.transition_morphism i ∣_ S.stage_open_1 i) ≫
        CategoryTheory.inv (S.transition_morphism i ∣_ S.stage_open_1 i)).base x = x := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.hom_congruence_of_trace_nondegenerate i),
      c ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) →
      ∃ c' : ↥(S.hom_congruence_of_trace_nondegenerate (i + 1)), (S.transition_morphism i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.stage_open_1 i)).base := by
      rw [h_loc_5218]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i)).base
      ((CategoryTheory.inv (S.transition_morphism i ∣_ S.stage_open_1 i)).base y), ?_⟩
    rw [← h_loc_21140, h_loc_22757, hy]
  have hK2 : ∀ c' e' : ↥(S.hom_congruence_of_trace_nondegenerate (i + 1)),
      (S.transition_morphism i).base c' ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) →
      (S.transition_morphism i).base e' ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) →
      (S.transition_morphism i).base e'
          ∈ closure ({(S.transition_morphism i).base c'} : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) →
      e' ∈ closure ({c'} : Set ↥(S.hom_congruence_of_trace_nondegenerate (i + 1))) := by
    intro c' e' hc' lie_bracket_eq_zero_of_ne commuting_matrix_polynomial_relation
    have combined_constant_le : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i)).base := by
      rw [h_le_4630]
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.transition_morphism i ⁻¹ᵁ S.stage_open_1 i)).base := by
      rw [h_le_4630]
      exact lie_bracket_eq_zero_of_ne
    obtain ⟨x, hx⟩ := combined_constant_le
    obtain ⟨w, hw⟩ := he''
    have h_loc_4963 : (Scheme.Opens.ι (S.stage_open_1 i)).base
          ((S.transition_morphism i ∣_ S.stage_open_1 i).base w)
        ∈ closure ({(Scheme.Opens.ι (S.stage_open_1 i)).base
          ((S.transition_morphism i ∣_ S.stage_open_1 i).base x)} : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
      rw [h_loc_21140 w, h_loc_21140 x, hx, hw]
      exact commuting_matrix_polynomial_relation
    have h_loc_10378 := IsOpenMap.mem_closure_of_injective_embedding h_loc_5918 h_inj_60 h_loc_4963
    have h_loc_8443 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_loc_10378).map h_cont_104)
    rw [h_loc_13259 w, h_loc_13259 x] at h_loc_8443
    have h_loc_23270 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_loc_8443).map h_cont_4)
    rw [hx, hw] at h_loc_23270
    exact h_loc_23270
  have h_loc_15165 : (⇑(S.transition_morphism i).base ⁻¹'
        (((S.stage_ideal_sheaf_3 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) \
          ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))))
      ⊆ ⇑(S.stage_morphism (i + 1)).base ''
        (↑(S.successor_stage_open i) : Set ↥(S.indexed_scheme (i + 1))) := by
    intro w hw
    have hwr : w ∈ Set.range ⇑(S.stage_morphism (i + 1)).base := by
      rw [h_loc_9467]
      exact subset_closure hw
    obtain ⟨a, ha⟩ := hwr
    refine ⟨a, ?_, ha⟩
    refine (S.stage_point_not_mem_support i a).mpr ?_
    rw [hcomm a, ha]
    exact hw.2
  have h_loc_25204 : Dense (↑(S.successor_stage_open i) : Set ↥(S.indexed_scheme (i + 1))) := by
    intro x
    have h2 := closure_mono h_loc_15165
    rw [← h_loc_9467] at h2
    have h3 := h2 (Set.mem_range_self x)
    rw [h_loc_15563.closure_image_eq] at h3
    obtain ⟨y, hy, hyx⟩ := h3
    rwa [h_loc_15563.injective hyx] at hy
  have h_mem_30 : (S.stage_morphism i).base ((S.stage_transition i).base η)
      ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
    obtain ⟨y, h_loc_14410, hyV⟩ :=
      component_inter_dense_nonempty h_loc_25204 hC
    have hyc : y ∈ closure ({η} : Set ↥(S.indexed_scheme (i + 1))) := by
      rw [hη]
      exact h_loc_14410
    obtain ⟨z, hzV, h_mem_212⟩ :=
      (mem_closure_iff.mp hyc) (↑(S.successor_stage_open i) : Set ↥(S.indexed_scheme (i + 1)))
        (S.successor_stage_open i).2 hyV
    rw [Set.mem_singleton_iff] at h_mem_212
    rw [h_mem_212] at hzV
    exact (S.stage_point_not_mem_support i η).mp hzV
  have submodule_norm_bounds : ∀ ξ : ↥(S.indexed_scheme i),
      (S.stage_transition i).base η ∈ closure ({ξ} : Set ↥(S.indexed_scheme i)) →
      ∃ z : ↥(S.indexed_scheme (i + 1)), (S.stage_transition i).base z = ξ ∧
        η ∈ closure ({z} : Set ↥(S.indexed_scheme (i + 1))) := by
    intro ξ hmem
    have h1 : (S.stage_morphism i).base ((S.stage_transition i).base η)
        ∈ closure ({(S.stage_morphism i).base ξ} : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) :=
      specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hmem).map h_cont_72)
    have h_mem_920 : (S.stage_morphism i).base ξ ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
      obtain ⟨t, htc, polynomial_criterion_of_level_bounds⟩ := (mem_closure_iff.mp h1)
        (((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))ᶜ)
        ((S.stage_ideal_sheaf_2 i).support.2).isOpen_compl h_mem_30
      rw [Set.mem_singleton_iff] at polynomial_criterion_of_level_bounds
      rwa [polynomial_criterion_of_level_bounds] at htc
    obtain ⟨c', hc'⟩ := hK1 ((S.stage_morphism i).base ξ) h_mem_920
    have h_mem_556 : c' ∈ ⇑(S.transition_morphism i).base ⁻¹'
        (((S.stage_ideal_sheaf_3 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) \
          ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))) := by
      have h5 : (S.transition_morphism i).base c' ∈ (((S.stage_ideal_sheaf_3 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) \
          ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))) := by
        rw [hc']
        refine ⟨?_, h_mem_920⟩
        rw [← h_loc_14132]
        exact Set.mem_range_self ξ
      exact h5
    have h_mem_1732 : c' ∈ Set.range ⇑(S.stage_morphism (i + 1)).base := by
      rw [h_loc_9467]
      exact subset_closure h_mem_556
    obtain ⟨z, hz⟩ := h_mem_1732
    have hfz : (S.stage_transition i).base z = ξ := by
      apply h_loc_12689.injective
      rw [hcomm z, hz, hc']
    refine ⟨z, hfz, ?_⟩
    have hspec : (S.transition_morphism i).base ((S.stage_morphism (i + 1)).base η)
        ∈ closure ({(S.transition_morphism i).base c'} : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
      rw [hc', ← hcomm η]
      exact h1
    have exists_square_parameter_configuration := hK2 c' ((S.stage_morphism (i + 1)).base η) (by rw [hc']; exact h_mem_920)
      (by rw [← hcomm η]; exact h_mem_30) hspec
    rw [← hz] at exists_square_parameter_configuration
    exact specializes_iff_mem_closure.mp
      (h_loc_15563.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr exists_square_parameter_configuration))
  have h_loc_24983 : closure ({(S.stage_transition i).base η} : Set ↥(S.indexed_scheme i))
      ∈ irreducibleComponents ↥(S.indexed_scheme i) := by
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro D hD hsub
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hD.closure isClosed_closure
    have h_ne_zero_246 : (S.stage_transition i).base η ∈ closure ({ξ} : Set ↥(S.indexed_scheme i)) := by
      rw [hξ]
      exact subset_closure (hsub (subset_closure rfl))
    obtain ⟨z, hfz, h_ne_zero_955⟩ := submodule_norm_bounds ξ h_ne_zero_246
    have h_loc_13822 : C ⊆ closure ({z} : Set ↥(S.indexed_scheme (i + 1))) := by
      rw [← hη]
      exact closure_minimal (Set.singleton_subset_iff.mpr h_ne_zero_955) isClosed_closure
    have hzC : closure ({z} : Set ↥(S.indexed_scheme (i + 1))) ⊆ C :=
      hC.2 isIrreducible_singleton.closure h_loc_13822
    have h_mem_212 : z ∈ closure ({η} : Set ↥(S.indexed_scheme (i + 1))) := by
      rw [hη]
      exact hzC (subset_closure rfl)
    have h_mem_739 : ξ ∈ closure ({(S.stage_transition i).base η} : Set ↥(S.indexed_scheme i)) := by
      have is_unit_of_matrix_base_change := specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr h_mem_212).map h_cont_74)
      rwa [hfz] at is_unit_of_matrix_base_change
    intro d hd
    have hd' : d ∈ closure ({ξ} : Set ↥(S.indexed_scheme i)) := by
      rw [hξ]
      exact subset_closure hd
    exact closure_minimal (Set.singleton_subset_iff.mpr h_mem_739) isClosed_closure hd'
  have h_loc_8238 : closure ({(S.stage_transition i).base η} : Set ↥(S.indexed_scheme i))
      ∉ S.stage_subsets i := by
    intro hfr
    have h2 := ((S.center_image_subset_support i _).mp hfr).2
    exact h_mem_30 (h2 ⟨(S.stage_transition i).base η, subset_closure rfl, rfl⟩)
  exact ⟨closure ({(S.stage_transition i).base η} : Set ↥(S.indexed_scheme i)), h_loc_24983, rfl, h_loc_8238⟩

def iterated_transition_1 (j : ℕ) : (n : ℕ) → (S.hom_congruence_of_trace_nondegenerate (j + n) ⟶ S.hom_congruence_of_trace_nondegenerate j)
  | 0 => 𝟙 _
  | (n + 1) => S.transition_morphism (j + n) ≫ iterated_transition_1 j n

@[simp] theorem tower_map_zero (j : ℕ) : S.iterated_transition_1 j 0 = 𝟙 _ := rfl

@[simp] theorem tower_map_succ_1 (j n : ℕ) :
    S.iterated_transition_1 j (n + 1) = S.transition_morphism (j + n) ≫ S.iterated_transition_1 j n := rfl

def iterated_transition (j : ℕ) : (n : ℕ) → (S.indexed_scheme (j + n + 1) ⟶ S.indexed_scheme j)
  | 0 => S.stage_transition j
  | (n + 1) => S.stage_transition (j + n + 1) ≫ iterated_transition j n

@[simp] theorem iterated_stage_transition_zero (j : ℕ) : S.iterated_transition j 0 = S.stage_transition j := rfl

@[simp] theorem iterated_stage_transition_succ (j n : ℕ) :
    S.iterated_transition j (n + 1) = S.stage_transition (j + n + 1) ≫ S.iterated_transition j n := rfl

private def stage_map_compatible (i j : ℕ) (f : S.hom_congruence_of_trace_nondegenerate i ⟶ S.hom_congruence_of_trace_nondegenerate j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.indexed_scheme i), C ∉ S.stage_subsets i →
    ∀ η : ↥(S.indexed_scheme i), IsGenericPoint η C →
      f.base ((S.stage_morphism i).base η) ∉ ((S.stage_ideal_sheaf_2 j).support : Set ↥(S.hom_congruence_of_trace_nondegenerate j))

private def stage_map_admissible (i j : ℕ) (f : S.hom_congruence_of_trace_nondegenerate i ⟶ S.hom_congruence_of_trace_nondegenerate j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.indexed_scheme i),
    ∀ η : ↥(S.indexed_scheme i), IsGenericPoint η C →
      f.base ((S.stage_morphism i).base η) ∉ ((S.stage_ideal_sheaf_2 j).support : Set ↥(S.hom_congruence_of_trace_nondegenerate j))

private theorem trace_condition_of_nondegenerate (i j : ℕ)
    (f : S.hom_congruence_of_trace_nondegenerate i ⟶ S.hom_congruence_of_trace_nondegenerate j) (h : stage_map_admissible S i j f) :
    stage_map_compatible S i j f := by
  intro C hC _ η hη
  exact h C hC η hη

private theorem trace_condition_transition [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ l ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate l)) (i j : ℕ) (hi : i < S.sum_nat_abs_coeff_le)
    (f : S.hom_congruence_of_trace_nondegenerate i ⟶ S.hom_congruence_of_trace_nondegenerate j) (hf : stage_map_compatible S i j f) :
    stage_map_admissible S (i + 1) j (S.transition_morphism i ≫ f) := by
  intro C hC η hη
  obtain ⟨C', hC', hgen, hfr⟩ := S.successor_irreducible_component_property hN i hi C hC η hη
  have hnot := hf C' hC' hfr ((S.stage_transition i).base η) hgen
  have polynomial_estimate_of_embedding_weights : (S.stage_morphism i).base ((S.stage_transition i).base η)
      = (S.transition_morphism i).base ((S.stage_morphism (i + 1)).base η) := by
    have h2 : (S.stage_transition i ≫ S.stage_morphism i).base η
        = (S.stage_morphism (i + 1) ≫ S.transition_morphism i).base η := by
      rw [S.transition_comp_stage i]
    exact h2
  rw [polynomial_estimate_of_embedding_weights] at hnot
  exact hnot

theorem iterated_transition_irreducible_component [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j)) (j n : ℕ)
    (hjn : j + n + 1 ≤ S.sum_nat_abs_coeff_le) (C : Set ↥(S.indexed_scheme (j + n + 1)))
    (hC : C ∈ irreducibleComponents ↥(S.indexed_scheme (j + n + 1)))
    (η : ↥(S.indexed_scheme (j + n + 1))) (hη : IsGenericPoint η C) :
    (S.iterated_transition_1 j (n + 1)).base ((S.stage_morphism (j + n + 1)).base η) ∉
      ((S.stage_ideal_sheaf_2 j).support : Set ↥(S.hom_congruence_of_trace_nondegenerate j)) := by
  have key : ∀ m : ℕ, j + m + 1 ≤ S.sum_nat_abs_coeff_le →
      stage_map_admissible S (j + m + 1) j (S.iterated_transition_1 j (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro hm C₀ hC₀ h_loc_230 parameter_pos_1
      obtain ⟨C', hC', hgen, hfr⟩ :=
        S.successor_irreducible_component_property hN (j + 0) (by omega) C₀ hC₀ h_loc_230 parameter_pos_1
      have hnot := S.generic_point_not_mem_stage_support (j + 0) C' hC' hfr
        ((S.stage_transition (j + 0)).base h_loc_230) hgen
      have polynomial_estimate_of_embedding_weights : (S.stage_morphism (j + 0)).base ((S.stage_transition (j + 0)).base h_loc_230)
          = (S.transition_morphism (j + 0)).base ((S.stage_morphism (j + 0 + 1)).base h_loc_230) := by
        have h2 : (S.stage_transition (j + 0) ≫ S.stage_morphism (j + 0)).base h_loc_230
            = (S.stage_morphism (j + 0 + 1) ≫ S.transition_morphism (j + 0)).base h_loc_230 := by
          rw [S.transition_comp_stage (j + 0)]
        exact h2
      rw [S.tower_map_succ_1 j 0, S.tower_map_zero, Category.comp_id, ← polynomial_estimate_of_embedding_weights]
      exact hnot
    | succ p ih =>
      intro hm
      have hw : stage_map_compatible S (j + (p + 1)) j (S.iterated_transition_1 j (p + 1)) :=
        trace_condition_of_nondegenerate S (j + p + 1) j
          (S.iterated_transition_1 j (p + 1)) (ih (by omega))
      exact trace_condition_transition S hN (j + (p + 1)) j (by omega)
        (S.iterated_transition_1 j (p + 1)) hw
  exact key n hjn C hC η hη

end AffineSchemeModel

end SchemeGeometry_7

end
