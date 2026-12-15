import Mathlib
import R.SchemeResolutionProperty_M25534
import R.TransitionIsBlowup_M98547
import R.QuasiCompactIdealInclusion_M43716
import R.ComapVanishingIdeal_M89764
import R.MemOrderAtLeastLocus_M29553
import R.AffineTargetData_M21731
import R.MemSupportComapOfMemSupport_M17658
import R.SupportComapEqPreimage_M12810
import R.ReducedAffineComparison_M91866
import R.IdealSheafLocusRules_M27196
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.CubicSplittingHeightTransfer_M17238
import R.SmoothPushforward_M01475
import R.SchemeTowerOver_M88987
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StageIsClosedEmbedding_M69250
import R.StageStructureEq_M37177
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem comp_base_apply_1 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

namespace AffineSchemeModel

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]

def chart_good_locus (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) : ∀ (i : ℕ), ↥(S.hom_congruence_of_trace_nondegenerate i) → Prop
  | 0 => fun _ => True
  | (i + 1) => fun x =>
      (S.transition_morphism i).base x ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) ∧
        chart_good_locus S i ((S.transition_morphism i).base x)

@[simp] theorem chart_good_locus_zero (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (x : ↥(S.hom_congruence_of_trace_nondegenerate 0)) : S.chart_good_locus 0 x := trivial

@[simp] theorem chart_good_locus_succ_iff (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (i : ℕ) (x : ↥(S.hom_congruence_of_trace_nondegenerate (i + 1))) :
    S.chart_good_locus (i + 1) x ↔
      ((S.transition_morphism i).base x ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) ∧
        S.chart_good_locus i ((S.transition_morphism i).base x)) :=
  Iff.rfl

private theorem tower_component_induction [AlgebraicGeometry.IsReduced Y]
    (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex)
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j)) :
    ∀ (i : ℕ), i ≤ S.sum_nat_abs_coeff_le → ∀ C : Set ↥(S.indexed_scheme i),
      C ∈ irreducibleComponents ↥(S.indexed_scheme i) →
      ∀ ξ : ↥(S.indexed_scheme i), IsGenericPoint ξ C →
      S.chart_good_locus i ((S.stage_morphism i).base ξ) := by
  intro i
  induction i with
  | zero =>
    intro _ _ _ _ _
    exact S.chart_good_locus_zero _
  | succ i ih =>
    intro hi C hC ξ hξ
    have hi' : i < S.sum_nat_abs_coeff_le := Nat.lt_of_succ_le hi
    obtain ⟨C', hC', complex_coordinates, hfr⟩ := S.successor_irreducible_component_property hN i hi' C hC ξ hξ
    have key : (S.stage_morphism i).base ((S.stage_transition i).base ξ)
        = (S.transition_morphism i).base ((S.stage_morphism (i + 1)).base ξ) := by
      have h : (S.stage_transition i ≫ S.stage_morphism i).base ξ
          = (S.stage_morphism (i + 1) ≫ S.transition_morphism i).base ξ := by
        rw [S.transition_comp_stage i]
      simpa using h
    refine (S.chart_good_locus_succ_iff i _).mpr ⟨?_, ?_⟩
    · rw [← key]
      exact S.generic_point_not_mem_stage_support i C' hC' hfr _ complex_coordinates
    · rw [← key]
      exact ih (Nat.le_of_succ_le hi) C' hC' _ complex_coordinates

theorem indexed_irreducible_component [AlgebraicGeometry.IsReduced Y] (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex)
    (hN : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j)) (i : ℕ) (hi : i ≤ S.sum_nat_abs_coeff_le)
    (C : Set ↥(S.indexed_scheme i)) (hC : C ∈ irreducibleComponents ↥(S.indexed_scheme i))
    (ξ : ↥(S.indexed_scheme i)) (hξ : IsGenericPoint ξ C) :
    S.chart_good_locus i ((S.stage_morphism i).base ξ) :=
  tower_component_induction S hN i hi C hC ξ hξ

theorem stage_open_morphism (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (i : ℕ) (hi : i < S.sum_nat_abs_coeff_le)
    (U : (S.hom_congruence_of_trace_nondegenerate (i + 1)).Opens)
    (hU : (U : Set ↥(S.hom_congruence_of_trace_nondegenerate (i + 1))) ⊆
      ⇑(S.transition_morphism i).base ⁻¹' ((S.stage_open_1 i : (S.hom_congruence_of_trace_nondegenerate i).Opens) : Set ↥(S.hom_congruence_of_trace_nondegenerate i))) :
    AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.transition_morphism i) := by
  have : CategoryTheory.IsIso (S.transition_morphism i ∣_ S.stage_open_1 i) :=
    S.is_iso_transition_restrict i hi
  have : AlgebraicGeometry.IsOpenImmersion (S.transition_morphism i ∣_ S.stage_open_1 i) := inferInstance
  have hle : U ≤ (TopologicalSpace.Opens.map (S.transition_morphism i).base).obj (S.stage_open_1 i) := by
    intro x hx
    exact hU hx
  have key : (S.hom_congruence_of_trace_nondegenerate (i + 1)).homOfLE hle ≫
      ((S.transition_morphism i ∣_ S.stage_open_1 i) ≫ (S.stage_open_1 i).ι) = U.ι ≫ S.transition_morphism i := by
    rw [AlgebraicGeometry.morphismRestrict_ι, ← CategoryTheory.Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  rw [← key]
  infer_instance

theorem successor_stage_point_relation (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (i : ℕ)
    (C : Set ↥(S.indexed_scheme (i + 1))) (η : ↥(S.indexed_scheme (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.indexed_scheme i)) (complex_coordinates : IsGenericPoint ((S.stage_transition i).base η) C')
    (x : ↥(S.hom_congruence_of_trace_nondegenerate (i + 1))) (hx : x ∈ ⇑(S.stage_morphism (i + 1)).base '' C) :
    (S.transition_morphism i).base x ∈ ⇑(S.stage_morphism i).base '' C' := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hcont : Continuous ⇑(S.stage_transition i).base := (S.stage_transition i).base.hom.continuous
  have h_mem_1449 : closure ({η} : Set ↥(S.indexed_scheme (i + 1))) = C := hη
  have h_loc_18842 : closure ({(S.stage_transition i).base η} : Set ↥(S.indexed_scheme i)) = C' := complex_coordinates
  have hclosed : IsClosed (⇑(S.stage_transition i).base ⁻¹' C') := by
    rw [← h_loc_18842]
    exact isClosed_closure.preimage hcont
  have hsub : C ⊆ ⇑(S.stage_transition i).base ⁻¹' C' := by
    rw [← h_mem_1449]
    refine closure_minimal ?_ hclosed
    intro z hz
    have hz' : z = η := hz
    subst hz'
    rw [Set.mem_preimage, ← h_loc_18842]
    exact subset_closure rfl
  refine ⟨(S.stage_transition i).base c, hsub hc, ?_⟩
  have key : ((S.stage_transition i) ≫ (S.stage_morphism i)).base c
      = ((S.stage_morphism (i + 1)) ≫ (S.transition_morphism i)).base c := by
    rw [S.transition_comp_stage i]
  simpa using key

private theorem specialization_of_open_embedding_on_open {X₀ X₁ : Scheme.{u}}
    (π : X₁ ⟶ X₀) (V : X₁.Opens)
    (h_loc_10754 : Topology.IsOpenEmbedding ⇑(V.ι ≫ π).base)
    {x y : ↥X₁} (hx : x ∈ V) (hy : y ∈ V)
    (h : π.base x ∈ closure ({π.base y} : Set ↥X₀)) :
    x ∈ closure ({y} : Set ↥X₁) := by
  have hvx : V.ι.base (⟨x, hx⟩ : ↥V) = x := rfl
  have hvy : V.ι.base (⟨y, hy⟩ : ↥V) = y := rfl
  have h' : (V.ι ≫ π).base (⟨y, hy⟩ : ↥V) ⤳ (V.ι ≫ π).base (⟨x, hx⟩ : ↥V) := by
    rw [comp_base_apply_1 V.ι π (⟨x, hx⟩ : ↥V), comp_base_apply_1 V.ι π (⟨y, hy⟩ : ↥V), hvx, hvy]
    exact specializes_iff_mem_closure.mpr h
  have hspec : (⟨y, hy⟩ : ↥V) ⤳ (⟨x, hx⟩ : ↥V) := h_loc_10754.isInducing.specializes_iff.mp h'
  have hfin := hspec.map V.ι.base.hom.continuous
  rw [hvx, hvy] at hfin
  exact specializes_iff_mem_closure.mp hfin

private theorem generic_point_under_tower_step [AlgebraicGeometry.IsReduced Y]
    (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex) (i : ℕ) (hi : i < S.sum_nat_abs_coeff_le)
    (C : Set ↥(S.indexed_scheme (i + 1))) (η : ↥(S.indexed_scheme (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.indexed_scheme i)) (complex_coordinates : IsGenericPoint ((S.stage_transition i).base η) C')
    (x : ↥(S.hom_congruence_of_trace_nondegenerate (i + 1)))
    (hx : (S.transition_morphism i).base x ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)))
    (hmem : (S.transition_morphism i).base x ∈ ⇑(S.stage_morphism i).base '' C') :
    x ∈ ⇑(S.stage_morphism (i + 1)).base '' C := by
  have h_loc_23224 : IsGenericPoint ((S.stage_morphism (i + 1)).base η) (⇑(S.stage_morphism (i + 1)).base '' C) :=
    SchemeGeometry_7.generic_point_image_closed_embedding (S.stage_is_closed_embedding (i + 1)) hη
  have h_loc_8296 : IsGenericPoint ((S.stage_morphism i).base ((S.stage_transition i).base η))
      (⇑(S.stage_morphism i).base '' C') :=
    SchemeGeometry_7.generic_point_image_closed_embedding (S.stage_is_closed_embedding i) complex_coordinates
  have h_loc_25242 : closure ({(S.stage_morphism (i + 1)).base η} : Set ↥(S.hom_congruence_of_trace_nondegenerate (i + 1)))
      = ⇑(S.stage_morphism (i + 1)).base '' C := h_loc_23224
  have h_loc_17293 : closure ({(S.stage_morphism i).base ((S.stage_transition i).base η)} : Set ↥(S.hom_congruence_of_trace_nondegenerate i))
      = ⇑(S.stage_morphism i).base '' C' := h_loc_8296
  have key : (S.stage_morphism i).base ((S.stage_transition i).base η)
      = (S.transition_morphism i).base ((S.stage_morphism (i + 1)).base η) := by
    have h : (S.stage_transition i ≫ S.stage_morphism i).base η
        = (S.stage_morphism (i + 1) ≫ S.transition_morphism i).base η := by
      rw [S.transition_comp_stage i]
    simpa using h
  have h_loc_407 : (S.transition_morphism i).base x ∈
      closure ({(S.transition_morphism i).base ((S.stage_morphism (i + 1)).base η)} : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
    rw [← key, h_loc_17293]
    exact hmem
  have hy₀ : (S.transition_morphism i).base ((S.stage_morphism (i + 1)).base η) ∉
      ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
    intro h_mem_2405
    exact hx (closure_minimal (Set.singleton_subset_iff.mpr h_mem_2405)
      ((S.stage_ideal_sheaf_2 i).support).2 h_loc_407)
  obtain ⟨V, h_arg_13208⟩ : ∃ V : (S.hom_congruence_of_trace_nondegenerate (i + 1)).Opens,
      V = (TopologicalSpace.Opens.map (S.transition_morphism i).base).obj (S.stage_open_1 i) := ⟨_, rfl⟩
  have h_loc_1727 : (V : Set ↥(S.hom_congruence_of_trace_nondegenerate (i + 1))) ⊆
      ⇑(S.transition_morphism i).base ⁻¹'
        ((S.stage_open_1 i : (S.hom_congruence_of_trace_nondegenerate i).Opens) : Set ↥(S.hom_congruence_of_trace_nondegenerate i)) := by
    rw [h_arg_13208]
    intro y hy
    exact hy
  have h_loc_16264 : AlgebraicGeometry.IsOpenImmersion (V.ι ≫ S.transition_morphism i) :=
    S.stage_open_morphism i hi V h_loc_1727
  have hxV : x ∈ V := by
    rw [h_arg_13208]
    exact hx
  have hyV : (S.stage_morphism (i + 1)).base η ∈ V := by
    rw [h_arg_13208]
    exact hy₀
  have h_loc_3471 := specialization_of_open_embedding_on_open (S.transition_morphism i) V
    (V.ι ≫ S.transition_morphism i).isOpenEmbedding hxV hyV h_loc_407
  rw [← h_loc_25242]
  exact h_loc_3471

theorem successor_stage_generic_point [AlgebraicGeometry.IsReduced Y]
    (S : AffineSchemeModel k Y self_adjoint_lie_projection_reindex)
    (h_loc_21871 : ∀ j ≤ S.sum_nat_abs_coeff_le, AlgebraicGeometry.IsNoetherian (S.hom_congruence_of_trace_nondegenerate j)) (i : ℕ) (hi : i < S.sum_nat_abs_coeff_le)
    (C : Set ↥(S.indexed_scheme (i + 1))) (η : ↥(S.indexed_scheme (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.indexed_scheme i)) (complex_coordinates : IsGenericPoint ((S.stage_transition i).base η) C')
    (x : ↥(S.hom_congruence_of_trace_nondegenerate (i + 1)))
    (hx : (S.transition_morphism i).base x ∉ ((S.stage_ideal_sheaf_2 i).support : Set ↥(S.hom_congruence_of_trace_nondegenerate i))) :
    ((S.transition_morphism i).base x ∈ ⇑(S.stage_morphism i).base '' C') ↔ (x ∈ ⇑(S.stage_morphism (i + 1)).base '' C) := by
  constructor
  · intro hmem
    exact generic_point_under_tower_step S i hi C η hη C' complex_coordinates x hx hmem
  · intro hxC
    exact successor_stage_point_relation S i C η hη C' complex_coordinates x hxC

end AffineSchemeModel

namespace dual_number_valuation_condition

theorem mem_support_of_mem_comap_support_1 {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData)
    (x : ↥X) (hx : x ∈ ((I.comap f).support : Set ↥X)) :
    f.base x ∈ (I.support : Set ↥Z) := by
  rw [SchemeGeometry_7.support_comap_eq_preimage_3] at hx
  exact hx

def canonical_scheme_ideal_data : scheme_ideal_data.{u} :=
  fun _ T => Scheme.IdealSheafData.vanishingIdeal T

private theorem preimage_eq_of_inter_eq {W : Scheme.{u}} {Z₁ Z₂ : TopologicalSpace.Closeds ↥W}
    {U : W.Opens} (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    {A : Type u} (g : A → ↥W) (hg : ∀ a, g a ∈ (U : Set ↥W)) :
    g ⁻¹' (Z₁ : Set ↥W) = g ⁻¹' (Z₂ : Set ↥W) := by
  ext a
  constructor
  · intro ha
    have h2 : g a ∈ (Z₁ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [h] at h2
    exact h2.1
  · intro ha
    have h2 : g a ∈ (Z₂ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [← h] at h2
    exact h2.1

private theorem vanishing_ideal_sections_eq_of_inter_eq {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens)
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    (V : W.affineOpens) (hV : (V.1 : Set ↥W) ⊆ (U : Set ↥W)) :
    (Scheme.IdealSheafData.vanishingIdeal Z₁).ideal V
      = (Scheme.IdealSheafData.vanishingIdeal Z₂).ideal V := by
  have hg : ∀ a, (V.2.fromSpec).base a ∈ (U : Set ↥W) := by
    intro a
    have ha : (V.2.fromSpec).base a ∈ (V.1 : Set ↥W) := by
      rw [← IsAffineOpen.range_fromSpec V.2]
      exact Set.mem_range_self a
    exact hV ha
  exact congrArg PrimeSpectrum.vanishingIdeal
    (preimage_eq_of_inter_eq h (fun a => (V.2.fromSpec).base a) hg)

theorem vanishing_ideal_relation_at_point {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens) (x : ↥W) (hx : x ∈ (U : Set ↥W))
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W)) :
    ideal_sheaf_relation_at (Scheme.IdealSheafData.vanishingIdeal Z₁)
      (Scheme.IdealSheafData.vanishingIdeal Z₂) x := by
  refine (ideal_relation_iff_local_eq _ _ _).mpr ⟨U, hx, ?_⟩
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  refine congrArg _ ?_
  refine vanishing_ideal_sections_eq_of_inter_eq Z₁ Z₂ U h _ ?_
  intro y hy
  obtain ⟨z, -, rfl⟩ := hy
  exact z.2

private theorem comap_eq_comap_mul_of_left_top {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (P Q : Ideal B) (hP : Ideal.comap φ P = ⊤) :
    Ideal.comap φ Q = Ideal.comap φ (P * Q) := by
  have h1 : (1 : A) ∈ Ideal.comap φ P := by
    rw [hP]
    exact Submodule.mem_top
  have h2 : φ (1 : A) ∈ P := Ideal.mem_comap.mp h1
  rw [map_one] at h2
  have h_ne_181 : P = ⊤ := Submodule.eq_top_iff'.mpr fun x => by
    simpa using Ideal.mul_mem_left P x h2
  rw [h_ne_181, ← Ideal.one_eq_top, one_mul]

theorem comap_eq_on_trivial_open {X Z : Scheme.{u}} (f : X ⟶ Z) (U : X.Opens)
    (I J : X.IdealSheafData) (K : Z.IdealSheafData)
    (hmul : I * J = K.comap f) (hI : I.comap U.ι = ⊤) :
    J.comap U.ι = K.comap (U.ι ≫ f) := by
  have hcomp : K.comap (U.ι ≫ f) = (K.comap f).comap U.ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [hcomp, ← hmul]
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J U.ι V,
    AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (I * J) U.ι V]
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  refine comap_eq_comap_mul_of_left_top _ _ _ ?_
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I U.ι V, hI]
  simp

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
  [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]

omit [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] in
theorem assembled_scheme_noetherian (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u}) :
    ∀ i ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le,
      AlgebraicGeometry.IsNoetherian ((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i) :=
  fun i hi => (D.assemble_scheme_data A).stage_is_noetherian i hi

private theorem affine_target_boundary_membership (D : AffineTargetData k Y self_adjoint_lie_projection_reindex)
    (A : scheme_data_type.{u}) :
    ∀ (i : ℕ), i ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le →
      ∀ E : ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).extend_by_product i).IdealSheafData,
        E ∈ (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).boundary i →
        ∀ x : ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i),
          x ∈ (E.support : Set ↥((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).extend_by_product i)) →
          ¬ (D.assemble_scheme_data A).chart_good_locus i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x hx nonvanishing_on_closed_ball_of_frequently
      rw [(affine_target_construction k Y self_adjoint_lie_projection_reindex D A).boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx nonvanishing_on_closed_ball_of_frequently
      have hilt : i < (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).length := hi
      rw [(affine_target_construction k Y self_adjoint_lie_projection_reindex D A).affine_embedding_stage_property_2 i hilt, List.mem_append] at hE
      have h_loc_19099 := ((D.assemble_scheme_data A).chart_good_locus_succ_iff i x).mp nonvanishing_on_closed_ball_of_frequently
      rcases hE with hE | hE
      · obtain ⟨E', hle_121, rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).transition_map i)).support :
            Set ↥((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).extend_by_product (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (SchemeGeometry_7.comap_le_transform_1
              ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).transition_map i)
              ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).center i) E') hx
        have h_mem_378 : ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).transition_map i).base x ∈
            (E'.support : Set ↥((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).extend_by_product i)) :=
          mem_support_of_mem_comap_support_1 ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).transition_map i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' hle_121 _ h_mem_378 h_loc_19099.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [(affine_target_construction k Y self_adjoint_lie_projection_reindex D A).exceptional_ideal_eq_comap i] at hx
        have h_mem_378 : ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).transition_map i).base x ∈
            (((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).center i).support :
              Set ↥((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).extend_by_product i)) :=
          mem_support_of_mem_comap_support_1 ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).transition_map i)
            ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).center i) x hx
        exact h_loc_19099.1 h_mem_378

theorem affine_target_boundary_property (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u})
    (i : ℕ) (hi : i ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le)
    (E : ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).extend_by_product i).IdealSheafData)
    (hE : E ∈ (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).boundary i)
    (x : ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i))
    (hx : x ∈ (E.support : Set ↥((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).extend_by_product i))) :
    ¬ (D.assemble_scheme_data A).chart_good_locus i x :=
  affine_target_boundary_membership D A i hi E hE x hx

private theorem scheme_hom_ker_eq {A B : Scheme.{u}} {f g : A ⟶ B}
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiCompact g] (h : f = g) :
    AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g := by
  subst h
  rfl

private theorem ker_comap_iso {W B X : Scheme.{u}} (j : W ⟶ B) (e : X ≅ B)
    [AlgebraicGeometry.QuasiCompact j] [AlgebraicGeometry.QuasiCompact (j ≫ e.inv)] :
    (AlgebraicGeometry.Scheme.Hom.ker j).comap e.hom
      = AlgebraicGeometry.Scheme.Hom.ker (j ≫ e.inv) := by
  have h2 : (j ≫ e.inv) ≫ e.hom = j := by simp
  have : AlgebraicGeometry.QuasiCompact ((j ≫ e.inv) ≫ e.hom) := by
    rw [h2]
    infer_instance
  have h3 : AlgebraicGeometry.Scheme.Hom.ker j
      = AlgebraicGeometry.Scheme.Hom.ker ((j ≫ e.inv) ≫ e.hom) := scheme_hom_ker_eq h2.symm
  rw [h3]
  exact SchemeGeometry_7.comap_kernel_comp_open_immersion (j ≫ e.inv) e.hom

private theorem radical_kernel_eq_of_reduced {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    have h_loc_1568 : (RingHom.ker
        (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1))).IsRadical := by
      rw [RingHom.ker_eq_comap_bot]
      exact Ideal.isRadical_bot.comap _
    exact le_trans (Ideal.radical_mono h1) h_loc_1568
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

private theorem radical_eq_of_reduced_source_kernel {Z W : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (I : Z.IdealSheafData) (f : W ⟶ Z)
    (h : I = AlgebraicGeometry.Scheme.Hom.ker f) : I.radical = I := by
  subst h
  exact radical_kernel_eq_of_reduced f

theorem initial_ideal_eq_vanishing [AlgebraicGeometry.IsReduced Y]
    (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u})
    (nonvanishing_on_closed_ball_of_frequently : IsClosed (Set.range ⇑((D.assemble_scheme_data A).stage_morphism 0).base)) :
    (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal 0 =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((D.assemble_scheme_data A).stage_morphism 0).base, nonvanishing_on_closed_ball_of_frequently⟩ :
          TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate 0)) := by
  have hB : (D.assemble_scheme_data A).stage_ideal_sheaf_3 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).isoZero.inv) :=
    AffineSchemeModel.image_ideal_zero (D.assemble_scheme_data A)
  have hA : (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).isoZero.inv) := by
    rw [MarkedBlowupSequence.eq_zero_of_pderiv_closed, SchemeGeometry_7.BlowupSequence_1.structure_morphism_zero]
    exact ker_comap_iso D.emb (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).isoZero
  have hsupp : (⟨Set.range ⇑((D.assemble_scheme_data A).stage_morphism 0).base, nonvanishing_on_closed_ball_of_frequently⟩ :
      TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate 0))
      = ((D.assemble_scheme_data A).stage_ideal_sheaf_3 0).support :=
    TopologicalSpace.Closeds.ext
      (Scheme.IdealSheafData.range_subschemeι ((D.assemble_scheme_data A).stage_ideal_sheaf_3 0))
  have h_loc_1568 : ((D.assemble_scheme_data A).stage_ideal_sheaf_3 0).radical = (D.assemble_scheme_data A).stage_ideal_sheaf_3 0 :=
    radical_eq_of_reduced_source_kernel ((D.assemble_scheme_data A).stage_ideal_sheaf_3 0)
      (D.emb ≫ (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).isoZero.inv) hB
  have key : Scheme.IdealSheafData.vanishingIdeal
      (⟨Set.range ⇑((D.assemble_scheme_data A).stage_morphism 0).base, nonvanishing_on_closed_ball_of_frequently⟩ :
        TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate 0))
      = (D.assemble_scheme_data A).stage_ideal_sheaf_3 0 := by
    rw [hsupp, Scheme.IdealSheafData.vanishingIdeal_support]
    exact h_loc_1568
  exact hA.trans (hB.symm.trans key.symm)

def affine_target_stage_condition (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u}) (i : ℕ) : Prop :=
  ∀ C ∈ irreducibleComponents ↥((D.assemble_scheme_data A).indexed_scheme i),
  ∀ ξ : ↥((D.assemble_scheme_data A).indexed_scheme i), IsGenericPoint ξ C →
  ∀ hC : IsClosed (⇑((D.assemble_scheme_data A).stage_morphism i).base '' C),
    ideal_sheaf_relation_at ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i)
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.assemble_scheme_data A).stage_morphism i).base '' C, hC⟩ :
            TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i)))
        (((D.assemble_scheme_data A).stage_morphism i).base ξ) ∧
      ideal_order_at ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i)
        (((D.assemble_scheme_data A).stage_morphism i).base ξ) = 1

private theorem generalization_eq_of_stalk_field {X : Scheme.{u}} (x : ↥X)
    (h_loc_7392 : IsField ↑(X.presheaf.stalk x)) (y : ↥X) (hy : y ⤳ x) : y = x := by
  have hrange : Set.range ⇑(X.fromSpecStalk x).base = {z : ↥X | z ⤳ x} := by
    rw [AlgebraicGeometry.Scheme.range_fromSpecStalk]
  have hy' : y ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact hy
  have hx' : x ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact specializes_refl x
  obtain ⟨a, ha⟩ := hy'
  obtain ⟨b, hb⟩ := hx'
  have hab : a = b := by
    let : Field ↑(X.presheaf.stalk x) := h_loc_7392.toField
    have key : ∀ p q : PrimeSpectrum ↑(X.presheaf.stalk x), p = q := fun p q =>
      Subsingleton.elim p q
    exact key a b
  exact ha.symm.trans ((congrArg (fun t => (X.fromSpecStalk x).base t) hab).trans hb)

private theorem closure_mem_components_of_maximal_generalization {X : Scheme.{u}} (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) :
    closure ({x} : Set ↥X) ∈ irreducibleComponents ↥X := by
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro S hS hsub
  obtain ⟨y, hy⟩ := QuasiSober.sober hS.closure isClosed_closure
  have hy2 : closure ({y} : Set ↥X) = closure S := hy
  have hxS : x ∈ closure S := subset_closure (hsub (subset_closure rfl))
  have hyx : y = x := by
    refine h y (specializes_iff_mem_closure.mpr ?_)
    rw [hy2]
    exact hxS
  rw [hyx] at hy2
  rw [hy2]
  exact subset_closure

private theorem iso_preserves_maximal_generalization {X B : Scheme.{u}} (e : X ≅ B) (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) (w : ↥B) (hw : w ⤳ e.hom.base x) :
    w = e.hom.base x := by
  have hcont : Continuous ⇑e.inv.base := e.inv.base.hom.continuous
  have h1 : e.inv.base w ⤳ e.inv.base (e.hom.base x) := hw.map hcont
  have h2 : e.inv.base (e.hom.base x) = x := by
    rw [← comp_base_apply_1 e.hom e.inv x, e.hom_inv_id]
    simp
  rw [h2] at h1
  have h3 := h _ h1
  have h4 : e.hom.base (e.inv.base w) = w := by
    rw [← comp_base_apply_1 e.inv e.hom w, e.inv_hom_id]
    simp
  rw [← h4, h3]

private theorem reduced_affine_target_components {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u})
    (ξ : ↥((D.assemble_scheme_data A).indexed_scheme 0)) :
    ¬ IsField ↑(((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate 0).presheaf.stalk
      (((D.assemble_scheme_data A).stage_morphism 0).base ξ)) := by
  intro h_loc_7392
  have hB : (D.assemble_scheme_data A).stage_ideal_sheaf_3 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).isoZero.inv) :=
    AffineSchemeModel.image_ideal_zero (D.assemble_scheme_data A)
  have hcomap : (AlgebraicGeometry.Scheme.Hom.ker D.emb).comap
        (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).isoZero.hom
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).isoZero.inv) :=
    ker_comap_iso D.emb (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).isoZero
  have h_mem_1123 : ((D.assemble_scheme_data A).stage_morphism 0).base ξ ∈
      ((((D.assemble_scheme_data A).stage_ideal_sheaf_3 0).support) : Set ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate 0)) := by
    rw [← Scheme.IdealSheafData.range_subschemeι ((D.assemble_scheme_data A).stage_ideal_sheaf_3 0)]
    exact ⟨ξ, rfl⟩
  have hz : (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).isoZero.hom.base
        (((D.assemble_scheme_data A).stage_morphism 0).base ξ)
      ∈ ((AlgebraicGeometry.Scheme.Hom.ker D.emb).support : Set ↥D.base_scheme) := by
    refine mem_support_of_mem_comap_support_1 (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).isoZero.hom
      (AlgebraicGeometry.Scheme.Hom.ker D.emb) _ ?_
    rw [hcomap, ← hB]
    exact h_mem_1123
  have h_loc_53 : ∀ y, y ⤳ ((D.assemble_scheme_data A).stage_morphism 0).base ξ
      → y = ((D.assemble_scheme_data A).stage_morphism 0).base ξ :=
    fun y hy => generalization_eq_of_stalk_field _ h_loc_7392 y hy
  have hcomp := closure_mem_components_of_maximal_generalization
    ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).isoZero.hom.base (((D.assemble_scheme_data A).stage_morphism 0).base ξ))
    (iso_preserves_maximal_generalization (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).isoZero
      (((D.assemble_scheme_data A).stage_morphism 0).base ξ) h_loc_53)
  exact D.scheme_witness_spec _ hcomp
    (closure_minimal (Set.singleton_subset_iff.mpr hz)
      (AlgebraicGeometry.Scheme.Hom.ker D.emb).support.2)

private theorem reduced_affine_target_generic_points {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u}) :
    affine_target_stage_condition D A 0 := by
  classical
  intro C hC ξ hξ h_subset_110
  have : AlgebraicGeometry.IsLocallyNoetherian ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).extend_by_product 0) :=
    ((D.assemble_scheme_data A).stage_is_noetherian 0 (Nat.zero_le _)).toIsLocallyNoetherian
  have : TopologicalSpace.NoetherianSpace ↥((D.assemble_scheme_data A).indexed_scheme 0) :=
    (D.assemble_scheme_data A).noetherian_space_indexed_scheme (assembled_scheme_noetherian D A) 0
      (Nat.zero_le _)
  have h_loc_6245 := (D.assemble_scheme_data A).stage_is_closed_embedding 0
  have h_loc_21302 : IsClosed (Set.range ⇑((D.assemble_scheme_data A).stage_morphism 0).base) := h_loc_6245.isClosed_range
  have h_loc_11899 := initial_ideal_eq_vanishing D A h_loc_21302
  set CoprimeTripleSequence : Set ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate 0) :=
    ⋃ C'' ∈ (irreducibleComponents ↥((D.assemble_scheme_data A).indexed_scheme 0) \ {C}),
      ⇑((D.assemble_scheme_data A).stage_morphism 0).base '' C'' with h_arg_6243
  have hfin : (irreducibleComponents ↥((D.assemble_scheme_data A).indexed_scheme 0) \ {C}).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
  have h_loc_23099 : IsClosed CoprimeTripleSequence := by
    rw [h_arg_6243]
    exact hfin.isClosed_biUnion (fun C'' hC'' =>
      h_loc_6245.isClosedMap _ (isClosed_of_mem_irreducibleComponents C'' hC''.1))
  have hxU : ((D.assemble_scheme_data A).stage_morphism 0).base ξ ∈ CoprimeTripleSequenceᶜ := by
    intro hmem
    rw [h_arg_6243] at hmem
    obtain ⟨C'', h_arg_2530, hxim⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨z, h_arg_10346, hz⟩ := hxim
    have h_loc_15105 : z = ξ := h_loc_6245.injective hz
    subst h_loc_15105
    have hsub : C ⊆ C'' := by
      rw [← hξ.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr h_arg_10346)
        (isClosed_of_mem_irreducibleComponents C'' h_arg_2530.1)
    exact h_arg_2530.2 (subset_antisymm (hC.2 h_arg_2530.1.1 hsub) hsub)
  have h_exists_36 : (Set.range ⇑((D.assemble_scheme_data A).stage_morphism 0).base) ∩ CoprimeTripleSequenceᶜ
      = (⇑((D.assemble_scheme_data A).stage_morphism 0).base '' C) ∩ CoprimeTripleSequenceᶜ := by
    ext y
    constructor
    · rintro ⟨⟨z, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      by_cases hz : z ∈ C
      · exact ⟨z, hz, rfl⟩
      · refine absurd ?_ hy
        rw [h_arg_6243]
        refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents z, ?_⟩
          ⟨z, mem_irreducibleComponent, rfl⟩
        intro h
        exact hz (h ▸ mem_irreducibleComponent)
    · rintro ⟨⟨z, hzC, rfl⟩, hy⟩
      exact ⟨⟨z, rfl⟩, hy⟩
  have hgen : IsGenericPoint (((D.assemble_scheme_data A).stage_morphism 0).base ξ)
      (⇑((D.assemble_scheme_data A).stage_morphism 0).base '' C) :=
    SchemeGeometry_7.generic_point_image_closed_embedding h_loc_6245 hξ
  have hmax : Maximal (fun s => IsIrreducible s ∧
      s ⊆ (Set.range ⇑((D.assemble_scheme_data A).stage_morphism 0).base))
      (⇑((D.assemble_scheme_data A).stage_morphism 0).base '' C) := by
    constructor
    · exact ⟨hC.1.image _ h_loc_6245.continuous.continuousOn, Set.image_subset_range _ _⟩
    · rintro b ⟨h_arg_1023, h_loc_19016⟩ hsub y hy
      have hpre : IsIrreducible (⇑((D.assemble_scheme_data A).stage_morphism 0).base ⁻¹' b) :=
        SchemeGeometry_7.irreducible_preimage_of_embedding h_loc_6245.isEmbedding h_arg_1023 h_loc_19016
      have h_subset_78 : C ⊆ ⇑((D.assemble_scheme_data A).stage_morphism 0).base ⁻¹' b :=
        fun z hz => hsub ⟨z, hz, rfl⟩
      have hle := hC.2 hpre h_subset_78
      obtain ⟨z, rfl⟩ := h_loc_19016 hy
      exact ⟨z, hle hy, rfl⟩
  have h_loc_7392 := reduced_affine_target_components D A ξ
  refine ⟨?_, ?_⟩
  · rw [h_loc_11899]
    exact vanishing_ideal_relation_at_point _ _ ⟨CoprimeTripleSequenceᶜ, h_loc_23099.isOpen_compl⟩ _ hxU h_exists_36
  · rw [h_loc_11899]
    exact SchemeGeometry_7.order_at_generic_point _ _ _ hmax hgen h_loc_7392

private theorem reduced_affine_target_kernel {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u})
    (i : ℕ) (hi : i + 1 ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le) (ih : affine_target_stage_condition D A i) :
    affine_target_stage_condition D A (i + 1) := by
  classical
  intro C hC η h_arg_9657 h_subset_110
  have hN := assembled_scheme_noetherian D A
  have hi' : i < (D.assemble_scheme_data A).sum_nat_abs_coeff_le := Nat.lt_of_succ_le hi
  have hilt : i < (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).length := hi'
  obtain ⟨C', h_arg_14236, complex_coordinates, hfr⟩ :=
    (D.assemble_scheme_data A).successor_irreducible_component_property hN i hi' C hC η h_arg_9657
  have h_loc_21068 : IsClosed (⇑((D.assemble_scheme_data A).stage_morphism i).base '' C') :=
    ((D.assemble_scheme_data A).stage_is_closed_embedding i).isClosedMap _
      (isClosed_of_mem_irreducibleComponents C' h_arg_14236)
  obtain ⟨h_le_4758, h_loc_11950⟩ := ih C' h_arg_14236 _ complex_coordinates h_loc_21068
  obtain ⟨V, hxV, h_loc_21031⟩ := (ideal_relation_iff_local_eq _ _ _).mp h_le_4758
  obtain ⟨V', hV'⟩ : ∃ V' : ((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i).Opens, V' = V := ⟨V, rfl⟩
  have hlo_102 : ((D.assemble_scheme_data A).stage_morphism i).base (((D.assemble_scheme_data A).stage_transition i).base η)
      = ((D.assemble_scheme_data A).transition_morphism i).base (((D.assemble_scheme_data A).stage_morphism (i + 1)).base η) := by
    have h : ((D.assemble_scheme_data A).stage_transition i ≫ (D.assemble_scheme_data A).stage_morphism i).base η
        = ((D.assemble_scheme_data A).stage_morphism (i + 1) ≫ (D.assemble_scheme_data A).transition_morphism i).base η := by
      rw [(D.assemble_scheme_data A).transition_comp_stage i]
    simpa using h
  have hnot :=
    (D.assemble_scheme_data A).generic_point_not_mem_stage_support i C' h_arg_14236 hfr _ complex_coordinates
  have h_mem_206 : ((D.assemble_scheme_data A).stage_morphism i).base (((D.assemble_scheme_data A).stage_transition i).base η)
      ∈ V' := by
    rw [hV']; exact hxV
  have h_loc_13993 : ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i).comap V'.ι
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.assemble_scheme_data A).stage_morphism i).base '' C', h_loc_21068⟩ :
            TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i))).comap V'.ι := by
    rw [hV']; exact h_loc_21031
  obtain ⟨U, h_arg_1752⟩ : ∃ U : ((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate (i + 1)).Opens,
      U = (TopologicalSpace.Opens.map ((D.assemble_scheme_data A).transition_morphism i).base).obj
        (V' ⊓ (D.assemble_scheme_data A).stage_open_1 i) := ⟨_, rfl⟩
  have h_loc_11555 : (U : Set ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate (i + 1))) ⊆
      ⇑((D.assemble_scheme_data A).transition_morphism i).base ⁻¹'
        (((D.assemble_scheme_data A).stage_open_1 i : ((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i).Opens) :
          Set ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i)) := by
    rw [h_arg_1752]
    intro y hy
    exact hy.2
  have h_mem_1970 : ∀ y : ↥U, ((D.assemble_scheme_data A).transition_morphism i).base (U.ι.base y) ∉
      (((D.assemble_scheme_data A).stage_ideal_sheaf_2 i).support :
        Set ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i)) := by
    intro y
    exact h_loc_11555 y.2
  have hxU : ((D.assemble_scheme_data A).stage_morphism (i + 1)).base η ∈ U := by
    rw [h_arg_1752]
    have h1 : ((D.assemble_scheme_data A).transition_morphism i).base
        (((D.assemble_scheme_data A).stage_morphism (i + 1)).base η) ∈ V' := by
      rw [← hlo_102]; exact h_mem_206
    have h2 : ((D.assemble_scheme_data A).transition_morphism i).base
        (((D.assemble_scheme_data A).stage_morphism (i + 1)).base η)
        ∈ (D.assemble_scheme_data A).stage_open_1 i := by
      rw [← hlo_102]; exact hnot
    exact ⟨h1, h2⟩
  have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i) :=
    AffineSchemeModel.stage_open_morphism (D.assemble_scheme_data A) i hi' U h_loc_11555
  have h_loc_16384 : ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).exists_nonzero_poly_vanishing_on_exceptional i).comap U.ι = ⊤ := by
    refine SchemeGeometry_7.comap_open_eq_top_of_disjoint _ _ ?_
    rw [Set.disjoint_left]
    intro y hy hmem
    rw [(affine_target_construction k Y self_adjoint_lie_projection_reindex D A).exceptional_ideal_eq_comap i] at hmem
    exact absurd (mem_support_of_mem_comap_support_1
      ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).transition_map i) _ y hmem) (h_loc_11555 hy)
  have blo_104 : ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal (i + 1)).comap U.ι
      = ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i).comap
          (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i) :=
    comap_eq_on_trivial_open _ U _ _ _
      ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).boundary_index_lt_1 i hilt) h_loc_16384
  have hle : U ≤ (TopologicalSpace.Opens.map ((D.assemble_scheme_data A).transition_morphism i).base).obj V' := by
    rw [h_arg_1752]
    intro y hy
    exact hy.1
  have h_loc_9580 : ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i).comap
        (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i)
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.assemble_scheme_data A).stage_morphism i).base '' C', h_loc_21068⟩ :
            TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i))).comap
          (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i) :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_restrict_eq
      ((D.assemble_scheme_data A).transition_morphism i) V' U hle _ _ h_loc_13993
  have hLHS : (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.assemble_scheme_data A).stage_morphism i).base '' C', h_loc_21068⟩ :
          TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i))).comap
        (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i)
      = Scheme.IdealSheafData.vanishingIdeal
          (SchemeGeometry_7.closed_preimage U.ι
            (⟨⇑((D.assemble_scheme_data A).stage_morphism (i + 1)).base '' C, h_subset_110⟩ :
              TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate (i + 1)))) := by
    refine SchemeGeometry_7.vanishing_ideal_comap
      (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i) _ _ ?_
    ext y
    have hcb := comp_base_apply_1 U.ι ((D.assemble_scheme_data A).transition_morphism i) y
    have hiff := AffineSchemeModel.successor_stage_generic_point
      (D.assemble_scheme_data A) hN i hi' C η h_arg_9657 C' complex_coordinates (U.ι.base y) (h_mem_1970 y)
    constructor
    · intro hy
      have hy1 : U.ι.base y ∈ ⇑((D.assemble_scheme_data A).stage_morphism (i + 1)).base '' C := hy
      have hy2 : ((D.assemble_scheme_data A).transition_morphism i).base (U.ι.base y)
          ∈ ⇑((D.assemble_scheme_data A).stage_morphism i).base '' C' := hiff.mpr hy1
      have h_loc_18248 : (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i).base y
          ∈ ⇑((D.assemble_scheme_data A).stage_morphism i).base '' C' := by
        rw [hcb]; exact hy2
      exact h_loc_18248
    · intro hy
      have hy1 : (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i).base y
          ∈ ⇑((D.assemble_scheme_data A).stage_morphism i).base '' C' := hy
      have hy2 : ((D.assemble_scheme_data A).transition_morphism i).base (U.ι.base y)
          ∈ ⇑((D.assemble_scheme_data A).stage_morphism i).base '' C' := by
        rw [← hcb]; exact hy1
      exact hiff.mp hy2
  refine ⟨(ideal_relation_iff_local_eq _ _ _).mpr ⟨U, hxU, ?_⟩, ?_⟩
  · exact blo_104.trans (h_loc_9580.trans (hLHS.trans
      (SchemeGeometry_7.comap_vanishing_ideal U.ι
        (⟨⇑((D.assemble_scheme_data A).stage_morphism (i + 1)).base '' C, h_subset_110⟩ :
          TopologicalSpace.Closeds ↥((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate (i + 1)))).symm))
  · have e1 := SchemeGeometry_7.ideal_order_open_immersion U.ι
      ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal (i + 1))
      (⟨((D.assemble_scheme_data A).stage_morphism (i + 1)).base η, hxU⟩ : ↥U)
    have e2 := SchemeGeometry_7.ideal_order_open_immersion
      (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i) ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i)
      (⟨((D.assemble_scheme_data A).stage_morphism (i + 1)).base η, hxU⟩ : ↥U)
    have h_loc_3449 : (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i).base
        (⟨((D.assemble_scheme_data A).stage_morphism (i + 1)).base η, hxU⟩ : ↥U)
        = ((D.assemble_scheme_data A).stage_morphism i).base (((D.assemble_scheme_data A).stage_transition i).base η) := by
      rw [comp_base_apply_1 U.ι ((D.assemble_scheme_data A).transition_morphism i)
        (⟨((D.assemble_scheme_data A).stage_morphism (i + 1)).base η, hxU⟩ : ↥U)]
      exact hlo_102.symm
    calc SchemeGeometry_7.ideal_order_at ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal (i + 1))
          (((D.assemble_scheme_data A).stage_morphism (i + 1)).base η)
        = SchemeGeometry_7.ideal_order_at (((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal (i + 1)).comap U.ι)
            (⟨((D.assemble_scheme_data A).stage_morphism (i + 1)).base η, hxU⟩ : ↥U) := e1.symm
      _ = SchemeGeometry_7.ideal_order_at (((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i).comap
            (U.ι ≫ (D.assemble_scheme_data A).transition_morphism i))
            (⟨((D.assemble_scheme_data A).stage_morphism (i + 1)).base η, hxU⟩ : ↥U) := by rw [blo_104]
      _ = SchemeGeometry_7.ideal_order_at ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i)
            ((U.ι ≫ (D.assemble_scheme_data A).transition_morphism i).base
              (⟨((D.assemble_scheme_data A).stage_morphism (i + 1)).base η, hxU⟩ : ↥U)) := e2
      _ = SchemeGeometry_7.ideal_order_at ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i)
            (((D.assemble_scheme_data A).stage_morphism i).base
              (((D.assemble_scheme_data A).stage_transition i).base η)) := by rw [h_loc_3449]
      _ = 1 := h_loc_11950

private theorem reduced_affine_target_boundary {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u}) :
    ∀ i : ℕ, i ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le → affine_target_stage_condition D A i := by
  intro i
  induction i with
  | zero => intro _; exact reduced_affine_target_generic_points D A
  | succ i ih => intro hi; exact reduced_affine_target_kernel D A i hi (ih (Nat.le_of_succ_le hi))

theorem assembled_stage_condition [AlgebraicGeometry.IsReduced Y] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex)
    (A : scheme_data_type.{u}) (i : ℕ) (hi : i ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le) :
    affine_target_stage_condition D A i :=
  reduced_affine_target_boundary D A i hi

theorem affine_reduced_model_construction (A : scheme_data_type.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
      [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (i : ℕ),
      i ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le →
        TopologicalSpace.NoetherianSpace ↥((D.assemble_scheme_data A).indexed_scheme i) := by
  intro k _ _ Y _ _ self_adjoint_lie_projection_reindex _ _ D i hi
  exact (D.assemble_scheme_data A).noetherian_space_indexed_scheme (assembled_scheme_noetherian D A) i hi

theorem affine_reduced_model_components (A : scheme_data_type.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
      [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (i : ℕ),
      i ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le →
        Topology.IsClosedEmbedding ⇑((D.assemble_scheme_data A).stage_morphism i).base := by
  intro k _ _ Y _ _ self_adjoint_lie_projection_reindex _ _ D i _
  exact (D.assemble_scheme_data A).stage_is_closed_embedding i

theorem finite_type_affine_comparison (A : scheme_data_type.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
      [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (i : ℕ),
      i ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le →
      ∀ C ∈ irreducibleComponents ↥((D.assemble_scheme_data A).indexed_scheme i),
      ∀ ξ : ↥((D.assemble_scheme_data A).indexed_scheme i), IsGenericPoint ξ C →
      ∀ E ∈ (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).boundary i,
        ((D.assemble_scheme_data A).stage_morphism i).base ξ ∉
          (E.support : Set ↥((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).extend_by_product i)) := by
  intro k _ _ Y _ _ self_adjoint_lie_projection_reindex _ _ D i hi C hC ξ hξ E hE hx
  exact affine_target_boundary_property D A i hi E hE _ hx
    (AffineSchemeModel.indexed_irreducible_component (D.assemble_scheme_data A)
      (assembled_scheme_noetherian D A) i hi C hC ξ hξ)

theorem affine_reduced_model_boundary (A : scheme_data_type.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
      [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex] (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (i : ℕ),
      i ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le →
      ∀ C ∈ irreducibleComponents ↥((D.assemble_scheme_data A).indexed_scheme i),
      ∀ ξ : ↥((D.assemble_scheme_data A).indexed_scheme i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.assemble_scheme_data A).stage_morphism i).base '' C),
        ideal_sheaf_relation_at ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i)
            (canonical_scheme_ideal_data ((D.assemble_scheme_data A).hom_congruence_of_trace_nondegenerate i)
              ⟨⇑((D.assemble_scheme_data A).stage_morphism i).base '' C, hC⟩)
            (((D.assemble_scheme_data A).stage_morphism i).base ξ) ∧
          ideal_order_at ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).ideal i)
            (((D.assemble_scheme_data A).stage_morphism i).base ξ) = 1 := by
  intro k _ _ Y _ _ self_adjoint_lie_projection_reindex _ _ D i hi C hC ξ hξ h_subset_110
  exact assembled_stage_condition D A i hi C hC ξ hξ h_subset_110

theorem reduced_affine_comparison (A : scheme_data_type.{u}) :
    ReducedAffineComparison canonical_scheme_ideal_data A :=
  { noetherian_space_indexed_scheme := affine_reduced_model_construction A
    stage_is_closed_embedding := affine_reduced_model_components A
    scheme_mem_eq := finite_type_affine_comparison A
    scheme_mem_compatibility := affine_reduced_model_boundary A }

theorem assembled_model_component_boundary [AlgebraicGeometry.IsReduced Y]
    (D : AffineTargetData k Y self_adjoint_lie_projection_reindex) (A : scheme_data_type.{u}) (i : ℕ) (hi : i ≤ (D.assemble_scheme_data A).sum_nat_abs_coeff_le)
    (C : Set ↥((D.assemble_scheme_data A).indexed_scheme i))
    (hC : C ∈ irreducibleComponents ↥((D.assemble_scheme_data A).indexed_scheme i))
    (E : ((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).extend_by_product i).IdealSheafData)
    (hE : E ∈ (affine_target_construction k Y self_adjoint_lie_projection_reindex D A).boundary i) :
    ¬ (⇑((D.assemble_scheme_data A).stage_morphism i).base '' C ⊆
        (E.support : Set ↥((affine_target_construction k Y self_adjoint_lie_projection_reindex D A).extend_by_product i))) := by
  intro hsub
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  exact finite_type_affine_comparison A k Y self_adjoint_lie_projection_reindex D i hi C hC ξ hξ E hE
    (hsub ⟨ξ, hξ.mem, rfl⟩)

end dual_number_valuation_condition

end SchemeGeometry_7

end
