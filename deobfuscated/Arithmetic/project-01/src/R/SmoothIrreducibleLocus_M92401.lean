import Mathlib
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.SupportComapEqPreimage_M12810
import R.IdealSheafLocusRules_M27196
import R.MarkedIdealReductionOfTwoLe_M44920

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7.dual_number_valuation_condition

structure ClosedLocusPointData (W : Scheme.{u}) where
  S : Set ↥W
  hermitian_pairing_eq_twice_norm_sq : ↥W
  pt : ↥W
  is_closed_1 : IsClosed S
  irreducible_1 : IsIrreducible S
  is_generic_point : IsGenericPoint hermitian_pairing_eq_twice_norm_sq S
  point_mem : pt ∈ S

structure SmoothIrreducibleLocus (V : scheme_ideal_data.{u}) : Prop where
  scheme_field_eq_one : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)), Smooth p →
      ∀ T : Closeds ↥W, IsIrreducible (T : Set ↥W) →
      Smooth ((V W T).subschemeι ≫ p) →
      (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ (T : Set ↥W)) →
      ∀ x ∈ (T : Set ↥W), ideal_order_at (V W T) x = 1
  scheme_field_eq : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens), Smooth p → Smooth (U.ι ≫ p)
  scheme_ideal_eq : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData),
      ideal_sheaf_over_field_condition (U.ι ≫ p) H →
      ∀ (T : Closeds ↥W) (S : Closeds ↥(H.subscheme)),
        (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
        (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
        Smooth ((V W T).subschemeι ≫ p) →
        Smooth ((V H.subscheme S).subschemeι ≫ (H.subschemeι ≫ (U.ι ≫ p)))
  scheme_field_identity : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (T : Closeds ↥W)
      (S : Closeds ↥(U.toScheme)),
      (S : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      Smooth ((V W T).subschemeι ≫ p) →
      Smooth ((V U.toScheme S).subschemeι ≫ (U.ι ≫ p))

def admissible_center (V : scheme_ideal_data.{u}) {k : Type u} [Field k] [CharZero k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) : Prop :=
  ∀ C : ClosedLocusPointData W, Smooth p → m = 1 →
    Smooth ((V W ⟨C.S, C.is_closed_1⟩).subschemeι ≫ p) →
    (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S) →
    C.hermitian_pairing_eq_twice_norm_sq ∉ (Z.support : Set ↥W) →
    Disjoint C.S Mem →
    (∀ x ∈ C.S, ideal_sheaf_relation_at I (V W ⟨C.S, C.is_closed_1⟩) x) →
    C.pt ∈ (Z.support : Set ↥W) → False

theorem subset_support_of_local_relation {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    (W : Scheme.{u}) (N : W.IdealSheafData) (T : Set ↥W) (hT : IsClosed T)
    (h_loc_19329 : ∀ x ∈ T, ideal_sheaf_relation_at N (V W ⟨T, hT⟩) x) :
    T ⊆ (N.support : Set ↥W) := by
  intro x hx
  rw [support_iff_of_stalk_relation hV (h_loc_19329 x hx), hV.closed_subset_condition W ⟨T, hT⟩]
  exact hx

private theorem component_avoidance_restrict_open {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    (W : Scheme.{u}) (U : W.Opens) (T : Set ↥W) (hT : IsClosed T)
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ T) :
    ∀ E ∈ irreducibleComponents ↥(U.toScheme), ¬ E ⊆ U.ι.base ⁻¹' T := by
  intro E hE hsub
  have h_irred_16 : IsIrreducible E := hE.1
  have hrange := hV.range_ι W U
  have hcont : Continuous ⇑U.ι.base := (hV.is_embedding_open_inclusion W U).continuous
  have h_mem_1970 : ∀ y : ↥(U.toScheme), U.ι.base y ∈ (U : Set ↥W) := by
    intro y
    rw [← hrange]
    exact Set.mem_range_self y
  obtain ⟨frame_residual, hy0⟩ := h_irred_16.nonempty
  have h_loc_2541 : IsIrreducible (U.ι.base '' E) := h_irred_16.image _ hcont.continuousOn
  obtain ⟨hypersurface_coefficient_family, h_arg_9383, h_le_1240, h_arg_8362⟩ :=
    exists_preirreducible (closure (U.ι.base '' E)) h_loc_2541.closure.2
  have h_irred_2 : IsIrreducible hypersurface_coefficient_family := ⟨h_loc_2541.closure.1.mono h_le_1240, h_arg_9383⟩
  have h_mem_616 : hypersurface_coefficient_family ∈ irreducibleComponents ↥W :=
    ⟨h_irred_2, fun u hu h_loc_8499 => (h_arg_8362 u hu.2 h_loc_8499).le⟩
  have h_subset_72 : E ⊆ U.ι.base ⁻¹' hypersurface_coefficient_family := by
    intro y hy
    exact h_le_1240 (subset_closure ⟨y, hy, rfl⟩)
  have hZU : (hypersurface_coefficient_family ∩ (U : Set ↥W)).Nonempty := ⟨U.ι.base frame_residual, h_subset_72 hy0, h_mem_1970 frame_residual⟩
  have h_irred_6 : IsIrreducible (hypersurface_coefficient_family ∩ (U : Set ↥W)) :=
    SchemeGeometry_7.irreducible_inter_open_1 h_irred_2 (hV.is_open_coe W U) hZU
  have h_loc_7582 : (hypersurface_coefficient_family ∩ (U : Set ↥W)) ⊆ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact Set.inter_subset_right
  have hPirr : IsIrreducible (U.ι.base ⁻¹' (hypersurface_coefficient_family ∩ (U : Set ↥W))) :=
    SchemeGeometry_7.irreducible_preimage_of_embedding (hV.is_embedding_open_inclusion W U) h_irred_6 h_loc_7582
  have h_loc_19951 : U.ι.base ⁻¹' (hypersurface_coefficient_family ∩ (U : Set ↥W)) = U.ι.base ⁻¹' hypersurface_coefficient_family := by
    ext y
    constructor
    · intro hy
      exact hy.1
    · intro hy
      exact ⟨hy, h_mem_1970 y⟩
  rw [h_loc_19951] at hPirr
  have h_ne_zero_828 : U.ι.base ⁻¹' hypersurface_coefficient_family ⊆ E := hE.2 hPirr h_subset_72
  have hZT : hypersurface_coefficient_family ∩ (U : Set ↥W) ⊆ T := by
    rintro x ⟨h_loc_21712, hxU⟩
    rw [← hrange] at hxU
    obtain ⟨y, rfl⟩ := hxU
    exact hsub (h_ne_zero_828 h_loc_21712)
  have h_mem_1063 : IsClosed hypersurface_coefficient_family := isClosed_of_mem_irreducibleComponents hypersurface_coefficient_family h_mem_616
  refine hcomp hypersurface_coefficient_family h_mem_616 ?_
  rw [← SchemeGeometry_7.closure_inter_open_eq h_mem_1063 h_irred_2 (hV.is_open_coe W U) hZU]
  exact closure_minimal hZT hT

private theorem smooth_closed_locus_point {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    (hG : SmoothIrreducibleLocus V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} (C : ClosedLocusPointData W)
    (hp : Smooth p)
    (eval2_smul_of_is_homogeneous : Smooth ((V W ⟨C.S, C.is_closed_1⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (h_loc_19329 : ∀ x ∈ C.S, ideal_sheaf_relation_at I (V W ⟨C.S, C.is_closed_1⟩) x)
    {x : ↥W} (hx : x ∈ C.S) : ideal_order_at I x = 1 := by
  rw [hV.order_eq_of_local_equivalence W I (V W ⟨C.S, C.is_closed_1⟩) x (h_loc_19329 x hx)]
  exact hG.scheme_field_eq_one k W p hp ⟨C.S, C.is_closed_1⟩ C.irreducible_1 eval2_smul_of_is_homogeneous hcomp x hx

theorem closed_locus_open_restriction {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    (hG : SmoothIrreducibleLocus V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (I Z : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (C : ClosedLocusPointData W) (U : W.Opens) (h_arg_10753 : C.pt ∈ (U : Set ↥W))
    (h_loc_16911 : admissible_center V U.toScheme (U.ι ≫ p) (I.comap U.ι) m
      (U.ι.base ⁻¹' Mem) (Z.comap U.ι))
    (hp : Smooth p) (hm : m = 1)
    (eval2_smul_of_is_homogeneous : Smooth ((V W ⟨C.S, C.is_closed_1⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hxi : C.hermitian_pairing_eq_twice_norm_sq ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint C.S Mem)
    (h_loc_19329 : ∀ x ∈ C.S, ideal_sheaf_relation_at I (V W ⟨C.S, C.is_closed_1⟩) x)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : C.pt ∈ (Z.support : Set ↥W)) : False := by
  have hcont : Continuous ⇑U.ι.base := (hV.is_embedding_open_inclusion W U).continuous
  have hrange := hV.range_ι W U
  have h_mem_279 : C.hermitian_pairing_eq_twice_norm_sq ∈ (U : Set ↥W) :=
    (C.is_generic_point.mem_open_set_iff (hV.is_open_coe W U)).mpr ⟨C.pt, C.point_mem, h_arg_10753⟩
  have h_mem_1554 : C.hermitian_pairing_eq_twice_norm_sq ∈ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact h_mem_279
  have h_mem_480 : C.pt ∈ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact h_arg_10753
  obtain ⟨frame_residual, hy0⟩ := h_mem_1554
  obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1⟩ := h_mem_480
  have h_loc_18976 : IsClosed (U.ι.base ⁻¹' C.S) := C.is_closed_1.preimage hcont
  have h_loc_18392 : IsGenericPoint frame_residual (U.ι.base ⁻¹' C.S) :=
    SchemeGeometry_7.generic_point_preimage_of_inducing (hV.is_embedding_open_inclusion W U).toIsInducing
      C.is_generic_point hy0
  have h_irred_43 : IsIrreducible (U.ι.base ⁻¹' C.S) := by
    rw [← h_loc_18392]
    exact isIrreducible_singleton.closure
  have h_mem_2295 : mixed_anticommutator_eq_scaled_delta ∈ U.ι.base ⁻¹' C.S := by
    show U.ι.base mixed_anticommutator_eq_scaled_delta ∈ C.S
    rw [hy1]
    exact C.point_mem
  refine h_loc_16911 ⟨U.ι.base ⁻¹' C.S, frame_residual, mixed_anticommutator_eq_scaled_delta, h_loc_18976, h_irred_43, h_loc_18392, h_mem_2295⟩
    (hG.scheme_field_eq k W p U hp) hm
    (hG.scheme_field_identity k W p U ⟨C.S, C.is_closed_1⟩ ⟨U.ι.base ⁻¹' C.S, h_loc_18976⟩ rfl eval2_smul_of_is_homogeneous)
    (component_avoidance_restrict_open hV W U C.S C.is_closed_1 hcomp) ?_ ?_ ?_ ?_
  · intro hmem
    apply hxi
    have h1 : (1 : ℕ∞) ≤ ideal_order_at (Z.comap U.ι) frame_residual :=
      (one_le_ideal_order_iff_mem_support (Z.comap U.ι) frame_residual).mpr hmem
    rw [hV.ideal_order_at_smooth_comap W U Z frame_residual, hy0] at h1
    exact (one_le_ideal_order_iff_mem_support Z C.hermitian_pairing_eq_twice_norm_sq).mp h1
  · rw [Set.disjoint_left]
    intro y hy hy2
    exact (Set.disjoint_left.mp hdisj hy) hy2
  · intro y hy
    have h1 := hV.ideal_comparison_on_open W U I (V W ⟨C.S, C.is_closed_1⟩) y (h_loc_19329 _ hy)
    rw [hV.closed_restriction_condition W ⟨C.S, C.is_closed_1⟩ U ⟨U.ι.base ⁻¹' C.S, h_loc_18976⟩ rfl] at h1
    exact h1
  · have h1 : (1 : ℕ∞) ≤ ideal_order_at Z C.pt := (one_le_ideal_order_iff_mem_support Z C.pt).mpr exists_ad_nilpotent_eigenvector_of_row_pairings
    rw [← hy1, ← hV.ideal_order_at_smooth_comap W U Z mixed_anticommutator_eq_scaled_delta] at h1
    exact (one_le_ideal_order_iff_mem_support (Z.comap U.ι) mixed_anticommutator_eq_scaled_delta).mp h1

private theorem closed_locus_data_restrict {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    (hG : SmoothIrreducibleLocus V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (N Z : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (C : ClosedLocusPointData W) (U : W.Opens) (H : (U.toScheme).IdealSheafData)
    (h_arg_10753 : C.pt ∈ (U : Set ↥W))
    (hH : ideal_sheaf_over_field_condition (U.ι ≫ p) H)
    (h_loc_1383 : ((N.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (h_arg_3038 : ((Z.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (J : Option ((H.subscheme).IdealSheafData))
    (h_arg_14573 : J = none →
      IsOpen (H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme))))
    (h_arg_14132 : ∀ ControlledLocalParameters, J = some ControlledLocalParameters → is_admissible_center ControlledLocalParameters)
    (h_mem_581 : ∀ ControlledLocalParameters, J = some ControlledLocalParameters → ∀ x : ↥(H.subscheme),
      (H.subschemeι ≫ U.ι).base x ∉ Mem →
      ∃ V' : (H.subscheme).Opens, x ∈ V' ∧
        ControlledLocalParameters.comap V'.ι = ((N.comap U.ι).comap H.subschemeι).comap V'.ι)
    (ih : ∀ ControlledLocalParameters, J = some ControlledLocalParameters →
      admissible_center V H.subscheme (H.subschemeι ≫ (U.ι ≫ p)) ControlledLocalParameters μ
        ((H.subschemeι ≫ U.ι).base ⁻¹' Mem) ((Z.comap U.ι).comap H.subschemeι))
    (hp : Smooth p) (hm : μ = 1)
    (eval2_smul_of_is_homogeneous : Smooth ((V W ⟨C.S, C.is_closed_1⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hxi : C.hermitian_pairing_eq_twice_norm_sq ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint C.S Mem)
    (h_loc_19329 : ∀ x ∈ C.S, ideal_sheaf_relation_at N (V W ⟨C.S, C.is_closed_1⟩) x)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : C.pt ∈ (Z.support : Set ↥W)) : False := by
  have h_mem_210 : C.hermitian_pairing_eq_twice_norm_sq ∈ C.S := C.is_generic_point.mem
  have h_loc_17386 : ideal_order_at N C.hermitian_pairing_eq_twice_norm_sq = 1 :=
    smooth_closed_locus_point hV hG C hp eval2_smul_of_is_homogeneous hcomp h_loc_19329 h_mem_210
  have h_mem_1027 : C.hermitian_pairing_eq_twice_norm_sq ∈ (N.support : Set ↥W) :=
    (one_le_ideal_order_iff_mem_support N C.hermitian_pairing_eq_twice_norm_sq).mp (le_of_eq h_loc_17386.symm)
  cases blo_104 : J with
  | none =>
    exact center_point_local_condition hV W N Z
      ⟨C.S, C.S, C.hermitian_pairing_eq_twice_norm_sq, C.hermitian_pairing_eq_twice_norm_sq, C.pt, C.is_closed_1, C.is_closed_1, C.irreducible_1, C.irreducible_1, C.is_generic_point,
        C.is_generic_point, C.point_mem, C.point_mem⟩ U H h_arg_10753 exists_ad_nilpotent_eigenvector_of_row_pairings h_arg_3038 h_loc_1383 (h_arg_14573 blo_104) hxi h_mem_1027
  | some ControlledLocalParameters =>
    have h_mem_563 := ih ControlledLocalParameters blo_104
    have h_mem_279 : C.hermitian_pairing_eq_twice_norm_sq ∈ (U : Set ↥W) :=
      (C.is_generic_point.mem_open_set_iff (hV.is_open_coe W U)).mpr ⟨C.pt, C.point_mem, h_arg_10753⟩
    have h_loc_15685 : C.S ⊆ (N.support : Set ↥W) :=
      subset_support_of_local_relation hV W N C.S C.is_closed_1 h_loc_19329
    have h_subset_76 : (U.ι.base ⁻¹' C.S) ⊆ (H.support : Set ↥(U.toScheme)) := by
      intro y hy
      apply h_loc_1383
      rw [SchemeGeometry_7.support_comap_eq_preimage_3]
      exact h_loc_15685 hy
    obtain ⟨frame_residual, hy0⟩ := mem_support_of_local_restriction hV W U H C.S h_subset_76 C.hermitian_pairing_eq_twice_norm_sq h_mem_279 h_mem_210
    obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1⟩ := mem_support_of_local_restriction hV W U H C.S h_subset_76 C.pt h_arg_10753 C.point_mem
    have h_loc_18976 : IsClosed ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) :=
      closed_preimage_subscheme_open hV W U H C.S C.is_closed_1
    have h_loc_18392 : IsGenericPoint frame_residual ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) :=
      generic_point_subscheme_preimage hV W U H C.S C.hermitian_pairing_eq_twice_norm_sq C.is_generic_point frame_residual hy0
    have h_irred_43 : IsIrreducible ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) := by
      rw [← h_loc_18392]
      exact isIrreducible_singleton.closure
    have h_mem_2295 : mixed_anticommutator_eq_scaled_delta ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.S := by
      show (H.subschemeι ≫ U.ι).base mixed_anticommutator_eq_scaled_delta ∈ C.S
      rw [hy1]
      exact C.point_mem
    have h_mem_1644 : ∀ x ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.S,
        ideal_sheaf_relation_at ControlledLocalParameters (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_loc_18976⟩) x := by
      intro x hx
      have h1 : ideal_sheaf_relation_at ((N.comap U.ι).comap H.subschemeι)
          (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_loc_18976⟩) x :=
        hV.ideal_restriction_condition W N U H ⟨C.S, C.is_closed_1⟩
          ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_loc_18976⟩ x rfl h_subset_76 (h_loc_19329 _ hx)
      have h2 : ideal_sheaf_relation_at ControlledLocalParameters ((N.comap U.ι).comap H.subschemeι) x :=
        h_mem_581 ControlledLocalParameters blo_104 x (Set.disjoint_left.mp hdisj hx)
      exact hV.ideal_sheaf_stalk_condition H.subscheme ControlledLocalParameters ((N.comap U.ι).comap H.subschemeι)
        (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_loc_18976⟩) x h2 h1
    have h_subset_86 : ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) ⊆ (ControlledLocalParameters.support : Set ↥(H.subscheme)) :=
      subset_support_of_local_relation hV H.subscheme ControlledLocalParameters ((H.subschemeι ≫ U.ι).base ⁻¹' C.S)
        h_loc_18976 h_mem_1644
    have h_loc_8352 : ∀ E ∈ irreducibleComponents ↥(H.subscheme),
        ¬ E ⊆ (H.subschemeι ≫ U.ι).base ⁻¹' C.S := by
      intro E hE h_subset_149
      exact hV.ideal_sheaf_compatibility H.subscheme ControlledLocalParameters (h_arg_14132 ControlledLocalParameters blo_104) E hE
        (h_subset_149.trans h_subset_86)
    have hsupp : ∀ x : ↥(H.subscheme),
        x ∈ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) ↔
          (H.subschemeι ≫ U.ι).base x ∈ (Z.support : Set ↥W) := by
      intro x
      constructor
      · intro hx
        have h1 : (H.subschemeι.base x) ∈ ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
          rw [SchemeGeometry_7.support_comap_eq_preimage_3] at hx
          exact hx
        have h2 : (U.ι.base (H.subschemeι.base x)) ∈ (Z.support : Set ↥W) := by
          rw [SchemeGeometry_7.support_comap_eq_preimage_3] at h1
          exact h1
        rw [hV.base_comp]
        exact h2
      · intro hx
        rw [hV.base_comp] at hx
        have h1 : (H.subschemeι.base x) ∈ ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
          rw [SchemeGeometry_7.support_comap_eq_preimage_3]
          exact hx
        rw [SchemeGeometry_7.support_comap_eq_preimage_3]
        exact h1
    have h_loc_19918 : frame_residual ∉ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) := by
      intro hmem
      apply hxi
      have h1 := (hsupp frame_residual).mp hmem
      rw [hy0] at h1
      exact h1
    have h_loc_14615 : mixed_anticommutator_eq_scaled_delta ∈ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) := by
      refine (hsupp mixed_anticommutator_eq_scaled_delta).mpr ?_
      rw [hy1]
      exact exists_ad_nilpotent_eigenvector_of_row_pairings
    have h_loc_3385 : Disjoint ((H.subschemeι ≫ U.ι).base ⁻¹' C.S)
        ((H.subschemeι ≫ U.ι).base ⁻¹' Mem) := by
      rw [Set.disjoint_left]
      intro x hx hx2
      exact (Set.disjoint_left.mp hdisj hx) hx2
    have hsmooth : Smooth (H.subschemeι ≫ (U.ι ≫ p)) :=
      ((smooth_condition_iff (U.ι ≫ p) H).mp hH).2
    have h_loc_24083 : Smooth ((V H.subscheme
        ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_loc_18976⟩).subschemeι ≫
        (H.subschemeι ≫ (U.ι ≫ p))) :=
      hG.scheme_ideal_eq k W p U H hH ⟨C.S, C.is_closed_1⟩
        ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_loc_18976⟩ rfl h_subset_76 eval2_smul_of_is_homogeneous
    exact h_mem_563 ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, frame_residual, mixed_anticommutator_eq_scaled_delta, h_loc_18976, h_irred_43, h_loc_18392, h_mem_2295⟩
      hsmooth hm h_loc_24083 h_loc_8352 h_loc_19918 h_loc_3385 h_mem_1644 h_loc_14615

theorem marked_transform_of_locus_rules {V : scheme_ideal_data.{u}} (hV : IdealSheafLocusRules V)
    (hG : SmoothIrreducibleLocus V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : MarkedIdealTransform W p I m Mem Z) :
    admissible_center V W p I m Mem Z := by
  refine MarkedIdealTransform.rec
    (motive_1 := fun W p I m Mem Z _ => admissible_center V W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => admissible_center V W p N μ Mem Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W p I m Mem Z h_mem_91 C hp hm eval2_smul_of_is_homogeneous hcomp hxi hdisj h_loc_19329 exists_ad_nilpotent_eigenvector_of_row_pairings
    exact (Set.disjoint_left.mp hdisj C.point_mem) (h_mem_91 exists_ad_nilpotent_eigenvector_of_row_pairings)
  · intro W p I m Mem Z par_101 C hp hm eval2_smul_of_is_homogeneous hcomp hxi hdisj h_loc_19329 exists_ad_nilpotent_eigenvector_of_row_pairings
    omega
  · intro W p I m Mem Z M N μ hI hM h_loc_24055 hZc h_loc_16015 ih C hp hm eval2_smul_of_is_homogeneous hcomp hxi hdisj h_loc_19329 exists_ad_nilpotent_eigenvector_of_row_pairings
    have hIN : ∀ x ∈ C.S, ideal_sheaf_relation_at I N x := by
      intro x hx
      have h_loc_19113 : x ∉ (M.support : Set ↥W) := fun hmm =>
        (Set.disjoint_left.mp hdisj hx) (hM hmm)
      obtain ⟨Uc, h_arg_1473, h_arg_11742⟩ :
          ∃ Uc : W.Opens, x ∈ Uc ∧ Disjoint ((Uc : Set ↥W)) (M.support : Set ↥W) :=
        ⟨⟨(M.support : Set ↥W)ᶜ, (hV.isClosed_support W M).isOpen_compl⟩, h_loc_19113,
          disjoint_compl_left⟩
      refine ⟨Uc, h_arg_1473, ?_⟩
      have h_ne_4 : M.comap Uc.ι = ⊤ := SchemeGeometry_7.comap_open_eq_top_of_disjoint M Uc h_arg_11742
      rw [hI, hV.ideal_sheaf_comap_mul W Uc.toScheme Uc.ι M N, h_ne_4, hV.top_mul]
    have h_mem_112 : ∀ x ∈ C.S, ideal_sheaf_relation_at N (V W ⟨C.S, C.is_closed_1⟩) x := fun x hx =>
      hV.ideal_sheaf_stalk_condition W N I (V W ⟨C.S, C.is_closed_1⟩) x (ideal_relation_symm (hIN x hx)) (h_loc_19329 x hx)
    rcases Nat.lt_or_ge μ 2 with h2 | h2
    · have h_loc_14143 : μ = 1 := by omega
      exact ih C hp h_loc_14143 eval2_smul_of_is_homogeneous hcomp hxi hdisj h_mem_112 exists_ad_nilpotent_eigenvector_of_row_pairings
    · have h_loc_11950 : ideal_order_at N C.pt = 1 :=
        smooth_closed_locus_point hV hG C hp eval2_smul_of_is_homogeneous hcomp h_mem_112 C.point_mem
      have hmem : C.pt ∈ order_at_least_locus N μ := hZc exists_ad_nilpotent_eigenvector_of_row_pairings
      rw [SchemeGeometry_7.mem_order_at_least_locus, h_loc_11950] at hmem
      have hle : μ ≤ 1 := by exact_mod_cast hmem
      omega
  · intro W p I m Mem Z U hU h_loc_16015 ih C hp hm eval2_smul_of_is_homogeneous hcomp hxi hdisj h_loc_19329 exists_ad_nilpotent_eigenvector_of_row_pairings
    have hz : C.pt ∈ Z.support := exists_ad_nilpotent_eigenvector_of_row_pairings
    exact closed_locus_open_restriction hV hG p I Z m Mem C (U C.pt hz) (hU C.pt hz)
      (ih C.pt hz) hp hm eval2_smul_of_is_homogeneous hcomp hxi hdisj h_loc_19329 exists_ad_nilpotent_eigenvector_of_row_pairings
  · intro W p N μ Mem Z h_mem_91 C hp hm eval2_smul_of_is_homogeneous hcomp hxi hdisj h_loc_19329 exists_ad_nilpotent_eigenvector_of_row_pairings
    exact (Set.disjoint_left.mp hdisj C.point_mem) (h_mem_91 exists_ad_nilpotent_eigenvector_of_row_pairings)
  · intro W p N μ Mem Z h_loc_22415 C hp hm eval2_smul_of_is_homogeneous hcomp hxi hdisj h_loc_19329 exists_ad_nilpotent_eigenvector_of_row_pairings
    omega
  · intro W p N μ Mem Z U hU h_loc_16015 ih C hp hm eval2_smul_of_is_homogeneous hcomp hxi hdisj h_loc_19329 exists_ad_nilpotent_eigenvector_of_row_pairings
    have hz : C.pt ∈ Z.support := exists_ad_nilpotent_eigenvector_of_row_pairings
    exact closed_locus_open_restriction hV hG p N Z μ Mem C (U C.pt hz) (hU C.pt hz)
      (ih C.pt hz) hp hm eval2_smul_of_is_homogeneous hcomp hxi hdisj h_loc_19329 exists_ad_nilpotent_eigenvector_of_row_pairings
  · intro W p N μ Mem Z U hU H hH h_loc_1383 h_arg_3038 J h_arg_14573 h_arg_14132 h_mem_581 h_arg_5887 ih C hp hm eval2_smul_of_is_homogeneous hcomp hxi
      hdisj h_loc_19329 exists_ad_nilpotent_eigenvector_of_row_pairings
    have hz : C.pt ∈ Z.support := exists_ad_nilpotent_eigenvector_of_row_pairings
    exact closed_locus_data_restrict hV hG p N Z μ Mem C (U C.pt hz) (H C.pt hz) (hU C.pt hz) (hH C.pt hz)
      (h_loc_1383 C.pt hz) (h_arg_3038 C.pt hz) (J C.pt hz) (h_arg_14573 C.pt hz) (h_arg_14132 C.pt hz)
      (h_mem_581 C.pt hz) (fun ControlledLocalParameters blo_104 => ih C.pt hz ControlledLocalParameters blo_104) hp hm eval2_smul_of_is_homogeneous hcomp hxi hdisj h_loc_19329 exists_ad_nilpotent_eigenvector_of_row_pairings

end SchemeGeometry_7.dual_number_valuation_condition
