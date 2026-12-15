import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.MemOrderAtLeastLocus_M29553
import R.CompatibleBlowupStep_M64734
import R.PlaneInterpolationBound_M40628
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.ExistsBoundAfterMatrixMap_M56247
import R.BoundaryPrefixInvariance_M32825
import R.PowerSeriesLiftStep_M05604
import R.CompatibleTowerOfCenters_M23342
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.NoetherianSchemeCondition_M87560
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

namespace SchemeGeometry

def parameter_induction_hypothesis (n : ℕ) (L : scheme_parameter_type.{u}) : Prop :=
  ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → T.dim < n →
    ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData),
      SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism K f).boundary E' →
      ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing →
      ((T.stable_under_base_changed_endomorphism K f).with_boundary E').dim < n →
      scheme_data_compatible (base_field_fiber T K f)
        (L ((T.stable_under_base_changed_endomorphism K f).with_boundary E')).toBlowupSequence_1 (L T).toBlowupSequence_1

def parameter_resolution_condition (n : ℕ) (L : scheme_parameter_type.{u}) : Prop :=
  ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h],
      h ≫ T.structure_morphism_to_spec = q →
      ∀ (E' : List Y.IdealSheafData),
        SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
        ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
        ((T.pullback_scheme_data Y q h).with_boundary E').dim < n →
        scheme_data_compatible h
          (L ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1 (L T).toBlowupSequence_1

theorem ideal_reduction_of_certificate (n : ℕ) (L O : scheme_parameter_type.{u})
    (hL : MarkedReductionCertificate (fun d => d < n) L O) : parameter_induction_hypothesis n L :=
  hL.char_zero_scheme_condition_3

theorem scheme_reduction_of_certificate (n : ℕ) (L O : scheme_parameter_type.{u})
    (hL : MarkedReductionCertificate (fun d => d < n) L O) : parameter_resolution_condition n L :=
  hL.char_zero_scheme_condition

private theorem tower_heq_of_parameter_eq (L : scheme_parameter_type.{u}) {A B : SchemeOverField.{u}} (h : A = B) :
    HEq (L A).toBlowupSequence_1 (L B).toBlowupSequence_1 := by
  cases h; rfl

structure IdealSheafComapLaws : Prop where
  comap_comap :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g)
  comap_ne_top_of_ne_top :
    ∀ (T : SchemeOverField.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (base_field_fiber T K f) ≠ ⊤
  boundary_entry_base_change :
    ∀ (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
      (h_le_5530 : j < E'.length)
      (hD : E'.get ⟨j, h_le_5530⟩ = (T.boundary.get ⟨j, hj⟩).comap (base_field_fiber T K f))
      (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
      (I₀' : (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
      (h_loc_9778 : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
      (_hI : I₀' = I₀.comap (base_field_fiber T K f))
      (h_arg_11938 : SchemeOverField.boundary_list_relation
        (List.take (E'.length - 1) (h_loc_9778.eraseIdx j))
        (List.map (fun D => D.comap (base_field_fiber T K f))
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))),
      ∃ (E'' : List ((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
        (e : (E'.get ⟨j, h_le_5530⟩).subscheme ⟶ ((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).scheme)
        (_ : AlgebraicGeometry.Smooth e) (_ : AlgebraicGeometry.Surjective e),
        SchemeOverField.boundary_list_relation ((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).boundary E'' ∧
        e ≫ base_field_fiber (replace_boundary_data T j hj I₀ E₀) K f =
          boundary_pullback_data T j hj I₀ E₀ (T.stable_under_base_changed_endomorphism K f).scheme (base_field_fiber T K f)
            (E'.get ⟨j, h_le_5530⟩) hD ∧
        e ≫ (((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'').structure_morphism_to_spec =
          (E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec ∧
        SchemeOverField.boundary_list_relation
          (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
            (List.take (E'.length - 1) (h_loc_9778.eraseIdx j)))
          (List.map (fun D => D.comap e) E'') ∧
        (((T.stable_under_base_changed_endomorphism K f).subst (E'.get ⟨j, h_le_5530⟩).subscheme
              ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec)
              (I₀'.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
              (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
                (List.take (E'.length - 1) (h_loc_9778.eraseIdx j)))).theta_value_entry_nonvanishing →
          (((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'').theta_value_entry_nonvanishing) ∧
        (((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'').dim =
          ((T.stable_under_base_changed_endomorphism K f).subst (E'.get ⟨j, h_le_5530⟩).subscheme
              ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec)
              (I₀'.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
              (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
                (List.take (E'.length - 1) (h_loc_9778.eraseIdx j)))).dim
  char_zero_fiber_condition :
    ∀ (T : SchemeOverField.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData),
      distinguished_ideal ((T.stable_under_base_changed_endomorphism K f).with_boundary E') =
        (distinguished_ideal T).comap (base_field_fiber T K f)
  boundary_fiber_condition :
    ∀ (T : SchemeOverField.{u}) (j : ℕ) (_hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData),
      SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism K f).boundary E' →
      List.take (j + 1) E' = List.take (j + 1) (T.stable_under_base_changed_endomorphism K f).boundary →
      j < E'.length →
      SchemeOverField.boundary_list_relation
        (List.take (E'.length - 1)
          ((boundary_ideals ((T.stable_under_base_changed_endomorphism K f).with_boundary E')).eraseIdx j))
        (List.map (fun D => D.comap (base_field_fiber T K f))
          (List.take (T.boundary.length - 1) ((boundary_ideals T).eraseIdx j)))
  normalized_gap_estimate :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → T.admissible_scheme_with_ideal →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData),
        SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism K f).boundary E' →
        ∀ (h_le_5530 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.stable_under_base_changed_endomorphism K f).boundary →
          ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing →
          boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 =
            (boundary_ideal_sheaf T j hj).comap (base_field_fiber T K f) →
          boundary_ideal ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 =
            (boundary_ideal T j hj).comap (base_field_fiber T K f)
  normalized_gap_criterion :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → T.admissible_scheme_with_ideal →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData),
        SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism K f).boundary E' →
        ∀ (h_le_5530 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.stable_under_base_changed_endomorphism K f).boundary →
          ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing →
          boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 =
            (boundary_ideal_sheaf T j hj).comap (base_field_fiber T K f) →
          SchemeOverField.boundary_list_relation
            (List.take (E'.length - 1)
              ((boundary_at_index ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530).eraseIdx j))
            (List.map (fun D => D.comap (base_field_fiber T K f))
              (List.take (T.boundary.length - 1) ((boundary_at_index T j hj).eraseIdx j)))

private theorem boundary_stage_dimension_estimate (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (h_arg_11914 : IdealSheafComapLaws.{u}) (n : ℕ) (L : scheme_parameter_type.{u})
    (hfe : parameter_induction_hypothesis n L) (eval2_smul_of_is_homogeneous : parameter_resolution_condition n L) (j : ℕ)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n)
    (hj : j < T.boundary.length) (hcs : (order_at_least_locus T.ideal T.mult).Nonempty)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
    (hV' : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing)
    (h_le_52 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').dim ≤ n)
    (h_le_5530 : j < E'.length)
    (hcs' : (order_at_least_locus ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal T.mult).Nonempty)
    (hD : E'.get ⟨j, h_le_5530⟩ = (T.boundary.get ⟨j, hj⟩).comap (base_field_fiber T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
    (h_loc_9778 : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
    (hI : I₀' = I₀.comap (base_field_fiber T K f))
    (hE : SchemeOverField.boundary_list_relation (List.take (E'.length - 1) (h_loc_9778.eraseIdx j))
      (List.map (fun D => D.comap (base_field_fiber T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (h_loc_17048 : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing)
    (h_mem_1658 : (replace_boundary_data ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 I₀' h_loc_9778).theta_value_entry_nonvanishing) :
    scheme_data_compatible
      (boundary_pullback_data T j hj I₀ E₀ (T.stable_under_base_changed_endomorphism K f).scheme (base_field_fiber T K f)
        (E'.get ⟨j, h_le_5530⟩) hD)
      (L (replace_boundary_data ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 I₀' h_loc_9778)).toBlowupSequence_1
      (L (replace_boundary_data T j hj I₀ E₀)).toBlowupSequence_1 := by
  obtain ⟨E'', e, h_lt_467, h_arg_1125, ha, hb, hc, h_arg_2924, h_mem_1664, hfd⟩ :=
    h_arg_11914.boundary_entry_base_change T j hj K f E' h_le_5530 hD I₀ E₀ I₀' h_loc_9778 hI hE
  have h_loc_23753 : (((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'').theta_value_entry_nonvanishing := h_mem_1664 h_mem_1658
  have h_loc_14898 : (((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'').dim < n := by
    rw [hfd]
    exact lt_of_lt_of_le
      (h_gt_5.boundary_step_spec ((T.stable_under_base_changed_endomorphism K f).with_boundary E') hV' hcs' j h_le_5530 I₀' h_loc_9778)
      h_le_52
  have h_lt_459 : (replace_boundary_data T j hj I₀ E₀).dim < n :=
    lt_of_lt_of_le (h_gt_5.boundary_step_spec T hV hcs j hj I₀ E₀) hdim
  have h1 := hfe (replace_boundary_data T j hj I₀ E₀) h_loc_17048 h_lt_459 K f E'' ha h_loc_23753 h_loc_14898
  have hsq : boundary_pullback_data T j hj I₀ E₀ (T.stable_under_base_changed_endomorphism K f).scheme (base_field_fiber T K f)
        (E'.get ⟨j, h_le_5530⟩) hD ≫ (T.boundary.get ⟨j, hj⟩).subschemeι
      = (E'.get ⟨j, h_le_5530⟩).subschemeι ≫ base_field_fiber T K f :=
    subscheme_map_comp (base_field_fiber T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_5530⟩) hD
  have local_valuation_transfer_of_variable_family : (((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'').ideal.comap e
      = I₀'.comap (E'.get ⟨j, h_le_5530⟩).subschemeι := by
    have shifted_commutator_sandwich_eq_zero := h_arg_11914.comap_comap _ _ _ e
      (base_field_fiber (replace_boundary_data T j hj I₀ E₀) K f)
      (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    have mul_106 := congrArg
      (fun (φ : (E'.get ⟨j, h_le_5530⟩).subscheme ⟶ (replace_boundary_data T j hj I₀ E₀).scheme) =>
        (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap φ) hb
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := h_arg_11914.comap_comap _ _ _
      (boundary_pullback_data T j hj I₀ E₀ (T.stable_under_base_changed_endomorphism K f).scheme (base_field_fiber T K f)
        (E'.get ⟨j, h_le_5530⟩) hD)
      (T.boundary.get ⟨j, hj⟩).subschemeι I₀
    have scaled_product_le_scaled_sq := congrArg
      (fun (φ : (E'.get ⟨j, h_le_5530⟩).subscheme ⟶ T.scheme) => I₀.comap φ) hsq
    have connected_invariant_open_comparison := h_arg_11914.comap_comap _ _ _ (E'.get ⟨j, h_le_5530⟩).subschemeι
      (base_field_fiber T K f) I₀
    have card_orthogonal_set_le := congrArg
      (fun (I : (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData) =>
        I.comap (E'.get ⟨j, h_le_5530⟩).subschemeι) hI
    exact shifted_commutator_sandwich_eq_zero.trans (mul_106.trans (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans (scaled_product_le_scaled_sq.trans (connected_invariant_open_comparison.symm.trans card_orthogonal_set_le.symm))))
  have h_loc_15948 : ((((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'').pullback_scheme_data
        (E'.get ⟨j, h_le_5530⟩).subscheme
        ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec) e).with_boundary
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
          (List.take (E'.length - 1) (h_loc_9778.eraseIdx j)))
      = replace_boundary_data ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 I₀' h_loc_9778 :=
    congrArg (fun I => (T.stable_under_base_changed_endomorphism K f).subst (E'.get ⟨j, h_le_5530⟩).subscheme
        ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec) I
        (List.map (fun (D : (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData) =>
            D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
          (List.take (E'.length - 1) (h_loc_9778.eraseIdx j)))) local_valuation_transfer_of_variable_family
  have hbe : SchemeOverField.boundary_list_relation
      ((((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'').pullback_scheme_data
        (E'.get ⟨j, h_le_5530⟩).subscheme
        ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec) e).boundary
      (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
        (List.take (E'.length - 1) (h_loc_9778.eraseIdx j))) := h_arg_2924.symm
  have hva : (((((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'').pullback_scheme_data
        (E'.get ⟨j, h_le_5530⟩).subscheme
        ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec) e).with_boundary
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
          (List.take (E'.length - 1) (h_loc_9778.eraseIdx j)))).theta_value_entry_nonvanishing := by
    rw [h_loc_15948]; exact h_mem_1658
  have h_diff_20 : (((((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'').pullback_scheme_data
        (E'.get ⟨j, h_le_5530⟩).subscheme
        ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec) e).with_boundary
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
          (List.take (E'.length - 1) (h_loc_9778.eraseIdx j)))).dim < n := by
    rw [h_loc_15948]
    exact lt_of_lt_of_le
      (h_gt_5.boundary_step_spec ((T.stable_under_base_changed_endomorphism K f).with_boundary E') hV' hcs' j h_le_5530 I₀' h_loc_9778)
      h_le_52
  have h2 := @eval2_smul_of_is_homogeneous (((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'') h_loc_23753 h_loc_14898
      (E'.get ⟨j, h_le_5530⟩).subscheme
      ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec) e h_lt_467 h_arg_1125 hc
      (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
        (List.take (E'.length - 1) (h_loc_9778.eraseIdx j))) hbe hva h_diff_20
  have h4 : scheme_data_compatible
      (boundary_pullback_data T j hj I₀ E₀ (T.stable_under_base_changed_endomorphism K f).scheme (base_field_fiber T K f)
        (E'.get ⟨j, h_le_5530⟩) hD)
      (L (((((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'').pullback_scheme_data
          (E'.get ⟨j, h_le_5530⟩).subscheme
          ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec) e).with_boundary
          (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
            (List.take (E'.length - 1) (h_loc_9778.eraseIdx j))))).toBlowupSequence_1
      (L (replace_boundary_data T j hj I₀ E₀)).toBlowupSequence_1 := by
    rw [← hb]
    exact h2.comp h1
  have h_loc_16413 : (L (((((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'').pullback_scheme_data
        (E'.get ⟨j, h_le_5530⟩).subscheme
        ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec) e).with_boundary
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
          (List.take (E'.length - 1) (h_loc_9778.eraseIdx j))))).toBlowupSequence_1
      = (L (replace_boundary_data ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 I₀' h_loc_9778)).toBlowupSequence_1 :=
    eq_of_heq (tower_heq_of_parameter_eq L h_loc_15948)
  exact (congrArg (fun t : BlowupSequence_1 (E'.get ⟨j, h_le_5530⟩).subscheme =>
      scheme_data_compatible
        (boundary_pullback_data T j hj I₀ E₀ (T.stable_under_base_changed_endomorphism K f).scheme (base_field_fiber T K f)
          (E'.get ⟨j, h_le_5530⟩) hD) t (L (replace_boundary_data T j hj I₀ E₀)).toBlowupSequence_1) h_loc_16413).mp h4

theorem boundary_locus_estimate_of_reduction (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (h_arg_11914 : IdealSheafComapLaws.{u}) (n : ℕ) (L : scheme_parameter_type.{u})
    (hfe : parameter_induction_hypothesis n L) (eval2_smul_of_is_homogeneous : parameter_resolution_condition n L) (j : ℕ) :
    BoundaryLocusEstimate n L j := by
  constructor
  · intro T hV hdim hO h_loc_16078 hj hcs K h_loc_24137 instC f E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 hcs'
      int_109 hZ'
    exact boundary_stage_dimension_estimate hres h_gt_5 h_arg_11914 n L hfe eval2_smul_of_is_homogeneous j T hV hdim hj hcs K f E' hV' h_le_52
      h_le_5530 hcs' (boundary_prefix_invariance T j hj K f E' h_le_5530 h_loc_24431)
      (distinguished_ideal T) (boundary_ideals T)
      (distinguished_ideal ((T.stable_under_base_changed_endomorphism K f).with_boundary E'))
      (boundary_ideals ((T.stable_under_base_changed_endomorphism K f).with_boundary E'))
      (h_arg_11914.char_zero_fiber_condition T K f E')
      (h_arg_11914.boundary_fiber_condition T j hj K f E' h_loc_14001 h_loc_24431 h_le_5530)
      (h_gt_5.normalized_gap_reduction T hV hO h_loc_16078 j hj int_109)
      (h_gt_5.normalized_gap_reduction ((T.stable_under_base_changed_endomorphism K f).with_boundary E') hV' h_loc_12522 h_loc_14862 j h_le_5530 hZ')
  · intro T hV hdim hO h_loc_16078 hj hcs K h_loc_24137 instC f E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 hcs'
      int_109 hZ'
    have hZ2 : boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 ≠ ⊤ := by
      rw [hZ']
      exact h_arg_11914.comap_ne_top_of_ne_top T K f (boundary_ideal_sheaf T j hj) int_109
    exact boundary_stage_dimension_estimate hres h_gt_5 h_arg_11914 n L hfe eval2_smul_of_is_homogeneous j T hV hdim hj hcs K f E' hV' h_le_52
      h_le_5530 hcs' (boundary_prefix_invariance T j hj K f E' h_le_5530 h_loc_24431)
      (boundary_ideal T j hj) (boundary_at_index T j hj)
      (boundary_ideal ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530)
      (boundary_at_index ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530)
      (h_arg_11914.normalized_gap_estimate T hV hO j hj K f E' h_loc_14001 h_le_5530 h_loc_24431 hV' hZ')
      (h_arg_11914.normalized_gap_criterion T hV hO j hj K f E' h_loc_14001 h_le_5530 h_loc_24431 hV' hZ')
      (h_gt_5.normalized_gap_basis_criterion_1 T hV hO h_loc_16078 j hj int_109)
      (h_gt_5.normalized_gap_basis_criterion_1 ((T.stable_under_base_changed_endomorphism K f).with_boundary E') hV' h_loc_12522 h_loc_14862 j h_le_5530 hZ2)

theorem marked_reduction_compatibility
    (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (hbc : SchemeGeometry.IdealSheafPullbackLaws.{u}) (h_arg_2791 : FiberIdealOrderLaws.{u})
    (h_arg_11914 : IdealSheafComapLaws.{u}) (n : ℕ) (L O : scheme_parameter_type.{u})
    (hL : MarkedReductionCertificate (fun d => d < n) L O) (j : ℕ)
    (h_loc_8965 : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hj : j < T.boundary.length),
      T.dim ≤ n → T.admissible_scheme_with_ideal → T.finite_type_ideal_condition hV.membership_eq →
      order_at_least_locus T.ideal T.mult ≠ ∅ → SchemeGeometry.boundary_component_condition hres L j T hV hj)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (hO : T.admissible_scheme_with_ideal)
    (h_loc_16078 : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism K f).boundary E')
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.stable_under_base_changed_endomorphism K f).boundary)
    (hV' : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing)
    (h_le_52 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').dim ≤ n)
    (h_loc_12522 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').admissible_scheme_with_ideal)
    (h_loc_14862 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').finite_type_ideal_condition hV'.membership_eq)
    (h_le_5530 : j < E'.length) :
    scheme_data_compatible (base_field_fiber T K f)
      (((scheme_data_of_resolution hres).iterate_scheme_data L j ((T.stable_under_base_changed_endomorphism K f).with_boundary E')).toBlowupSequence_1)
      (((scheme_data_of_resolution hres).iterate_scheme_data L j T).toBlowupSequence_1) :=
  boundary_estimate_induction hres h_gt_5 hbc h_arg_2791 n L j
    (boundary_locus_estimate_of_reduction hres h_gt_5 h_arg_11914 n L
      (ideal_reduction_of_certificate n L O hL)
      (scheme_reduction_of_certificate n L O hL) j)
    h_loc_8965 T hV hdim hO h_loc_16078 hj K f E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530

theorem marked_reduction_comap
    (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (hbc : SchemeGeometry.IdealSheafPullbackLaws.{u}) (h_arg_2791 : FiberIdealOrderLaws.{u})
    (h_arg_11914 : IdealSheafComapLaws.{u}) (n : ℕ) (L O : scheme_parameter_type.{u})
    (hL : MarkedReductionCertificate (fun d => d < n) L O) (j : ℕ)
    (h_loc_8965 : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hj : j < T.boundary.length),
      T.dim ≤ n → T.admissible_scheme_with_ideal → T.finite_type_ideal_condition hV.membership_eq →
      order_at_least_locus T.ideal T.mult ≠ ∅ → SchemeGeometry.boundary_component_condition hres L j T hV hj)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (hO : T.admissible_scheme_with_ideal)
    (h_loc_16078 : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism K f).boundary E')
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.stable_under_base_changed_endomorphism K f).boundary)
    (hV' : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing)
    (h_le_52 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').dim ≤ n)
    (h_loc_12522 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').admissible_scheme_with_ideal)
    (h_loc_14862 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').finite_type_ideal_condition hV'.membership_eq)
    (h_le_5530 : j < E'.length) :
    compatible_blowup_sequences (base_field_fiber T K f)
      (((scheme_data_of_resolution hres).iterate_scheme_data L j ((T.stable_under_base_changed_endomorphism K f).with_boundary E')).toBlowupSequence_1)
      (((scheme_data_of_resolution hres).iterate_scheme_data L j T).toBlowupSequence_1) :=
  boundary_stage_induction hres h_gt_5 hbc h_arg_2791 n L j
    (boundary_locus_estimate_of_reduction hres h_gt_5 h_arg_11914 n L
      (ideal_reduction_of_certificate n L O hL)
      (scheme_reduction_of_certificate n L O hL) j)
    h_loc_8965
    (fun S hS h_mem_842 h_loc_13705 h_mem_2232 h_mem_2158 i hi =>
      normalized_gap_basis_reduction hres h_gt_5 n L O hL j S hS h_mem_842 h_loc_13705 h_mem_2232 h_mem_2158 i hi)
    (fun _Y s hs => BlowupSequence_1.compatible_step_of_nontrivial_centers s hs)
    T hV hdim hO h_loc_16078 hj K f E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530

end SchemeGeometry

end SchemeGeometry_7
