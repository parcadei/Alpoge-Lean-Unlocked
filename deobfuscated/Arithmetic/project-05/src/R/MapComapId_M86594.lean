import Mathlib
import R.IsNoetherianOfIdealMorphism_M73586
import R.ComapOpenRestriction_M78301
import R.IdealSheafPullbackEqComap_M66304
import R.LaurentCoefficientBound_M09965
import R.TransformPullbackCompatibility_M83154
import R.MemOrderAtLeastLocus_M29553
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsBoundAfterMatrixMap_M56247
import R.BoundaryPrefixInvariance_M32825
import R.ContDiffClmApplyOfContDiff_M10244
import R.BoundaryIdealsEq_M76172
import R.DerivationCompatibilityOfBasis_M93968
import R.IntegralLieBracketBasis_M20838
import R.EventuallySiegelFamilyEstimate_M85715
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.SemilinearDegreeTransfer_M95436
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry

private theorem map_comap_id {W : Scheme.{u}} (l : List W.IdealSheafData) :
    List.map (fun D : W.IdealSheafData => D.comap (𝟙 W)) l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [Scheme.IdealSheafData.comap_id]

private theorem take_erase_idx_append_singleton {α : Type*} (A : List α) (e : α) (j n : ℕ)
    (hj : j < A.length) (hn : n = A.length - 1) :
    List.take n ((A ++ [e]).eraseIdx j) = A.eraseIdx j := by
  subst hn
  have hlen : (A.eraseIdx j).length = A.length - 1 := by
    rw [List.length_eraseIdx, if_pos hj]
  rw [List.eraseIdx_append_of_lt_length hj, ← hlen, List.take_left]

private theorem take_length_pred_erase_idx {α : Type*} (A : List α) (j n : ℕ) (hj : j < A.length)
    (hn : n = A.length - 1) : List.take n (A.eraseIdx j) = A.eraseIdx j := by
  subst hn
  refine List.take_of_length_le ?_
  rw [List.length_eraseIdx, if_pos hj]

private theorem top_pow_1 {Y : Scheme.{u}} (m : ℕ) :
    (⊤ : Y.IdealSheafData) ^ m = ⊤ := by
  rw [← Scheme.IdealSheafData.one_eq_top, one_pow]

private theorem degree_transfer_comap {X Y : Scheme.{u}} (g : Y ⟶ X)
    (A F : X.IdealSheafData) (F' : Y.IdealSheafData) (m : ℕ) (hF' : F' = F.comap g)
    (h_loc_21380 : ideal_sheaf_condition_3 F') (hex : ∃ B : X.IdealSheafData, F ^ m * B = A) :
    semilinear_degree_transfer (A.comap g) F' m = (semilinear_degree_transfer A F m).comap g := by
  have h_loc_3218 : F ^ m * semilinear_degree_transfer A F m = A := pow_mul_quotient A F m hex
  have height_linear_forms_le : F' ^ m * (semilinear_degree_transfer A F m).comap g = A.comap g := by
    rw [hF', ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.ideal_sheaf_comap_mul, h_loc_3218]
  have h_loc_17090 : F' ^ m * semilinear_degree_transfer (A.comap g) F' m = A.comap g :=
    pow_mul_quotient (A.comap g) F' m ⟨_, height_linear_forms_le⟩
  exact (h_loc_21380.pow m).laurent_coefficient_bound (h_loc_17090.trans height_linear_forms_le.symm)

private theorem ideal_morphism_identity_pullback {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hX : AlgebraicGeometry.IsNoetherian X) (hY : AlgebraicGeometry.IsNoetherian Y)
    (exists_chain_preimage : AlgebraicGeometry.Flat g)
    (Z : X.IdealSheafData) (int_109 : ideal_morphism_condition (𝟙 X) Z) (Z' : Y.IdealSheafData) (hZ' : Z' = Z.comap g)
    (B : List X.IdealSheafData) (E : List Y.IdealSheafData)
    (h_loc_14001 : SchemeOverField.boundary_list_relation (List.map (fun D => D.comap g) B) E)
    (j : ℕ) (hj : j < B.length) (h_le_5530 : j < E.length)
    (h_loc_24431 : List.take (j + 1) E = List.take (j + 1) (List.map (fun D => D.comap g) B)) :
    SchemeOverField.boundary_list_relation
      (List.take (E.length - 1)
        ((List.map (transform_ideal_sheaf (𝟙 Y) Z') (List.map (fun D => D.comap (𝟙 Y)) E)
          ++ [pullback_ideal_sheaf (𝟙 Y) Z']).eraseIdx j))
      (List.map (fun D => D.comap g)
        (List.take (B.length - 1)
          ((List.map (transform_ideal_sheaf (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) B)
            ++ [pullback_ideal_sheaf (𝟙 X) Z]).eraseIdx j))) := by
  have := hX
  have := hY
  have := exists_chain_preimage
  subst hZ'
  have hst : ∀ D : X.IdealSheafData,
      (transform_ideal_sheaf (𝟙 X) Z D).comap g
        = transform_ideal_sheaf (𝟙 Y) (Z.comap g) (D.comap g) := fun D =>
    transform_pullback_compatibility (𝟙 X) g (𝟙 Y) g
      (CategoryTheory.IsPullback.id_vert g) Z D int_109
  have hcomp : List.map ((fun D : X.IdealSheafData => D.comap g)
        ∘ transform_ideal_sheaf (𝟙 X) Z) B
      = List.map (transform_ideal_sheaf (𝟙 Y) (Z.comap g))
          (List.map (fun D : X.IdealSheafData => D.comap g) B) := by
    rw [List.map_map]
    exact List.map_congr_left (fun D _ => hst D)
  rw [map_comap_id, map_comap_id,
    take_erase_idx_append_singleton (List.map (transform_ideal_sheaf (𝟙 Y) (Z.comap g)) E)
      (pullback_ideal_sheaf (𝟙 Y) (Z.comap g)) j (E.length - 1) (by simpa using h_le_5530) (by simp),
    take_erase_idx_append_singleton (List.map (transform_ideal_sheaf (𝟙 X) Z) B)
      (pullback_ideal_sheaf (𝟙 X) Z) j (B.length - 1) (by simpa using hj) (by simp),
    ← List.eraseIdx_map, List.map_map, hcomp]
  refine ((SchemeOverField.boundary_list_relation.map (transform_ideal_sheaf (𝟙 Y) (Z.comap g))
    (transform_top_1 (𝟙 Y) (Z.comap g)) h_loc_14001).boundary_relation_erase j ?_).symm
  rw [← List.map_take, ← List.map_take, ← List.map_take, h_loc_24431, List.map_take]

theorem boundary_power_factorization
    (h_arg_6268 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      (∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundary_ideal_sheaf T j hj ^ T.mult = T.ideal)
    (ideal_condition_of_lt_length : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (j : ℕ) (hj : j < T.boundary.length), ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)) :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
        ∀ (E' : List Y.IdealSheafData),
          SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_5530 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary →
            ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
            T.admissible_scheme_with_ideal →
            boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 = (boundary_ideal_sheaf T j hj).comap h →
              boundary_ideal ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 =
                (boundary_ideal T j hj).comap h := by
  intro T hV Y q h eval2_smul_of_is_homogeneous hq E' h_loc_14001 j hj h_le_5530 h_loc_24431 hV' hO hpre
  have h_loc_6777 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞) :=
    (SchemeOverField.order_bound_iff T).1 hO
  have hex : ∃ B : T.scheme.IdealSheafData, boundary_ideal_sheaf T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := h_arg_6268 T hV h_loc_6777 j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have h_loc_21380 : ideal_sheaf_condition_3 (boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530) := by
    have hb := ideal_condition_of_lt_length ((T.pullback_scheme_data Y q h).with_boundary E') hV' j h_le_5530
    have hc := pullback_ideal_sheaf_condition hb
    rwa [ideal_sheaf_pullback_eq_comap, Scheme.IdealSheafData.comap_id] at hc
  have key := degree_transfer_comap h T.ideal (boundary_ideal_sheaf T j hj)
      (boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530) T.mult hpre h_loc_21380 hex
  simp only [boundary_ideal, ideal_sheaf_pullback_eq_comap, Scheme.IdealSheafData.comap_id]
  exact key

theorem boundary_power_divisibility
    (h_arg_2417 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      (∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundary_ideal_sheaf T j hj ^ T.mult = T.ideal)
    (ideal_condition_of_lt_length : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (j : ℕ) (hj : j < T.boundary.length), ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)) :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
        ∀ (E' : List Y.IdealSheafData),
          SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_5530 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary →
            ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
            T.admissible_scheme_with_ideal →
            boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 = (boundary_ideal_sheaf T j hj).comap h →
              SchemeOverField.boundary_list_relation
                (List.take (E'.length - 1)
                  ((boundary_at_index ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530).eraseIdx j))
                (List.map (fun D => D.comap h)
                  (List.take (T.boundary.length - 1) ((boundary_at_index T j hj).eraseIdx j))) := by
  intro T hV Y q h eval2_smul_of_is_homogeneous hq E' h_loc_14001 j hj h_le_5530 h_loc_24431 hV' hO hpre
  have hsmooth : AlgebraicGeometry.Smooth h := eval2_smul_of_is_homogeneous
  have h_loc_8609 : (T.pullback_scheme_data Y q h).boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary :=
    SchemeOverField.pullback_boundary_eq_map T Y q h
  rw [h_loc_8609] at h_loc_14001 h_loc_24431
  exact ideal_morphism_identity_pullback h hV.is_noetherian_of_ideal_morphism hV'.is_noetherian_of_ideal_morphism inferInstance
    (boundary_ideal_sheaf T j hj) (ideal_condition_of_lt_length T hV j hj)
    (boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530) hpre
    T.boundary E' h_loc_14001 j hj h_le_5530 h_loc_24431

theorem resolution_of_boundary_factorization
    (h_arg_6268 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      (∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundary_ideal_sheaf T j hj ^ T.mult = T.ideal)
    (h_arg_13731 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (j : ℕ) (hj : j < T.boundary.length), ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (htop : (boundary_ideal_sheaf T j hj).comap h = ⊤) :
    (boundary_ideal T j hj).comap h = (distinguished_ideal T).comap h := by
  have hex : ∃ B : T.scheme.IdealSheafData, boundary_ideal_sheaf T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := h_arg_6268 T hV hO j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have h_loc_3218 : boundary_ideal_sheaf T j hj ^ T.mult * semilinear_degree_transfer T.ideal (boundary_ideal_sheaf T j hj) T.mult = T.ideal :=
    pow_mul_quotient T.ideal (boundary_ideal_sheaf T j hj) T.mult hex
  have height_linear_forms_le := congrArg (fun I : T.scheme.IdealSheafData => I.comap h) h_loc_3218
  simp only [Scheme.IdealSheafData.ideal_sheaf_comap_mul, Scheme.IdealSheafData.comap_pow, htop,
    top_pow_1, Scheme.IdealSheafData.top_mul] at height_linear_forms_le
  simp only [boundary_ideal, distinguished_ideal, ideal_sheaf_pullback_eq_comap,
    Scheme.IdealSheafData.comap_id]
  exact height_linear_forms_le

theorem boundary_step_of_factorization
    (h_arg_2417 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      (∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundary_ideal_sheaf T j hj ^ T.mult = T.ideal)
    (h_arg_13731 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (j : ℕ) (hj : j < T.boundary.length), ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (htop : (boundary_ideal_sheaf T j hj).comap h = ⊤) :
    SchemeOverField.boundary_list_relation
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((boundary_at_index T j hj).eraseIdx j)))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((boundary_ideals T).eraseIdx j))) := by
  have h_loc_931 : AlgebraicGeometry.IsNoetherian T.scheme := hV.is_noetherian_of_ideal_morphism
  have h_loc_934 : ∀ D : T.scheme.IdealSheafData,
      (transform_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj) D).comap h = D.comap h := by
    intro D
    have hg : ((boundary_ideal_sheaf T j hj).comap (𝟙 T.scheme)).comap h = ⊤ := by
      rw [Scheme.IdealSheafData.comap_id]; exact htop
    have h2 := comap_transform_off_center (𝟙 T.scheme) (boundary_ideal_sheaf T j hj) D h hg
    rw [h2, Scheme.IdealSheafData.comap_id]
  have hlo_118 : boundary_at_index T j hj
      = List.map (transform_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
          (List.map (fun D : T.scheme.IdealSheafData => D.comap (𝟙 T.scheme)) T.boundary)
        ++ [pullback_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)] := rfl
  have hR : boundary_at_index T j hj
      = List.map (transform_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)) T.boundary
        ++ [pullback_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)] := by
    rw [hlo_118, map_comap_id]
  have key : List.map (fun D : T.scheme.IdealSheafData => D.comap h)
        ((List.map (transform_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)) T.boundary).eraseIdx j)
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) (T.boundary.eraseIdx j) := by
    rw [← List.eraseIdx_map, ← List.eraseIdx_map, List.map_map]
    congr 1
    exact List.map_congr_left (fun D _ => h_loc_934 D)
  rw [hR, boundary_ideals_eq T,
    take_erase_idx_append_singleton
      (List.map (transform_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)) T.boundary)
      (pullback_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)) j (T.boundary.length - 1)
      (by simpa using hj) (by simp),
    take_length_pred_erase_idx T.boundary j (T.boundary.length - 1) hj rfl, key]
  exact BlowupSequence.boundary_relation_refl _

theorem boundary_factorization_of_order_bound
    (h_arg_6268 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      (∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundary_ideal_sheaf T j hj ^ T.mult = T.ideal)
    (ideal_condition_of_lt_length : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (j : ℕ) (hj : j < T.boundary.length), ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
    (h_arg_8415 : SchemeOverField.boundary_list_relation E' (T.stable_under_base_changed_endomorphism K f).boundary)
    (h_le_5530 : j < E'.length)
    (h_arg_12047 : List.take (j + 1) E' = List.take (j + 1) (T.stable_under_base_changed_endomorphism K f).boundary)
    (hV' : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing)
    (hpre : boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 =
      (boundary_ideal_sheaf T j hj).comap (base_field_fiber T K f)) :
    boundary_ideal ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 =
      (boundary_ideal T j hj).comap (base_field_fiber T K f) := by
  have hex : ∃ B : T.scheme.IdealSheafData, boundary_ideal_sheaf T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := h_arg_6268 T hV hO j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have h_loc_21380 : ideal_sheaf_condition_3 (boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530) := by
    have hb := ideal_condition_of_lt_length ((T.stable_under_base_changed_endomorphism K f).with_boundary E') hV' j h_le_5530
    have hc := pullback_ideal_sheaf_condition hb
    rwa [ideal_sheaf_pullback_eq_comap, Scheme.IdealSheafData.comap_id] at hc
  have key := degree_transfer_comap (base_field_fiber T K f) T.ideal
      (boundary_ideal_sheaf T j hj)
      (boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530) T.mult hpre h_loc_21380 hex
  simp only [boundary_ideal, ideal_sheaf_pullback_eq_comap, Scheme.IdealSheafData.comap_id]
  exact key

theorem boundary_divisibility_of_order_bound
    (h_arg_2417 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      (∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundary_ideal_sheaf T j hj ^ T.mult = T.ideal)
    (ideal_condition_of_lt_length : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (j : ℕ) (hj : j < T.boundary.length), ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (h_arg_1747 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
    (h_loc_14001 : SchemeOverField.boundary_list_relation E' (T.stable_under_base_changed_endomorphism K f).boundary)
    (h_le_5530 : j < E'.length)
    (h_loc_24431 : List.take (j + 1) E' = List.take (j + 1) (T.stable_under_base_changed_endomorphism K f).boundary)
    (hV' : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing)
    (hpre : boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 =
      (boundary_ideal_sheaf T j hj).comap (base_field_fiber T K f)) :
    SchemeOverField.boundary_list_relation
      (List.take (E'.length - 1)
        ((boundary_at_index ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530).eraseIdx j))
      (List.map (fun D => D.comap (base_field_fiber T K f))
        (List.take (T.boundary.length - 1) ((boundary_at_index T j hj).eraseIdx j))) := by
  have h_loc_8609 : (T.stable_under_base_changed_endomorphism K f).boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap (base_field_fiber T K f))
          T.boundary := SchemeOverField.base_change_boundary T K f
  rw [h_loc_8609] at h_loc_14001 h_loc_24431
  exact ideal_morphism_identity_pullback (base_field_fiber T K f) hV.is_noetherian_of_ideal_morphism
    hV'.is_noetherian_of_ideal_morphism inferInstance
    (boundary_ideal_sheaf T j hj) (ideal_condition_of_lt_length T hV j hj)
    (boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530) hpre
    T.boundary E' h_loc_14001.symm j hj h_le_5530 h_loc_24431

end SchemeGeometry

end SchemeGeometry_7

end
