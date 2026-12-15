import Mathlib
import R.FiniteBlowupSequenceOfRelation_M78985
import R.PlaneInterpolationBound_M40628
import R.NonemptyOrderLocus_M10459
import R.IdealSheafMulMono_M23363
import R.StableUnderBaseChangedEndomorphism_M91027
import R.NoetherianTowerStage_M68916
import R.ExistsRootReflectionMatrix_M99844
import R.ExistsPrimeLeOfDerivativeDetNotMem_M16430
import R.TowerOfCentersLength_M04346
import R.DerivationCompatibilityOfBasis_M93968
import R.IntegralLieBracketBasis_M20838
import R.ExistsBoundAfterMatrixMap_M81686
import R.EventuallySiegelFamilyEstimate_M85715
import R.EventuallySiegelFamilyEstimate_M11996
import R.IdealMorphismTransport_M92362
import R.ResolutionStepOfSmooth_M49351
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.SmoothOfIsPullback_M58775
import R.ProperCenterCondition_M47130
import R.LocallyNoetherianTowerObj_M62695
import R.SchemeTowerIso_M17476
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.IdealListProperty_M16639
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry_3

section Lists

variable {Y : Scheme.{u}}

theorem boundary_relation_refl (L : List Y.IdealSheafData) : SchemeOverField.boundary_list_relation L L :=
  SchemeOverField.boundary_list_relation.exists_root_reflection_matrix L

theorem boundary_list_relation_symm {L L' : List Y.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation L L') : SchemeOverField.boundary_list_relation L' L :=
  h.symm

theorem transform_boundary_related_1 (L : List Y.IdealSheafData) :
    SchemeOverField.boundary_list_relation (SchemeOverField.transform_ideal_sheaves L) L := by
  rw [SchemeOverField.boundary_relation_iff_transform_eq]
  induction L with
  | nil => simp [SchemeOverField.transform_ideal_sheaves]
  | cons D L h_arg_8952 =>
    by_cases h : D = ⊤
    · simp [SchemeOverField.transform_ideal_sheaves, h]
    · simp [SchemeOverField.transform_ideal_sheaves, h]

theorem boundary_relation_append_2 {L₁ L₂ L₁' L₂' : List Y.IdealSheafData}
    (h₁ : SchemeOverField.boundary_list_relation L₁ L₁')
    (h₂ : SchemeOverField.boundary_list_relation L₂ L₂') :
    SchemeOverField.boundary_list_relation (L₁ ++ L₂) (L₁' ++ L₂') :=
  h₁.boundary_relation_append h₂

theorem boundary_relation_cons {D : Y.IdealSheafData} {L L' : List Y.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation L L') :
    SchemeOverField.boundary_list_relation (D :: L) (D :: L') :=
  boundary_relation_append_2 (boundary_relation_refl [D]) h

theorem boundary_list_relation_transport {L₁ L₂ L₁' L₂' : List Y.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation (L₁ ++ L₂) (L₁' ++ L₂'))
    (h₁ : SchemeOverField.boundary_list_relation L₁ L₁') :
    SchemeOverField.boundary_list_relation L₂ L₂' := by
  rw [SchemeOverField.boundary_relation_iff_transform_eq] at h h₁ ⊢
  rw [SchemeOverField.transform_ideal_sheaves_append, SchemeOverField.transform_ideal_sheaves_append, h₁] at h
  exact List.append_cancel_left h

theorem boundary_relation_singleton_top_nil :
    SchemeOverField.boundary_list_relation [(⊤ : Y.IdealSheafData)] ([] : List Y.IdealSheafData) := by
  rw [SchemeOverField.boundary_relation_iff_transform_eq]
  simp [SchemeOverField.transform_ideal_sheaves]

private theorem transform_singleton_top {Z : Scheme.{u}} :
    SchemeOverField.transform_ideal_sheaves [(⊤ : Z.IdealSheafData)] = [] := by
  simp [SchemeOverField.transform_ideal_sheaves]

theorem boundary_relation_append_1 {L L' : List Y.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation L L') :
    SchemeOverField.boundary_list_relation (L ++ [(⊤ : Y.IdealSheafData)]) L' := by
  rw [SchemeOverField.boundary_relation_iff_transform_eq] at h ⊢
  rw [SchemeOverField.transform_ideal_sheaves_append, h, transform_singleton_top, List.append_nil]

end Lists

@[reducible] noncomputable def pullback_scheme_with_ideal (S : SchemeOverField.{u}) {X' : Scheme.{u}}
    (q : X' ⟶ S.scheme) : SchemeOverField.{u} :=
  @SchemeOverField.mk S.base S.instField X' (q ≫ S.structure_morphism_to_spec) (S.ideal.comap q) S.mult
    (SchemeOverField.transform_ideal_sheaves (S.boundary.map fun D => D.comap q))

section Splitting

theorem transform_empty_list_terminal (R : SchemeOverField.{u})
    (t : IdealSheafTowerWithProjections R.structure_morphism_to_spec R.ideal R.mult R.boundary) :
    t.boundary t.length =
      R.boundary.map (t.eventually_siegel_family_estimate t.length) ++
        t.transform_ideal_list_2 ([] : List R.scheme.IdealSheafData) t.length := by
  rw [← IdealSheafTowerWithProjections.transform_list_eq_boundary t t.length le_rfl, ← SchemeTowerOver.transform_ideal_list_append_1,
    List.append_nil]

theorem boundary_length_le_terminal (R : SchemeOverField.{u})
    (t : IdealSheafTowerWithProjections R.structure_morphism_to_spec R.ideal R.mult R.boundary) :
    R.boundary.length ≤ (t.boundary t.length).length := by
  have h : t.transform_ideal_list_2 R.boundary t.length = t.boundary t.length :=
    IdealSheafTowerWithProjections.transform_list_eq_boundary t t.length le_rfl
  have h3 : (t.boundary t.length).length = R.boundary.length + t.length := by
    rw [← h]
    exact SchemeTowerOver.length_transform_ideal_list _ _ _
  omega

theorem terminal_boundary_transform (R : SchemeOverField.{u})
    (t : IdealSheafTowerWithProjections R.structure_morphism_to_spec R.ideal R.mult R.boundary)
    (i : ℕ) (hi : i < R.boundary.length) :
    (t.boundary t.length)[i]'(lt_of_lt_of_le hi (boundary_length_le_terminal R t)) =
      t.eventually_siegel_family_estimate t.length (R.boundary[i]'hi) := by
  have is_unit_of_matrix_base_change : i < (R.boundary.map (t.eventually_siegel_family_estimate t.length)).length := by
    simpa using hi
  have h := transform_empty_list_terminal R t
  rw [List.getElem_of_eq h, List.getElem_append_left is_unit_of_matrix_base_change, List.getElem_map]

theorem drop_transformed_boundary (R : SchemeOverField.{u})
    (t : IdealSheafTowerWithProjections R.structure_morphism_to_spec R.ideal R.mult R.boundary) :
    (t.boundary t.length).drop R.boundary.length =
      t.transform_ideal_list_2 ([] : List R.scheme.IdealSheafData) t.length := by
  rw [transform_empty_list_terminal R t]
  exact List.drop_left' (by simp)

theorem take_transformed_boundary (R : SchemeOverField.{u})
    (t : IdealSheafTowerWithProjections R.structure_morphism_to_spec R.ideal R.mult R.boundary) :
    (t.boundary t.length).take R.boundary.length =
      R.boundary.map (t.eventually_siegel_family_estimate t.length) := by
  rw [transform_empty_list_terminal R t]
  simp

end Splitting

section Count

noncomputable def pullback_ideal_order (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (n : ℕ) : ℕ :=
  (SchemeOverField.transform_ideal_sheaves ((S.boundary.take n).map fun D => D.comap q)).length

@[simp] theorem pullback_ideal_order_zero (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    pullback_ideal_order S q 0 = 0 := by
  simp [pullback_ideal_order, SchemeOverField.transform_ideal_sheaves]

theorem pullback_ideal_order_succ_of_top (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (h_loc_24891 : (S.boundary[i]'hi).comap q = ⊤) :
    pullback_ideal_order S q (i + 1) = pullback_ideal_order S q i := by
  have h : S.boundary.take (i + 1) = S.boundary.take i ++ S.boundary[i]?.toList :=
    List.take_add_one
  rw [List.getElem?_eq_getElem hi] at h
  have h_loc_24431 : S.boundary.take (i + 1) = S.boundary.take i ++ [S.boundary[i]'hi] := h
  unfold pullback_ideal_order
  rw [h_loc_24431]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [SchemeOverField.transform_ideal_sheaves_append, h_loc_24891, transform_singleton_top, List.append_nil]

private theorem transform_singleton_of_ne_top_1 {Z : Scheme.{u}} (D : Z.IdealSheafData)
    (h : D ≠ ⊤) : SchemeOverField.transform_ideal_sheaves [D] = [D] := by
  simp [SchemeOverField.transform_ideal_sheaves, h]

theorem pullback_order_succ_of_ne_top (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (h_loc_9472 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    pullback_ideal_order S q (i + 1) = pullback_ideal_order S q i + 1 := by
  have h : S.boundary.take (i + 1) = S.boundary.take i ++ S.boundary[i]?.toList :=
    List.take_add_one
  rw [List.getElem?_eq_getElem hi] at h
  have h_loc_24431 : S.boundary.take (i + 1) = S.boundary.take i ++ [S.boundary[i]'hi] := h
  unfold pullback_ideal_order
  rw [h_loc_24431]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [SchemeOverField.transform_ideal_sheaves_append, transform_singleton_of_ne_top_1 _ h_loc_9472,
    List.length_append]
  simp

theorem pullback_ideal_order_eq_boundary_length (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    pullback_ideal_order S q S.boundary.length = (pullback_scheme_with_ideal S q).boundary.length := by
  have h : S.boundary.take S.boundary.length = S.boundary := by simp
  show (SchemeOverField.transform_ideal_sheaves ((S.boundary.take S.boundary.length).map
      fun D => D.comap q)).length = (pullback_scheme_with_ideal S q).boundary.length
  rw [h]

theorem pullback_index_lt_boundary_length (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (h_loc_9472 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    pullback_ideal_order S q i < (pullback_scheme_with_ideal S q).boundary.length := by
  have hsucc := pullback_order_succ_of_ne_top S q i hi h_loc_9472
  have is_unit_of_matrix_base_change : (S.boundary.map fun D => D.comap q) =
      ((S.boundary.take (i + 1)).map fun D => D.comap q) ++
        ((S.boundary.drop (i + 1)).map fun D => D.comap q) := by
    rw [← List.map_append, List.take_append_drop]
  have hlen : (pullback_scheme_with_ideal S q).boundary.length =
      (SchemeOverField.transform_ideal_sheaves ((S.boundary.take (i + 1)).map fun D => D.comap q)).length +
        (SchemeOverField.transform_ideal_sheaves
          ((S.boundary.drop (i + 1)).map fun D => D.comap q)).length := by
    show (SchemeOverField.transform_ideal_sheaves (S.boundary.map fun D => D.comap q)).length = _
    rw [is_unit_of_matrix_base_change, SchemeOverField.transform_ideal_sheaves_append, List.length_append]
  have h_loc_20176 : pullback_ideal_order S q (i + 1) =
      (SchemeOverField.transform_ideal_sheaves ((S.boundary.take (i + 1)).map fun D => D.comap q)).length := rfl
  omega

private theorem h_arg_9111.{v} {α : Type v} (l l' : List α) (n n' : ℕ)
    (hl : l = l') (hn : n = n') (h : n < l.length) (h' : n' < l'.length) :
    l[n]'h = l'[n']'h' := by
  subst hl
  subst hn
  rfl

private theorem h_arg_1271.{v} {α : Type v} :
    ∀ (A : List α) (x : α) (B : List α) (h : A.length < (A ++ x :: B).length),
      (A ++ x :: B)[A.length]'h = x := by
  intro A
  induction A with
  | nil => intro x B h; rfl
  | cons a t ih =>
      intro x B h
      have hb : t.length < (t ++ x :: B).length := by
        rw [List.length_append, List.length_cons]
        omega
      exact ih x B hb

private theorem transform_cons {Z : Scheme.{u}} (D : Z.IdealSheafData) (hD : D ≠ ⊤)
    (L : List Z.IdealSheafData) :
    SchemeOverField.transform_ideal_sheaves (D :: L) = D :: SchemeOverField.transform_ideal_sheaves L := by
  have h : SchemeOverField.transform_ideal_sheaves ([D] ++ L)
      = SchemeOverField.transform_ideal_sheaves [D] ++ SchemeOverField.transform_ideal_sheaves L := by
    rw [SchemeOverField.transform_ideal_sheaves_append]
  rw [transform_singleton_of_ne_top_1 D hD] at h
  simpa using h

theorem get_pullback_boundary (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (h_loc_9472 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    (pullback_scheme_with_ideal S q).boundary[pullback_ideal_order S q i]'(pullback_index_lt_boundary_length S q i hi h_loc_9472) =
      (S.boundary[i]'hi).comap q := by
  have h_loc_14014 : S.boundary.drop i = (S.boundary[i]'hi) :: S.boundary.drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  have hsplit : S.boundary
      = S.boundary.take i ++ ((S.boundary[i]'hi) :: S.boundary.drop (i + 1)) := by
    rw [← h_loc_14014, List.take_append_drop]
  have h_loc_22978 : S.boundary.map (fun D => D.comap q)
      = (S.boundary.take i).map (fun D => D.comap q)
        ++ ((S.boundary[i]'hi).comap q :: (S.boundary.drop (i + 1)).map (fun D => D.comap q)) := by
    conv_lhs => rw [hsplit]
    simp only [List.map_append, List.map_cons]
  have h_loc_17647 : SchemeOverField.transform_ideal_sheaves (S.boundary.map (fun D => D.comap q))
      = SchemeOverField.transform_ideal_sheaves ((S.boundary.take i).map (fun D => D.comap q))
        ++ ((S.boundary[i]'hi).comap q ::
            SchemeOverField.transform_ideal_sheaves ((S.boundary.drop (i + 1)).map (fun D => D.comap q))) := by
    rw [h_loc_22978, SchemeOverField.transform_ideal_sheaves_append, transform_cons _ h_loc_9472]
  have hlt : (SchemeOverField.transform_ideal_sheaves ((S.boundary.take i).map (fun D => D.comap q))).length
      < (SchemeOverField.transform_ideal_sheaves (S.boundary.map (fun D => D.comap q))).length := by
    rw [h_loc_17647, List.length_append, List.length_cons]
    omega
  have hbound :
      (SchemeOverField.transform_ideal_sheaves ((S.boundary.take i).map (fun D => D.comap q))).length
      < (SchemeOverField.transform_ideal_sheaves ((S.boundary.take i).map (fun D => D.comap q))
          ++ ((S.boundary[i]'hi).comap q ::
            SchemeOverField.transform_ideal_sheaves
              ((S.boundary.drop (i + 1)).map (fun D => D.comap q)))).length := by
    rw [List.length_append, List.length_cons]
    omega
  have denominator_mul_height_le_prod : (pullback_scheme_with_ideal S q).boundary
      = SchemeOverField.transform_ideal_sheaves (S.boundary.map (fun D => D.comap q)) := rfl
  have aev_102 : pullback_ideal_order S q i
      = (SchemeOverField.transform_ideal_sheaves ((S.boundary.take i).map (fun D => D.comap q))).length := rfl
  have main :
      (SchemeOverField.transform_ideal_sheaves (S.boundary.map (fun D => D.comap q)))[
        (SchemeOverField.transform_ideal_sheaves ((S.boundary.take i).map (fun D => D.comap q))).length]'hlt
        = (S.boundary[i]'hi).comap q :=
    (h_arg_9111 _ _ _ _ h_loc_17647 rfl hlt hbound).trans
      (h_arg_1271 _ _ _ hbound)
  exact (h_arg_9111 _ _ _ _ denominator_mul_height_le_prod aev_102 (pullback_index_lt_boundary_length S q i hi h_loc_9472) hlt).trans main

end Count

section Comparison

variable (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
  (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
  (s' : IdealSheafTowerWithProjections (pullback_scheme_with_ideal S q).structure_morphism_to_spec (pullback_scheme_with_ideal S q).ideal
      (pullback_scheme_with_ideal S q).mult (pullback_scheme_with_ideal S q).boundary)
  (D : ReindexedSchemeTowerMap q s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)

theorem terminal_map_proj :
    D.terminal_tower_map ≫ s.proj s.length = s'.proj s'.length ≫ q := by
  have h := D.terminal_square_is_pullback.w
  have e1 : s.boundary_tower_of_maximal.toBlowupSequence_1.structure_morphism_to_spec s.boundary_tower_of_maximal.toBlowupSequence_1.length
      = s.proj s.length := tower_boundary_eq s _
  have e2 : s'.boundary_tower_of_maximal.toBlowupSequence_1.structure_morphism_to_spec s'.boundary_tower_of_maximal.toBlowupSequence_1.length
      = s'.proj s'.length := tower_boundary_eq s' _
  rw [e1, e2] at h
  exact h

theorem terminal_map_naturality :
    D.terminal_tower_map ≫ (s.proj s.length ≫ S.structure_morphism_to_spec) =
      s'.proj s'.length ≫ (q ≫ S.structure_morphism_to_spec) := by
  have h := terminal_map_proj S q s s' D
  have h2 : (D.terminal_tower_map ≫ s.proj s.length) ≫ S.structure_morphism_to_spec
      = (s'.proj s'.length ≫ q) ≫ S.structure_morphism_to_spec :=
    congrArg (fun f => CategoryStruct.comp f S.structure_morphism_to_spec) h
  exact (Category.assoc D.terminal_tower_map (s.proj s.length) S.structure_morphism_to_spec).symm.trans
    (h2.trans (Category.assoc (s'.proj s'.length) q S.structure_morphism_to_spec))

theorem terminal_boundary_related [AlgebraicGeometry.Smooth q] (h_arg_5373 : ProperCenterCondition.{u})
    (hV : S.theta_value_entry_nonvanishing) (hV' : (pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing) :
    s'.ideal s'.length = (s.ideal s.length).comap D.terminal_tower_map ∧
      SchemeOverField.boundary_list_relation (s'.boundary s'.length)
        ((s.boundary s.length).map fun A => A.comap D.terminal_tower_map) := by
  have h_loc_19491 : AlgebraicGeometry.Flat q := inferInstance
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    exact IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hV s.boundary_tower_of_maximal i hi
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    exact IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hV' s'.boundary_tower_of_maximal j hj
  exact ReindexedSchemeTowerMap.flat_pullback_ideal_property s s' D rfl
    (transform_boundary_related_1 (S.boundary.map fun A => A.comap q)) hN hN'

private theorem comap_of_comp_eq {A B C : Scheme.{u}} (e : A ⟶ B) (f : A ⟶ C)
    (g : B ⟶ C) (h : e ≫ g = f) (M : C.IdealSheafData) :
    M.comap f = (M.comap g).comap e := by
  subst h
  simp [Scheme.IdealSheafData.comap_comp]

theorem terminal_transform_comap [AlgebraicGeometry.Flat q] (h_arg_5373 : ProperCenterCondition.{u})
    (hV : S.theta_value_entry_nonvanishing) (hV' : (pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing) (M : S.scheme.IdealSheafData) :
    (s.eventually_siegel_family_estimate s.length M).comap D.terminal_tower_map = s'.eventually_siegel_family_estimate s'.length (M.comap q) := by
  have h_loc_25096 : s.boundary_tower_of_maximal.toBlowupSequence_1.structure_morphism_to_spec 0 = s.isoZero.hom := by
    rw [tower_boundary_eq s 0, IdealSheafTowerWithProjections.ideal_tower_proj,
      SchemeTowerOver.proj_zero_1]
  have h_loc_5252 : s'.boundary_tower_of_maximal.toBlowupSequence_1.structure_morphism_to_spec 0 = s'.isoZero.hom := by
    rw [tower_boundary_eq s' 0, IdealSheafTowerWithProjections.ideal_tower_proj,
      SchemeTowerOver.proj_zero_1]
  have hsq := ReindexedSchemeTowerMap.stage_structure_map_commutes D 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  rw [h_loc_25096, h_loc_5252] at hsq
  have hs : s.eventually_siegel_family_estimate 0 M = M.comap s.isoZero.hom := SchemeTowerOver.transform_tower_zero _ M
  have hs' : s'.eventually_siegel_family_estimate 0 (M.comap q) = (M.comap q).comap s'.isoZero.hom :=
    SchemeTowerOver.transform_tower_zero _ (M.comap q)
  have h1 : (M.comap q).comap s'.isoZero.hom = M.comap (s'.isoZero.hom ≫ q) :=
    (comap_of_comp_eq s'.isoZero.hom (s'.isoZero.hom ≫ q) q rfl M).symm
  have h2 : M.comap (s'.isoZero.hom ≫ q)
      = (M.comap s.isoZero.hom).comap (D.extend_by_product_map 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    comap_of_comp_eq (D.extend_by_product_map 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      (s'.isoZero.hom ≫ q) s.isoZero.hom hsq M
  have h3 : (M.comap s.isoZero.hom).comap (D.extend_by_product_map 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      = (s.eventually_siegel_family_estimate 0 M).comap (D.extend_by_product_map 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    congrArg (fun I : (s.obj 0).IdealSheafData =>
      I.comap (D.extend_by_product_map 0 (Nat.zero_le _) 0 (Nat.zero_le _))) hs.symm
  have house_zero_2 : s'.eventually_siegel_family_estimate 0 (M.comap q)
      = (s.eventually_siegel_family_estimate 0 M).comap (D.extend_by_product_map 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    hs'.trans (h1.trans (h2.trans h3))
  refine (ReindexedSchemeTowerMap.transform_tower_comparison D (fun i => s.eventually_siegel_family_estimate i M)
    (fun j => s'.eventually_siegel_family_estimate j (M.comap q)) ?_ ?_ house_zero_2 ?_ ?_).symm
  · intro i hi
    exact IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hV s.boundary_tower_of_maximal i hi
  · intro j hj
    exact IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hV' s'.boundary_tower_of_maximal j hj
  · intro i _
    exact SchemeTowerOver.transform_tower_succ _ i M
  · intro j _
    exact SchemeTowerOver.transform_tower_succ _ j (M.comap q)

theorem terminal_boundary_comap_eq_top [AlgebraicGeometry.Flat q] (h_loc_6437 : ProperCenterCondition.{u})
    (hV : S.theta_value_entry_nonvanishing) (hV' : (pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing)
    (i : ℕ) (hi : i < S.boundary.length) (h_loc_24891 : (S.boundary[i]'hi).comap q = ⊤) :
    ((s.boundary s.length)[i]'(lt_of_lt_of_le hi (boundary_length_le_terminal S s))).comap D.terminal_tower_map =
      ⊤ := by
  have h1 : (s.boundary s.length)[i]'(lt_of_lt_of_le hi (boundary_length_le_terminal S s))
      = s.eventually_siegel_family_estimate s.length (S.boundary[i]'hi) := terminal_boundary_transform S s i hi
  have h2 := terminal_transform_comap S q s s' D h_loc_6437 hV hV' (S.boundary[i]'hi)
  rw [h1, h2, h_loc_24891, SchemeTowerOver.tower_transform_top]
  rfl

theorem terminal_boundary_comap_ne_top [AlgebraicGeometry.Flat q] (h_loc_6437 : ProperCenterCondition.{u})
    (hV : S.theta_value_entry_nonvanishing) (hV' : (pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing)
    (i : ℕ) (hi : i < S.boundary.length) (h_loc_9472 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    ((s.boundary s.length)[i]'(lt_of_lt_of_le hi (boundary_length_le_terminal S s))).comap D.terminal_tower_map =
      (s'.boundary s'.length)[pullback_ideal_order S q i]'(lt_of_lt_of_le
        (pullback_index_lt_boundary_length S q i hi h_loc_9472) (boundary_length_le_terminal (pullback_scheme_with_ideal S q) s')) := by
  have h1 := terminal_boundary_transform S s i hi
  have h2 := terminal_boundary_transform (pullback_scheme_with_ideal S q) s' (pullback_ideal_order S q i)
    (pullback_index_lt_boundary_length S q i hi h_loc_9472)
  have h3 := get_pullback_boundary S q i hi h_loc_9472
  rw [h1, h2, h3]
  exact terminal_transform_comap S q s s' D h_loc_6437 hV hV' (S.boundary[i]'hi)

private theorem boundary_relation_map_take {Y Z : Scheme.{u}}
    (f : Y.IdealSheafData → Z.IdealSheafData) (L : List Y.IdealSheafData) (n : ℕ)
    (hn : n < L.length) (hf : f (L[n]'hn) = ⊤) (M : List Z.IdealSheafData)
    (h : SchemeOverField.boundary_list_relation ((L.take n).map f) M) :
    SchemeOverField.boundary_list_relation ((L.take (n + 1)).map f) M := by
  rw [List.take_succ_eq_append_getElem hn, List.map_append, List.map_cons, List.map_nil, hf]
  exact boundary_relation_append_1 h

private theorem boundary_relation_of_get_eq {Y Z : Scheme.{u}}
    (f : Y.IdealSheafData → Z.IdealSheafData) (L : List Y.IdealSheafData) (n : ℕ)
    (hn : n < L.length) (M : List Z.IdealSheafData) (m : ℕ) (hm : m < M.length)
    (hf : f (L[n]'hn) = M[m]'hm)
    (h : SchemeOverField.boundary_list_relation ((L.take n).map f) (M.take m)) :
    SchemeOverField.boundary_list_relation ((L.take (n + 1)).map f) (M.take (m + 1)) := by
  rw [List.take_succ_eq_append_getElem hn, List.take_succ_eq_append_getElem hm, List.map_append,
    List.map_cons, List.map_nil, hf]
  exact boundary_relation_append_2 h (boundary_relation_refl _)

theorem take_boundary_terminal_comap [AlgebraicGeometry.Flat q] (h_loc_6437 : ProperCenterCondition.{u})
    (hV : S.theta_value_entry_nonvanishing) (hV' : (pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing) :
    ∀ n : ℕ, n ≤ S.boundary.length →
      SchemeOverField.boundary_list_relation
        (((s.boundary s.length).take n).map fun A => A.comap D.terminal_tower_map)
        ((s'.boundary s'.length).take (pullback_ideal_order S q n)) := by
  intro n
  induction n with
  | zero =>
      intro _
      rw [pullback_ideal_order_zero]
      simp only [List.take_zero, List.map_nil]
      exact boundary_relation_refl _
  | succ n ih =>
      intro hn
      have hi : n < S.boundary.length := by omega
      have ihn := ih (le_of_lt hi)
      have hnlt : n < (s.boundary s.length).length :=
        lt_of_lt_of_le hi (boundary_length_le_terminal S s)
      by_cases h_loc_24891 : (S.boundary[n]'hi).comap q = ⊤
      · have aev_102 : pullback_ideal_order S q (n + 1) = pullback_ideal_order S q n :=
          pullback_ideal_order_succ_of_top S q n hi h_loc_24891
        have htop : ((s.boundary s.length)[n]'hnlt).comap D.terminal_tower_map = ⊤ :=
          terminal_boundary_comap_eq_top S q s s' D h_loc_6437 hV hV' n hi h_loc_24891
        rw [aev_102]
        exact boundary_relation_map_take (fun A => A.comap D.terminal_tower_map)
          (s.boundary s.length) n hnlt htop _ ihn
      · have aev_102 : pullback_ideal_order S q (n + 1) = pullback_ideal_order S q n + 1 :=
          pullback_order_succ_of_ne_top S q n hi h_loc_24891
        have h_lt_197 : pullback_ideal_order S q n < (s'.boundary s'.length).length :=
          lt_of_lt_of_le (pullback_index_lt_boundary_length S q n hi h_loc_24891)
            (boundary_length_le_terminal (pullback_scheme_with_ideal S q) s')
        have hgp : ((s.boundary s.length)[n]'hnlt).comap D.terminal_tower_map
            = (s'.boundary s'.length)[pullback_ideal_order S q n]'h_lt_197 :=
          terminal_boundary_comap_ne_top S q s s' D h_loc_6437 hV hV' n hi h_loc_24891
        rw [aev_102]
        exact boundary_relation_of_get_eq (fun A => A.comap D.terminal_tower_map)
          (s.boundary s.length) n hnlt (s'.boundary s'.length) (pullback_ideal_order S q n) h_lt_197 hgp ihn

private theorem boundary_relation_congr {Z : Scheme.{u}}
    {L L' M M' : List Z.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation L M) (hL : L' = L) (hM : M' = M) :
    SchemeOverField.boundary_list_relation L' M' := by
  subst hL
  subst hM
  exact h

theorem pullback_boundary_drop [AlgebraicGeometry.Flat q] (h_loc_6437 : ProperCenterCondition.{u})
    (hV : S.theta_value_entry_nonvanishing) (hV' : (pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing) :
    SchemeOverField.boundary_list_relation
      ((s'.boundary s'.length).drop (pullback_scheme_with_ideal S q).boundary.length)
      (((s.boundary s.length).drop S.boundary.length).map fun A => A.comap D.terminal_tower_map) := by
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    exact IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hV s.boundary_tower_of_maximal i hi
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    exact IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hV' s'.boundary_tower_of_maximal j hj
  have h_loc_12449 : SchemeOverField.boundary_list_relation (s'.boundary s'.length)
      ((s.boundary s.length).map fun A => A.comap D.terminal_tower_map) :=
    (ReindexedSchemeTowerMap.flat_pullback_ideal_property s s' D rfl
      (transform_boundary_related_1 (S.boundary.map fun A => A.comap q)) hN hN').2
  have h_loc_24431 := take_boundary_terminal_comap S q s s' D h_loc_6437 hV hV' S.boundary.length le_rfl
  rw [pullback_ideal_order_eq_boundary_length] at h_loc_24431
  have h_loc_8867 : (s'.boundary s'.length).take (pullback_scheme_with_ideal S q).boundary.length ++
      (s'.boundary s'.length).drop (pullback_scheme_with_ideal S q).boundary.length = s'.boundary s'.length :=
    List.take_append_drop _ _
  have hsplit : (((s.boundary s.length).take S.boundary.length).map fun A => A.comap D.terminal_tower_map) ++
      (((s.boundary s.length).drop S.boundary.length).map fun A => A.comap D.terminal_tower_map) =
      (s.boundary s.length).map fun A => A.comap D.terminal_tower_map := by
    rw [← List.map_append, List.take_append_drop]
  refine boundary_list_relation_transport ?_ h_loc_24431.symm
  exact boundary_relation_congr h_loc_12449 h_loc_8867 hsplit

private theorem finite_type_scheme_comparison (k : Type u) [Field k] [IsNoetherianRing k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X)
    (commuting_matrix_polynomial_relation : AlgebraicGeometry.Smooth p) (hfp : AlgebraicGeometry.LocallyOfFiniteType p)
    (h_loc_20222 : AlgebraicGeometry.Smooth h)
    (hfc : AlgebraicGeometry.LocallyOfFiniteType (h ≫ p))
    (I : X.IdealSheafData) (m : ℕ) :
    SchemeGeometry_7.relative_ideal_filtration k (h ≫ p) (I.comap h) m = (SchemeGeometry_7.relative_ideal_filtration k p I m).comap h := by
  have := commuting_matrix_polynomial_relation
  have := hfp
  have := h_loc_20222
  have := hfc
  exact SchemeGeometry_7.smooth_scheme_pullback k p h I m

private theorem ideal_tower_congr (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p p' : X ⟶ Spec (CommRingCat.of k))
    (hf : AlgebraicGeometry.LocallyOfFiniteType p)
    (hf' : AlgebraicGeometry.LocallyOfFiniteType p')
    (hp : p = p') (I I' : X.IdealSheafData) (hI : I = I') (m : ℕ) :
    SchemeGeometry_7.relative_ideal_filtration k p I m = SchemeGeometry_7.relative_ideal_filtration k p' I' m := by
  subst hI
  subst hp
  rfl

theorem terminal_pullback_smoothness [AlgebraicGeometry.Smooth q] (h_loc_6437 : ProperCenterCondition.{u})
    (hV : S.theta_value_entry_nonvanishing) (hV' : (pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing)
    (h_loc_16636 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (h_finite_37 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (pullback_scheme_with_ideal S q).structure_morphism_to_spec))
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structure_morphism_to_spec)) :
    (SchemeConstructions.terminal_ideal_sheaf_1 S s h_loc_16636).comap D.terminal_tower_map = SchemeConstructions.terminal_ideal_sheaf_1 (pullback_scheme_with_ideal S q) s' h_finite_37 := by
  have h_loc_2644 : AlgebraicGeometry.Smooth D.terminal_tower_map := ReindexedSchemeTowerMap.smooth_terminal_tower_map D
  have hcomp : D.terminal_tower_map ≫ (s.proj s.length ≫ S.structure_morphism_to_spec)
      = s'.proj s'.length ≫ (q ≫ S.structure_morphism_to_spec) := terminal_map_naturality S q s s' D
  have h_finite_68 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (q ≫ S.structure_morphism_to_spec)) := h_finite_37
  have h_finite_127 : AlgebraicGeometry.LocallyOfFiniteType
      (D.terminal_tower_map ≫ (s.proj s.length ≫ S.structure_morphism_to_spec)) := by
    rw [hcomp]
    exact h_finite_68
  have local_valuation_transfer_of_variable_family : s'.ideal s'.length = (s.ideal s.length).comap D.terminal_tower_map :=
    (terminal_boundary_related S q s s' D h_loc_6437 hV hV').1
  have e1 := SchemeConstructions.terminal_ideal_eq_1 S s h_loc_16636
  have e2 := SchemeConstructions.terminal_ideal_eq_1 (pullback_scheme_with_ideal S q) s' h_finite_37
  have h1 : (SchemeConstructions.terminal_ideal_sheaf_1 S s h_loc_16636).comap D.terminal_tower_map
      = (SchemeGeometry_7.relative_ideal_filtration S.base (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length)
          S.mult).comap D.terminal_tower_map :=
    congrArg (fun J : (s.obj s.length).IdealSheafData => J.comap D.terminal_tower_map) e1
  have h2 := finite_type_scheme_comparison S.base (s.proj s.length ≫ S.structure_morphism_to_spec) D.terminal_tower_map
    eval2_smul_of_is_homogeneous h_loc_16636 h_loc_2644 h_finite_127 (s.ideal s.length) S.mult
  have h3 := ideal_tower_congr S.base (D.terminal_tower_map ≫ (s.proj s.length ≫ S.structure_morphism_to_spec))
    (s'.proj s'.length ≫ (q ≫ S.structure_morphism_to_spec)) h_finite_127 h_finite_68 hcomp
    ((s.ideal s.length).comap D.terminal_tower_map) (s'.ideal s'.length) local_valuation_transfer_of_variable_family.symm S.mult
  have h4 : SchemeGeometry_7.relative_ideal_filtration S.base (s'.proj s'.length ≫ (q ≫ S.structure_morphism_to_spec))
      (s'.ideal s'.length) S.mult = SchemeConstructions.terminal_ideal_sheaf_1 (pullback_scheme_with_ideal S q) s' h_finite_37 := e2.symm
  exact h1.trans (h2.symm.trans (h3.trans h4))

private theorem scheme_with_ideal_congr {k : Type u} [inst : Field k] {X : Scheme.{u}}
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData}
    (hp : p = p') (hI : I = I') (hm : m = m') (hE : E = E') :
    SchemeOverField.mk k X p I m E = SchemeOverField.mk k X p' I' m' E' := by
  subst hp
  subst hI
  subst hm
  subst hE
  rfl

theorem terminal_pullback_compatibility [AlgebraicGeometry.Smooth q] (h_loc_6437 : ProperCenterCondition.{u})
    (hV : S.theta_value_entry_nonvanishing) (hV' : (pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing)
    (h_loc_16636 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (h_finite_37 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (pullback_scheme_with_ideal S q).structure_morphism_to_spec))
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep h_loc_24923 : ℕ) :
    ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).pullback_scheme_data (s'.obj s'.length)
          (D.terminal_tower_map ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec)
          D.terminal_tower_map).with_boundary
        (@List.append (s'.obj s'.length).IdealSheafData
          (extra.map fun A => A.comap D.terminal_tower_map)
          ((s'.boundary s'.length).drop h_loc_24923)) =
      SchemeAlgebra.tower_terminal_scheme (pullback_scheme_with_ideal S q) s' h_finite_37
        (extra.map fun A => A.comap D.terminal_tower_map) h_loc_24923 := by
  refine scheme_with_ideal_congr (k := S.base) (inst := S.instField) (X := s'.obj s'.length)
    (p := D.terminal_tower_map ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec)
    (p' := (SchemeAlgebra.tower_terminal_scheme (pullback_scheme_with_ideal S q) s' h_finite_37
      (extra.map fun A => A.comap D.terminal_tower_map) h_loc_24923).structure_morphism_to_spec)
    (I := (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).ideal.comap D.terminal_tower_map)
    (I' := (SchemeAlgebra.tower_terminal_scheme (pullback_scheme_with_ideal S q) s' h_finite_37
      (extra.map fun A => A.comap D.terminal_tower_map) h_loc_24923).ideal)
    (m := (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).mult)
    (m' := (SchemeAlgebra.tower_terminal_scheme (pullback_scheme_with_ideal S q) s' h_finite_37
      (extra.map fun A => A.comap D.terminal_tower_map) h_loc_24923).mult)
    (E := @List.append (s'.obj s'.length).IdealSheafData
      (extra.map fun A => A.comap D.terminal_tower_map) ((s'.boundary s'.length).drop h_loc_24923))
    (E' := (SchemeAlgebra.tower_terminal_scheme (pullback_scheme_with_ideal S q) s' h_finite_37
      (extra.map fun A => A.comap D.terminal_tower_map) h_loc_24923).boundary)
    (hp := ?_) (hI := ?_) (hm := ?_) (hE := ?_)
  · simp only [SchemeConstructions.terminal_scheme_identity]
    exact terminal_map_naturality S q s s' D
  · simp only [SchemeConstructions.terminal_scheme_with_extra_boundary]
    exact terminal_pullback_smoothness S q s s' D h_loc_6437 hV hV' h_loc_16636 h_finite_37 eval2_smul_of_is_homogeneous
  · rfl
  · rfl

end Comparison

end SchemeGeometry_3

end SchemeGeometry_7

end
