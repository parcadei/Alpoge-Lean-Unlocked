import Mathlib
import R.SchemeResolutionProperty_M25534
import R.TransitionIsBlowup_M98547
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.ExistsBoundAfterMatrixMap_M56247
import R.BoundaryPullbackConditions_M10522
import R.CompatibleTowerOfCenters_M23342
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.NoetherianSchemeCondition_M87560
import R.ExistsPrimeLeOfDerivativeDetNotMem_M16430
import R.SchemeTowerOver_M88987
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

def dimension_induction_property (n : ℕ) (L : scheme_parameter_type.{u}) : Prop :=
  ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
      ∀ (E' : List Y.IdealSheafData),
        SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
        ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
        ((T.pullback_scheme_data Y q h).with_boundary E').dim < n →
        compatible_blowup_sequences h (L ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1
          (L T).toBlowupSequence_1

theorem reduction_of_marked_certificate (n : ℕ) (L O : scheme_parameter_type.{u})
    (hL : MarkedReductionCertificate (fun d => d < n) L O) : dimension_induction_property n L := by
  intro T hV hdim Y q h eval2_smul_of_is_homogeneous hq E' h_loc_14001 hV' h_le_52
  have := eval2_smul_of_is_homogeneous
  exact hL.char_zero_scheme_condition_2 T hV hdim Y q h hq E' h_loc_14001 hV' h_le_52

theorem compatible_of_length_zero_1 (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : BlowupSequence_1 X')
    (B : BlowupSequence_1 X) (hB' : B'.length = 0) (hB : B.length = 0) : compatible_blowup_sequences φ B' B := by
  unfold compatible_blowup_sequences
  refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.structure_morphism_to_spec 0))).symm
    | succ k => exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi
    rw [hB'] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i k hk hik
    rw [hB'] at hk
    exact absurd hik (by omega)
  · exact hB.symm
  · intro i hi
    rw [hB] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · rintro (_ | k) hi
    · show (B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.structure_morphism_to_spec 0))).symm).hom ≫
          Limits.pullback.fst φ (B.structure_morphism_to_spec 0) = B'.structure_morphism_to_spec 0
      simp [BlowupSequence_1.structure_morphism_zero]
    · exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi _
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)

private theorem descend_ideal_relation_eq {X : Scheme.{u}} (s : BlowupSequence_1 X) :
    ∀ (j i : ℕ) (h : i ≤ j), (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem h = s.exists_prime_le_of_derivative_det_not_mem h := by
  intro j
  induction j with
  | zero =>
    intro i h
    have hi : i = 0 := Nat.le_zero.mp h
    subst hi
    exact (BlowupSequence_1.tower_transition_self _ h).trans (BlowupSequence_1.tower_transition_self s h).symm
  | succ k ih =>
    intro i h
    rcases Nat.eq_or_lt_of_le h with heq | hlt
    · subst heq
      exact (BlowupSequence_1.tower_transition_self _ h).trans (BlowupSequence_1.tower_transition_self s h).symm
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      have hb : (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ k) = s.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ k) := by
        have e1 : (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.transition_map k = s.transition_map k :=
          (SchemeTowerOver.tower_of_centers_transition_map (SchemeTowerOver.to_scheme_tower s) k).trans (SchemeTowerOver.to_scheme_tower_map s k)
        exact ((BlowupSequence_1.transition_map_eq_descend _ k).symm.trans e1).trans
          (BlowupSequence_1.transition_map_eq_descend s k)
      have decode_assignment : (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem h
          = (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ k) ≫
            (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem hik :=
        (BlowupSequence_1.transition_comp_1 _ hik (Nat.le_succ k)).symm
      have E2 : s.exists_prime_le_of_derivative_det_not_mem h = s.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ k) ≫ s.exists_prime_le_of_derivative_det_not_mem hik :=
        (BlowupSequence_1.transition_comp_1 s hik (Nat.le_succ k)).symm
      have c1 := congrArg (fun g => g ≫ (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem hik) hb
      have c2 := congrArg (fun g => s.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ k) ≫ g) (ih i hik)
      exact decode_assignment.trans ((c1.trans c2).trans E2.symm)

private theorem descend_ideal_relation_congr {X : Scheme.{u}} (s : BlowupSequence_1 X) {i j : ℕ} (h : i ≤ j) :
    (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem h = s.exists_prime_le_of_derivative_det_not_mem h :=
  descend_ideal_relation_eq s j i h

private theorem to_tower_underlying {X : Scheme.{u}} (s : BlowupSequence_1 X) :
    (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.tower_1 = s.tower_1 := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  have hf : (homOfLE (leOfHom f.unop)).op = f :=
    congrArg (fun g => Quiver.Hom.op g) (homOfLE_leOfHom f.unop)
  have h1 : (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.tower_1.map f
      = (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (leOfHom f.unop) := by
    rw [BlowupSequence_1.descend_eq_tower_map, hf]
  have h2 : s.tower_1.map f = s.exists_prime_le_of_derivative_det_not_mem (leOfHom f.unop) := by
    rw [BlowupSequence_1.descend_eq_tower_map, hf]
  have key : (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers.tower_1.map f = s.tower_1.map f :=
    h1.trans ((descend_ideal_relation_congr s (leOfHom f.unop)).trans h2.symm)
  have local_valuation_transfer_of_variable_family : s.tower_1.map f
      = 𝟙 (s.tower_1.obj a) ≫ s.tower_1.map f ≫ 𝟙 (s.tower_1.obj b) := by
    simp
  exact key.trans local_valuation_transfer_of_variable_family

private theorem tower_with_centers_ext {X : Scheme.{u}} (s t : BlowupSequence_1 X)
    (ht : s.tower_1 = t.tower_1) (hl : s.length = t.length)
    (hiso : HEq s.isoZero t.isoZero) (hc : HEq s.center t.center) : s = t := by
  obtain ⟨l₁, F, i₁, c₁, b₁⟩ := s
  obtain ⟨l₂, G, i₂, c₂, b₂⟩ := t
  have hl' : l₁ = l₂ := hl
  have ht' : F = G := ht
  subst hl'
  subst ht'
  have h_loc_19058 : HEq i₁ i₂ := hiso
  have hc' : HEq c₁ c₂ := hc
  obtain rfl := eq_of_heq h_loc_19058
  obtain rfl := eq_of_heq hc'
  rfl

private theorem centers_tower_roundtrip {X : Scheme.{u}} (s : BlowupSequence_1 X) :
    (SchemeTowerOver.to_scheme_tower s).blowup_sequence_of_tower_with_centers = s :=
  tower_with_centers_ext _ _ (to_tower_underlying s) rfl (HEq.refl _) (HEq.refl _)

theorem compatible_centers_roundtrip (A B : SchemeOverField.{u})
    (φ : A.scheme ⟶ B.scheme) (coordinate_row_pairing : A.UltrafilterSpecialization) (bilinear_mem_shifted_stage : B.UltrafilterSpecialization)
    (hs : compatible_blowup_sequences φ coordinate_row_pairing.toBlowupSequence_1 bilinear_mem_shifted_stage.toBlowupSequence_1) :
    compatible_blowup_sequences φ (IdealSheafTowerWithProjections.compatible_tower_of_centers coordinate_row_pairing).toSchemeTowerOver.blowup_sequence_of_tower_with_centers
      (IdealSheafTowerWithProjections.compatible_tower_of_centers bilinear_mem_shifted_stage).toSchemeTowerOver.blowup_sequence_of_tower_with_centers := by
  have hA : (IdealSheafTowerWithProjections.compatible_tower_of_centers coordinate_row_pairing).toSchemeTowerOver.blowup_sequence_of_tower_with_centers = coordinate_row_pairing.toBlowupSequence_1 :=
    centers_tower_roundtrip _
  have hB : (IdealSheafTowerWithProjections.compatible_tower_of_centers bilinear_mem_shifted_stage).toSchemeTowerOver.blowup_sequence_of_tower_with_centers = bilinear_mem_shifted_stage.toBlowupSequence_1 :=
    centers_tower_roundtrip _
  rw [hA, hB]
  exact hs

private theorem scheme_with_ideal_mk_congr_1 {k : Type u} [inst : Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ} {E : List X.IdealSheafData}
    {I₁ I₂ : X.IdealSheafData} (hI : I₁ = I₂) :
    (@SchemeOverField.mk k inst X p I₁ m E) = (@SchemeOverField.mk k inst X p I₂ m E) := by
  rw [hI]

private theorem blowup_sequences_base_change (L : scheme_parameter_type.{u})
    {X : Scheme.{u}} (B : BlowupSequence_1 X) (S S' : SchemeOverField.{u}) (hS : S = S')
    (φ : S.scheme ⟶ X) (φ' : S'.scheme ⟶ X) (hφ : HEq φ φ')
    (hpb : compatible_blowup_sequences φ (L S).toBlowupSequence_1 B) :
    compatible_blowup_sequences φ' (L S').toBlowupSequence_1 B := by
  subst hS
  have hee : φ = φ' := eq_of_heq hφ
  subst hee
  exact hpb

private theorem dimension_induction_pullback (n : ℕ) (L : scheme_parameter_type.{u})
    (hL : dimension_induction_property n L) (hbc : SchemeGeometry.IdealSheafPullbackLaws.{u})
    (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth h) (hq : h ≫ T.structure_morphism_to_spec = q)
    (E' : List Y.IdealSheafData) (h_le_5530 : j < E'.length)
    (hD : E'.get ⟨j, h_le_5530⟩ = (T.boundary.get ⟨j, hj⟩).comap h)
    (I₀' : Y.IdealSheafData) (h_loc_9778 : List Y.IdealSheafData)
    (hI : I₀' = I₀.comap h)
    (h_loc_5482 : SchemeOverField.boundary_list_relation
      (List.take (E'.length - 1) (h_loc_9778.eraseIdx j))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (h_le_3214 : (SchemeGeometry.replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing)
    (h_mem_842 : (SchemeGeometry.replace_boundary_data T j hj I₀ E₀).dim < n)
    (h_arg_3154 : (SchemeGeometry.replace_boundary_data ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530
      I₀' h_loc_9778).theta_value_entry_nonvanishing)
    (h_loc_24385 : (SchemeGeometry.replace_boundary_data ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530
      I₀' h_loc_9778).dim < n) :
    compatible_blowup_sequences (SchemeGeometry.boundary_pullback_data T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_5530⟩) hD)
      (L (SchemeGeometry.replace_boundary_data ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530
        I₀' h_loc_9778)).toBlowupSequence_1
      (L (SchemeGeometry.replace_boundary_data T j hj I₀ E₀)).toBlowupSequence_1 := by
  have := eval2_smul_of_is_homogeneous
  have h_le_2947 : AlgebraicGeometry.Smooth
      (SchemeGeometry.boundary_pullback_data T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_5530⟩) hD) :=
    hbc.smooth_of_is_pullback T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, h_le_5530⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, h_le_5530⟩).subschemeι h
      (SchemeGeometry.boundary_pullback_data T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_5530⟩) hD)
      ((hbc.is_pullback_subscheme_comap T.scheme Y h (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, h_le_5530⟩) hD).flip) eval2_smul_of_is_homogeneous
  have hic : (SchemeGeometry.boundary_pullback_data T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_5530⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι = (E'.get ⟨j, h_le_5530⟩).subschemeι ≫ h :=
    SchemeGeometry.subscheme_map_comp h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_5530⟩) hD
  have a1 : (SchemeGeometry.boundary_pullback_data T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_5530⟩) hD) ≫
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec)
      = ((SchemeGeometry.boundary_pullback_data T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_5530⟩) hD) ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structure_morphism_to_spec :=
    (Category.assoc _ _ _).symm
  have a2 : ((SchemeGeometry.boundary_pullback_data T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_5530⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structure_morphism_to_spec
      = ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ h) ≫ T.structure_morphism_to_spec :=
    congrArg (fun g => g ≫ T.structure_morphism_to_spec) hic
  have a3 : ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ h) ≫ T.structure_morphism_to_spec
      = (E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (h ≫ T.structure_morphism_to_spec) := Category.assoc _ _ _
  have le_one_sub_inv_mul : (E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (h ≫ T.structure_morphism_to_spec)
      = (E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q :=
    congrArg (fun g => (E'.get ⟨j, h_le_5530⟩).subschemeι ≫ g) hq
  have hq₀ : (SchemeGeometry.boundary_pullback_data T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_5530⟩) hD) ≫
      (SchemeGeometry.replace_boundary_data T j hj I₀ E₀).structure_morphism_to_spec
      = (E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q :=
    a1.trans (a2.trans (a3.trans le_one_sub_inv_mul))
  have h_loc_3244 : ((SchemeGeometry.replace_boundary_data T j hj I₀ E₀).ideal).comap
      (SchemeGeometry.boundary_pullback_data T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_5530⟩) hD)
      = I₀'.comap (E'.get ⟨j, h_le_5530⟩).subschemeι := by
    rw [hI]
    exact SchemeGeometry.subscheme_comap_naturality h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_5530⟩) hD I₀
  have heq : (((SchemeGeometry.replace_boundary_data T j hj I₀ E₀).pullback_scheme_data
        (E'.get ⟨j, h_le_5530⟩).subscheme ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q)
        (SchemeGeometry.boundary_pullback_data T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_5530⟩) hD)).with_boundary
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
          (List.take (E'.length - 1) (h_loc_9778.eraseIdx j))))
      = SchemeGeometry.replace_boundary_data ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 I₀' h_loc_9778 :=
    scheme_with_ideal_mk_congr_1 h_loc_3244
  have h_loc_7763 : SchemeOverField.boundary_list_relation
      (((SchemeGeometry.replace_boundary_data T j hj I₀ E₀).pullback_scheme_data
        (E'.get ⟨j, h_le_5530⟩).subscheme ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q)
        (SchemeGeometry.boundary_pullback_data T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_5530⟩) hD)).boundary)
      (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
        (List.take (E'.length - 1) (h_loc_9778.eraseIdx j))) :=
    (SchemeGeometry.boundary_relation_comap h (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, h_le_5530⟩) hD (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (h_loc_9778.eraseIdx j)) h_loc_5482).symm
  have h_ne_zero_1096 : ((((SchemeGeometry.replace_boundary_data T j hj I₀ E₀).pullback_scheme_data
        (E'.get ⟨j, h_le_5530⟩).subscheme ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q)
        (SchemeGeometry.boundary_pullback_data T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_5530⟩) hD)).with_boundary
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
          (List.take (E'.length - 1) (h_loc_9778.eraseIdx j))))).theta_value_entry_nonvanishing := by
    rw [heq]; exact h_arg_3154
  have hd₀ : ((((SchemeGeometry.replace_boundary_data T j hj I₀ E₀).pullback_scheme_data
        (E'.get ⟨j, h_le_5530⟩).subscheme ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q)
        (SchemeGeometry.boundary_pullback_data T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_5530⟩) hD)).with_boundary
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
          (List.take (E'.length - 1) (h_loc_9778.eraseIdx j))))).dim < n := by
    rw [heq]; exact h_loc_24385
  have h_loc_3471 := hL (SchemeGeometry.replace_boundary_data T j hj I₀ E₀) h_le_3214 h_mem_842
    (E'.get ⟨j, h_le_5530⟩).subscheme ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ q)
    (SchemeGeometry.boundary_pullback_data T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_5530⟩) hD) hq₀
    (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
      (List.take (E'.length - 1) (h_loc_9778.eraseIdx j))) h_loc_7763 h_ne_zero_1096 hd₀
  exact blowup_sequences_base_change L
    (L (SchemeGeometry.replace_boundary_data T j hj I₀ E₀)).toBlowupSequence_1 _ _ heq _ _
    (HEq.refl (SchemeGeometry.boundary_pullback_data T j hj I₀ E₀ Y h (E'.get ⟨j, h_le_5530⟩) hD)) h_loc_3471

theorem boundary_pullback_compatibility
    (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (hbc : SchemeGeometry.IdealSheafPullbackLaws.{u})
    (hdt : SchemeGeometry.BoundaryPullbackConditions.{u})
    (n : ℕ) (L : scheme_parameter_type.{u}) (j : ℕ) (hL : dimension_induction_property n L) :
    SchemeGeometry.BoundaryOrderBound n L j := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hV hdim hO h_loc_16078 hj hcs Y q h eval2_smul_of_is_homogeneous hq E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 hcs' int_109 hZc
      hZ'
    have := eval2_smul_of_is_homogeneous
    have hIc : SchemeGeometry.distinguished_ideal ((T.pullback_scheme_data Y q h).with_boundary E')
        = (SchemeGeometry.boundary_ideal T j hj).comap h := by
      rw [SchemeGeometry.distinguished_ideal_pullback T Y q h E']
      exact (hdt.resolution_of_boundary_factorization T hV hO j hj Y h hZc).symm
    have hlo_107 : SchemeOverField.boundary_list_relation
        (List.take (E'.length - 1)
          ((SchemeGeometry.boundary_ideals ((T.pullback_scheme_data Y q h).with_boundary E')).eraseIdx j))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1)
            ((SchemeGeometry.boundary_at_index T j hj).eraseIdx j))) :=
      (SchemeGeometry.pullback_boundary_relation_compatibility T j hj Y q h E' h_loc_14001 h_loc_24431 h_le_5530).trans
        (hdt.boundary_step_of_factorization T hV j hj Y h hZc).symm
    exact dimension_induction_pullback n L hL hbc T j hj (SchemeGeometry.boundary_ideal T j hj)
      (SchemeGeometry.boundary_at_index T j hj) Y q h eval2_smul_of_is_homogeneous hq E' h_le_5530
      (SchemeGeometry.boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431)
      (SchemeGeometry.distinguished_ideal ((T.pullback_scheme_data Y q h).with_boundary E'))
      (SchemeGeometry.boundary_ideals ((T.pullback_scheme_data Y q h).with_boundary E'))
      hIc hlo_107
      (h_gt_5.normalized_gap_basis_criterion_1 T hV hO h_loc_16078 j hj int_109)
      (lt_of_lt_of_le (h_gt_5.boundary_step_spec T hV hcs j hj
        (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj)) hdim)
      (h_gt_5.normalized_gap_reduction ((T.pullback_scheme_data Y q h).with_boundary E') hV' h_loc_12522 h_loc_14862 j h_le_5530 hZ')
      (lt_of_lt_of_le (h_gt_5.boundary_step_spec ((T.pullback_scheme_data Y q h).with_boundary E')
        hV' hcs' j h_le_5530
        (SchemeGeometry.distinguished_ideal ((T.pullback_scheme_data Y q h).with_boundary E'))
        (SchemeGeometry.boundary_ideals ((T.pullback_scheme_data Y q h).with_boundary E'))) h_le_52)
  · intro T hV hdim hO h_loc_16078 hj hcs Y q h eval2_smul_of_is_homogeneous hq E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 hcs' int_109 hZ'
    have := eval2_smul_of_is_homogeneous
    exact dimension_induction_pullback n L hL hbc T j hj (SchemeGeometry.distinguished_ideal T)
      (SchemeGeometry.boundary_ideals T) Y q h eval2_smul_of_is_homogeneous hq E' h_le_5530
      (SchemeGeometry.boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431)
      (SchemeGeometry.distinguished_ideal ((T.pullback_scheme_data Y q h).with_boundary E'))
      (SchemeGeometry.boundary_ideals ((T.pullback_scheme_data Y q h).with_boundary E'))
      (SchemeGeometry.distinguished_ideal_pullback T Y q h E')
      (SchemeGeometry.pullback_boundary_relation_compatibility T j hj Y q h E' h_loc_14001 h_loc_24431 h_le_5530)
      (h_gt_5.normalized_gap_reduction T hV hO h_loc_16078 j hj int_109)
      (lt_of_lt_of_le (h_gt_5.boundary_step_spec T hV hcs j hj
        (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T)) hdim)
      (h_gt_5.normalized_gap_reduction ((T.pullback_scheme_data Y q h).with_boundary E') hV' h_loc_12522 h_loc_14862 j h_le_5530 hZ')
      (lt_of_lt_of_le (h_gt_5.boundary_step_spec ((T.pullback_scheme_data Y q h).with_boundary E')
        hV' hcs' j h_le_5530
        (SchemeGeometry.distinguished_ideal ((T.pullback_scheme_data Y q h).with_boundary E'))
        (SchemeGeometry.boundary_ideals ((T.pullback_scheme_data Y q h).with_boundary E'))) h_le_52)
  · intro T hV hdim hO h_loc_16078 hj hcs Y q h eval2_smul_of_is_homogeneous hq E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 hcs' int_109 hZc
      hZ'
    have := eval2_smul_of_is_homogeneous
    have h_loc_14667 : SchemeGeometry.boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 ≠ ⊤ := by
      rw [hZ']; exact hZc
    exact dimension_induction_pullback n L hL hbc T j hj (SchemeGeometry.boundary_ideal T j hj)
      (SchemeGeometry.boundary_at_index T j hj) Y q h eval2_smul_of_is_homogeneous hq E' h_le_5530
      (SchemeGeometry.boundary_of_take_eq T j hj Y q h E' h_le_5530 h_loc_24431)
      (SchemeGeometry.boundary_ideal ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)
      (SchemeGeometry.boundary_at_index ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)
      (hbc.normalized_gap_assumption T hV Y q h hq E' h_loc_14001 j hj h_le_5530 h_loc_24431 hV' hO hZ')
      (hbc.normalized_gap_criterion_1 T hV Y q h hq E' h_loc_14001 j hj h_le_5530 h_loc_24431 hV' hO hZ')
      (h_gt_5.normalized_gap_basis_criterion_1 T hV hO h_loc_16078 j hj int_109)
      (lt_of_lt_of_le (h_gt_5.boundary_step_spec T hV hcs j hj
        (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj)) hdim)
      (h_gt_5.normalized_gap_basis_criterion_1 ((T.pullback_scheme_data Y q h).with_boundary E') hV' h_loc_12522 h_loc_14862 j h_le_5530 h_loc_14667)
      (lt_of_lt_of_le (h_gt_5.boundary_step_spec ((T.pullback_scheme_data Y q h).with_boundary E')
        hV' hcs' j h_le_5530
        (SchemeGeometry.boundary_ideal ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)
        (SchemeGeometry.boundary_at_index ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530)) h_le_52)

theorem boundary_pullback_of_ideal_laws
    (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (hbc : SchemeGeometry.IdealSheafPullbackLaws.{u})
    (hdt : SchemeGeometry.BoundaryPullbackConditions.{u})
    (n : ℕ) (L O : scheme_parameter_type.{u}) (hL : MarkedReductionCertificate (fun d => d < n) L O) (j : ℕ) :
    SchemeGeometry.BoundaryOrderBound n L j :=
  boundary_pullback_compatibility hres h_gt_5 hbc hdt n L j
    (reduction_of_marked_certificate n L O hL)

theorem smooth_boundary_pullback (hres : scheme_resolution_property_3.{u})
    (L : scheme_parameter_type.{u}) (j : ℕ)
    (h_loc_11417 : ∀ (T : SchemeOverField.{u}) (_hV : T.theta_value_entry_nonvanishing) (_hj : j < T.boundary.length)
      (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.structure_morphism_to_spec = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
        (order_at_least_locus T.ideal T.mult).Nonempty →
        order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal T.mult = ∅ →
        ∀ (B' : BlowupSequence_1 Y), B'.length = 0 →
          compatible_blowup_sequences h B' (((scheme_data_of_resolution hres).iterate_scheme_data L j T).toBlowupSequence_1)) :
    SchemeGeometry.BoundaryPullbackResolution hres L j :=
  { boundary_gap_condition := h_loc_11417
    compatible_of_length_zero_1 := fun X X' φ B' B hB' hB =>
      compatible_of_length_zero_1 X X' φ B' B hB' hB
    blowup_sequence_compatible_2 := fun A B φ coordinate_row_pairing bilinear_mem_shifted_stage hs =>
      compatible_centers_roundtrip A B φ coordinate_row_pairing bilinear_mem_shifted_stage hs }

end SchemeGeometry_7
