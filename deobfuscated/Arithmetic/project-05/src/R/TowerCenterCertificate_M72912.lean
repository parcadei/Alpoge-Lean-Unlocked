import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SupportComapIso_M53566
import R.MarkedIdealReductionOfTwoLe_M44920
import R.AppendObjRight_M78032
import R.SmoothCenterHypotheses_M37205
import R.BoundaryIdealFactorization_M28420
import R.ExistsRootReflectionMatrix_M99844
import R.TowerDimLe_M81764
import R.TerminalOrderLeTowerLength_M03391
import R.EventuallySiegelFamilyEstimate_M44529
import R.AdmissibleNonemptyCenter_M37079
import R.ExistsIndependentLinearProjections_M37445
import R.IsBoundaryCompatibleGapBasis_M63390
import R.SmoothPushforward_M01475
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

structure TowerCenterCertificate (hinv : IdealSheafLocusInvariance.{u}) : Prop where
  cert : ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
    ∀ i < (invariant_ideal_sheaf_locus hinv T).length,
      MarkedIdealTransform ((invariant_ideal_sheaf_locus hinv T).extend_by_product i)
        ((invariant_ideal_sheaf_locus hinv T).boundary_structure_morphism i)
        ((invariant_ideal_sheaf_locus hinv T).ideal i) T.mult
        ((invariant_ideal_sheaf_locus hinv T).product_extension_locus i)
        ((invariant_ideal_sheaf_locus hinv T).center i)
  center_nonempty : ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
    ∀ i < (invariant_ideal_sheaf_locus hinv T).length,
      (((invariant_ideal_sheaf_locus hinv T).center i).support :
        Set ↥((invariant_ideal_sheaf_locus hinv T).extend_by_product i)).Nonempty
  smooth_scheme_of_char_zero : ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
    IdealBoundarySequence.boundary_sequence_admissible_1 (invariant_ideal_sheaf_locus hinv T)
  scheme_with_ideal_condition_1 : ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
    order_at_least_locus T.ideal T.mult = ∅ → (invariant_ideal_sheaf_locus hinv T).length = 0

theorem order_locus_empty_eq_to_hom {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData)
    (c : ℕ) (blo_104 : order_at_least_locus J c = ∅) : order_at_least_locus (J.comap (eqToHom h)) c = ∅ := by
  rw [order_locus_comap_eq_to_hom, blo_104, Set.preimage_empty]

private theorem empty_order_locus_of_iso (hinv : IdealSheafLocusInvariance.{u}) {A B : Scheme.{u}}
    (e : A ≅ B) (J : B.IdealSheafData) (c : ℕ)
    (h : order_at_least_locus (J.comap e.hom) c = ∅) : order_at_least_locus J c = ∅ := by
  rw [hinv.order_at_least_locus_comap_smooth] at h
  have hb : ∀ y : ↥B, (e.hom) ((e.inv) y) = y := by
    intro y
    calc (e.hom) ((e.inv) y) = (e.inv ≫ e.hom) y := by simp
      _ = (𝟙 B) y := by rw [e.inv_hom_id]
      _ = y := by simp
  rw [← Set.not_nonempty_iff_eq_empty]
  rintro ⟨y, hy⟩
  have hmem : (e.inv) y ∈ ⇑e.hom ⁻¹' order_at_least_locus J c := by
    have hby : (e.hom) ((e.inv) y) = y := hb y
    simp only [Set.mem_preimage, hby]
    exact hy
  rw [h] at hmem
  simp at hmem

theorem specialization_length_zero_of_empty (hinv : IdealSheafLocusInvariance.{u})
    (T : SchemeOverField.{u}) (f : scheme_parameter_type.{u}) (h : order_at_least_locus T.ideal T.mult = ∅) :
    (specialization_of_locus_invariance hinv T (dimension_induction_specialization T f)).length = 0 := by
  simp [specialization_of_locus_invariance, h, initial_tower_length]

abbrev scheme_with_ideal_transform (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (f : scheme_parameter_type.{u}) : SchemeOverField.{u} :=
  tower_end_with_ideal T (tower_of_specialization hinv T (dimension_induction_specialization T f))
    ((tower_of_specialization hinv T (dimension_induction_specialization T f)).ideal (tower_of_specialization hinv T (dimension_induction_specialization T f)).length) T.mult

abbrev terminal_specialization_tower (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (f : scheme_parameter_type.{u}) :
    IdealSheafTowerWithProjections
      ((tower_of_specialization hinv T (dimension_induction_specialization T f)).proj (tower_of_specialization hinv T (dimension_induction_specialization T f)).length ≫ T.structure_morphism_to_spec)
      ((tower_of_specialization hinv T (dimension_induction_specialization T f)).ideal (tower_of_specialization hinv T (dimension_induction_specialization T f)).length) T.mult
      ((tower_of_specialization hinv T (dimension_induction_specialization T f)).boundary (tower_of_specialization hinv T (dimension_induction_specialization T f)).length) :=
  IdealSheafTowerWithProjections.compatible_tower_of_centers (invariant_ideal_sheaf_locus hinv (scheme_with_ideal_transform hinv T f))

theorem reindexed_tower_maps_compatible (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (f : scheme_parameter_type.{u}) :
    ultrafilter_specialization_tower hinv T (dimension_induction_specialization T f) =
      (tower_of_specialization hinv T (dimension_induction_specialization T f)).append_reindexed_tower_maps (terminal_specialization_tower hinv T f) hinv :=
  tower_bound_eq hinv T (dimension_induction_specialization T f)

private theorem center_support_constraint {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealBoundarySequence p I m E) (i : ℕ)
    (eva_108 : (((s.center i).support : Set ↥(s.extend_by_product i))).Nonempty)
    (hc : MarkedIdealTransform (s.extend_by_product i) (s.boundary_structure_morphism i) (s.ideal i) m (s.product_extension_locus i) (s.center i)) :
    AdmissibleNonemptyCenter m ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).exp_bound_of_based_comparison i) := by
  refine ⟨?_, ?_⟩
  · exact eva_108
  · rw [IdealSheafTowerWithProjections.stage_locus_eq_product_locus]
    exact hc

private theorem lt_length_of_lt_compatible_length {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealBoundarySequence p I m E) (i : ℕ)
    (hi : i < (IdealSheafTowerWithProjections.compatible_tower_of_centers s).length) : i < s.length := by
  rwa [IdealSheafTowerWithProjections.compatible_tower_length] at hi

private theorem tower_stage_dimension_bound (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (h_monic_17 : TowerCenterCertificate hinv) {n : ℕ} {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (ultrafilter_specialization_tower hinv T (dimension_induction_specialization T A)).length) :
    AdmissibleNonemptyCenter T.mult ((ultrafilter_specialization_tower hinv T (dimension_induction_specialization T A)).exp_bound_of_based_comparison i) := by
  have h_loc_23854 := specialization_tower_end hG hinv hspec hT hdim
  rw [tower_bound_eq hinv T (dimension_induction_specialization T A)] at hi ⊢
  refine IdealSheafTowerWithProjections.append_preserves_stage_property _ _ hinv (fun D => AdmissibleNonemptyCenter T.mult D)
    (admissible_nonempty_center_condition hG.ideal_resolution_property_holds T.mult)
    (specialization_tower_center hG hinv hspec hT hdim) ?_ i hi
  intro j hj
  have hj' := lt_length_of_lt_compatible_length
    (invariant_ideal_sheaf_locus hinv
      (tower_end_with_ideal T (tower_of_specialization hinv T (dimension_induction_specialization T A))
        ((tower_of_specialization hinv T (dimension_induction_specialization T A)).ideal (tower_of_specialization hinv T (dimension_induction_specialization T A)).length) T.mult))
    j hj
  exact center_support_constraint
    (invariant_ideal_sheaf_locus hinv
      (tower_end_with_ideal T (tower_of_specialization hinv T (dimension_induction_specialization T A))
        ((tower_of_specialization hinv T (dimension_induction_specialization T A)).ideal (tower_of_specialization hinv T (dimension_induction_specialization T A)).length) T.mult))
    j
    (h_monic_17.center_nonempty _ h_loc_23854 j hj')
    (h_monic_17.cert _ h_loc_23854 j hj')

theorem specialization_stage_bound (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (h_monic_17 : TowerCenterCertificate hinv) {n : ℕ} {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).length) :
    (((specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).center i).support :
      Set ↥((specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).extend_by_product i)).Nonempty := by
  by_cases eva_108 : (order_at_least_locus T.ideal T.mult).Nonempty
  · rw [locus_invariance_tower_eq hinv T (dimension_induction_specialization T A) eva_108] at hi ⊢
    exact (IdealSheafTowerWithProjections.boundary_tower_centers_nonempty (ultrafilter_specialization_tower hinv T (dimension_induction_specialization T A)) T.mult
      (tower_stage_dimension_bound hG hinv h_monic_17 hspec hT hdim)).1 i hi
  · exact absurd (specialization_length_zero_of_empty hinv T A
      (Set.not_nonempty_iff_eq_empty.mp eva_108)) (by omega)

theorem specialization_stage_condition_1 (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (h_monic_17 : TowerCenterCertificate hinv) {n : ℕ} {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).length) :
    MarkedIdealTransform ((specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).extend_by_product i)
      ((specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).boundary_structure_morphism i)
      ((specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).ideal i) T.mult
      ((specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).product_extension_locus i)
      ((specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)).center i) := by
  by_cases eva_108 : (order_at_least_locus T.ideal T.mult).Nonempty
  · rw [locus_invariance_tower_eq hinv T (dimension_induction_specialization T A) eva_108] at hi ⊢
    exact (IdealSheafTowerWithProjections.boundary_tower_centers_nonempty (ultrafilter_specialization_tower hinv T (dimension_induction_specialization T A)) T.mult
      (tower_stage_dimension_bound hG hinv h_monic_17 hspec hT hdim)).2 i hi
  · exact absurd (specialization_length_zero_of_empty hinv T A
      (Set.not_nonempty_iff_eq_empty.mp eva_108)) (by omega)

private theorem order_locus_empty_of_index_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (d : IdealSheafTowerWithProjections p I m E) (i j : ℕ) (h : i = j) (c : ℕ)
    (hh : order_at_least_locus (d.ideal i) c = ∅) : order_at_least_locus (d.ideal j) c = ∅ := by
  subst h
  exact hh

private theorem specialization_terminal_locus_empty {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealBoundarySequence p I m E) (c : ℕ) (h : order_at_least_locus (s.ideal s.length) c = ∅) :
    order_at_least_locus ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).ideal
      (IdealSheafTowerWithProjections.compatible_tower_of_centers s).length) c = ∅ := by
  rw [IdealSheafTowerWithProjections.compatible_tower_length, IdealSheafTowerWithProjections.compatible_tower_ideal]
  exact h

private theorem append_ideal_tower_compatibility {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IdealSheafLocusInvariance.{u}) (s : IdealSheafTowerWithProjections p I m E)
    (t : IdealSheafTowerWithProjections (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (ht : order_at_least_locus (t.ideal t.length) m = ∅) :
    order_at_least_locus ((s.append_reindexed_tower_maps t hinv).ideal (s.append_reindexed_tower_maps t hinv).length) m = ∅ := by
  have hlen : (s.append_reindexed_tower_maps t hinv).length = s.length + t.length :=
    IdealSheafTowerWithProjections.append_length s t hinv
  rcases Nat.eq_zero_or_pos t.length with h0 | hpos
  · refine order_locus_empty_of_index_eq (s.append_reindexed_tower_maps t hinv) s.length (s.append_reindexed_tower_maps t hinv).length
      (by omega) m ?_
    rw [IdealSheafTowerWithProjections.append_ideal_eq, IdealSheafTowerWithProjections.extend_ideal_of_le_length s t (le_refl s.length)]
    refine order_locus_empty_eq_to_hom _ _ _ ?_
    have exc_101 : order_at_least_locus (t.ideal 0) m = ∅ :=
      order_locus_empty_of_index_eq t t.length 0 h0 m ht
    rw [t.eq_zero_of_pderiv_closed] at exc_101
    exact empty_order_locus_of_iso hinv t.isoZero _ _ exc_101
  · refine order_locus_empty_of_index_eq (s.append_reindexed_tower_maps t hinv) (s.length + t.length)
      (s.append_reindexed_tower_maps t hinv).length hlen.symm m ?_
    rw [IdealSheafTowerWithProjections.concat_terminal_ideal s t hinv hpos]
    exact order_locus_empty_eq_to_hom _ _ _ ht

theorem specialization_sequence_condition (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (h_monic_17 : TowerCenterCertificate hinv) {n : ℕ} {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) :
    IdealBoundarySequence.boundary_sequence_admissible_1 (specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)) := by
  by_cases eva_108 : (order_at_least_locus T.ideal T.mult).Nonempty
  · have h_loc_23854 := specialization_tower_end hG hinv hspec hT hdim
    have hres := h_monic_17.smooth_scheme_of_char_zero _ h_loc_23854
    rw [IdealBoundarySequence.terminal_iff_order_locus_empty, IdealBoundarySequence.terminal_ideal_eq] at hres
    rw [locus_invariance_tower_eq hinv T (dimension_induction_specialization T A) eva_108, IdealBoundarySequence.terminal_iff_order_locus_empty,
      IdealBoundarySequence.terminal_ideal_eq, IdealSheafTowerWithProjections.induced_tower_length,
      IdealSheafTowerWithProjections.boundary_tower_ideal_eq, tower_bound_eq hinv T (dimension_induction_specialization T A)]
    exact append_ideal_tower_compatibility hinv _ _ (specialization_terminal_locus_empty _ T.mult hres)
  · rw [IdealBoundarySequence.terminal_iff_order_locus_empty, IdealBoundarySequence.terminal_ideal_eq,
      specialization_length_zero_of_empty hinv T A
        (Set.not_nonempty_iff_eq_empty.mp eva_108),
      IdealBoundarySequence.eq_zero_of_pderiv_closed, hinv.order_at_least_locus_comap_smooth,
      Set.not_nonempty_iff_eq_empty.mp eva_108, Set.preimage_empty]

end SchemeGeometry_7

end
