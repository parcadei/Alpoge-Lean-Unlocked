import Mathlib
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryIdealFactorization_M28420
import R.ExistsRootReflectionMatrix_M99844
import R.LintegralWeightedMeasureLe_M77298
import R.ExistsPrimeLeOfDerivativeDetNotMem_M16430
import R.ExistsBoundAfterMatrixMap_M81686
import R.FlatTerminalTowerMap_M91048
import R.TransformBoundaryLength_M91976
import R.EventuallySiegelFamilyEstimate_M11996
import R.ResolutionStepOfSmooth_M49351
import R.CubicSplittingHeightTransfer_M17238
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.ProperCenterCondition_M47130
import R.LocallyNoetherianTowerObj_M62695
import R.BoundaryLengthLeTerminal_M44925
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace AffineScheme_1

private theorem apply_congr {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (x : ↥A) : f x = g x := by
  subst h; rfl

private theorem mem_support_of_eq {A : Scheme.{u}} {M : A.IdealSheafData} {x y : ↥A} (h : x = y)
    (hx : y ∈ M.support) : x ∈ M.support := by
  subst h; exact hx

private theorem proj_zero_iso_zero_inv {W : Scheme.{u}} (n : SchemeGeometry_7.SchemeTowerOver W) (w : ↥W) :
    (n.proj 0) (n.isoZero.inv w) = w := by
  have h1 := apply_congr (SchemeGeometry_7.SchemeTowerOver.proj_zero_1 n) (n.isoZero.inv w)
  exact h1.trans (Scheme.inv_hom_apply n.isoZero w)

private theorem not_mem_support_of_eq_top {A : Scheme.{u}} {M : A.IdealSheafData} (h : M = ⊤)
    (x : ↥A) : x ∉ M.support := by
  have h2 : (↑M.support : Set ↥A) = ∅ :=
    (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty M).mp h
  intro hx
  have hx' : x ∈ (↑M.support : Set ↥A) := hx
  rw [h2] at hx'
  exact hx'

private theorem false_of_support_over_image {X' Y W Z : Scheme.{u}} (q : X' ⟶ Y) (pr : W ⟶ Y)
    (M : W.IdealSheafData)
    (arithmetic_family_specialization_condition : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ pr) z)
    (hz : g z ∈ M.support) : False :=
  arithmetic_family_specialization_condition (g z) hz x hx

private theorem false_of_comp_support_over_image {X' Y W Z Z' : Scheme.{u}} (q : X' ⟶ Y)
    (pr : W ⟶ Y) (M : W.IdealSheafData)
    (arithmetic_family_specialization_condition : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ Z') (h : Z' ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ (h ≫ pr)) z)
    (hz : h (g z) ∈ M.support) : False :=
  arithmetic_family_specialization_condition (h (g z)) hz x hx

theorem boundary_tower_comparison
    (P : ℕ → Prop) (h_arg_243 : ℕ → scheme_parameter_type.{u}) (h_arg_9929 : scheme_parameter_type.{u}) (j₁ : ℕ)
    (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (s' : IdealSheafTowerWithProjections (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).ideal (SchemeGeometry_3.pullback_scheme_with_ideal S q).mult
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary)
    (D : ReindexedSchemeTowerMap q s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (h_loc_6437 : ProperCenterCondition.{u}) (hspec : BoundaryBaseChangeCompatibility P j₁ (h_arg_243 j₁) h_arg_9929)
    (hV : S.theta_value_entry_nonvanishing) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).dim)
    (hVc : (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).theta_value_entry_nonvanishing)
    (hj : j₁ < (s.boundary s.length).length)
    (h_loc_24891 : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.terminal_tower_map = ⊤)
    (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (hdim : (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).dim ≤ T.dim) :
    Nonempty (ReindexedSchemeTowerMap q s'.boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S' _ i => h_arg_243 i S') S s [] 0
        j₁).boundary_tower_of_maximal.toBlowupSequence_1) := by
  classical
  set h_loc_18454 := (s.boundary s.length).get ⟨j₁, hj⟩ with h_arg_831
  have h_loc_22978 : s.boundary_tower_of_maximal.structure_morphism_to_spec s.boundary_tower_of_maximal.length = s.toSchemeTowerOver.proj s.length :=
    SchemeGeometry_7.SchemeTowerOver.structure_morphism_eq_proj s.toSchemeTowerOver s.length
  have arithmetic_family_specialization_condition : ∀ y : ↥(s.obj s.length), y ∈ h_loc_18454.support →
      ∀ x'' : ↥X', q x'' ≠ (s.toSchemeTowerOver.proj s.length) y := by
    intro y hy x'' hxy
    have hpb := D.terminal_square_is_pullback
    have hcomm : (s.boundary_tower_of_maximal.structure_morphism_to_spec s.boundary_tower_of_maximal.length) y = q x'' :=
      (apply_congr h_loc_22978 y).trans hxy.symm
    obtain ⟨w, hw1, -⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y x'' hcomm
    have h3 := apply_congr hpb.isoPullback_inv_fst w
    have h1 : D.terminal_tower_map (hpb.isoPullback.inv w) = y := h3.trans hw1
    have h4 : (hpb.isoPullback.inv w) ∈ (h_loc_18454.comap D.terminal_tower_map).support :=
      Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr (mem_support_of_eq h1 hy)
    exact not_mem_support_of_eq_top h_loc_24891 _ h4
  have hb : (SchemeGeometry_7.SchemeAlgebra.tower_terminal_scheme S s hft [] 0).boundary = s.boundary s.length := by
    rw [SchemeGeometry_7.SchemeAlgebra.terminal_boundary_bound]
    simp
  have hj' : j₁ < (SchemeGeometry_7.SchemeAlgebra.tower_terminal_scheme S s hft [] 0).boundary.length := by
    rw [hb]; exact hj
  have h_loc_13102 : (SchemeGeometry_7.SchemeAlgebra.tower_terminal_scheme S s hft [] 0).boundary.get ⟨j₁, hj'⟩ = h_loc_18454 := by
    rw [h_arg_831]
    have hgen : ∀ (L L' : List (s.obj s.length).IdealSheafData), L = L' →
        ∀ (h1 : j₁ < L.length) (h2 : j₁ < L'.length), L.get ⟨j₁, h1⟩ = L'.get ⟨j₁, h2⟩ := by
      rintro L L' rfl h1 h2
      rfl
    exact hgen _ _ hb hj' hj
  have h_mem_1786 := SchemeGeometry_7.SchemeConstructions.normalized_scheme_center h_loc_6437 S hV hm hO s hft [] 0 hVc
  have h_loc_16078 := SchemeGeometry_7.SchemeConstructions.boundary_sequence_finite_type_criterion h_loc_6437 S hV hm hO s hft [] 0 hVc
  obtain ⟨Isr_100, map_polynomial_family_comp, -, hD0, center_eq_comap_1, h_arg_12140, h_arg_1005, -, -⟩ :=
    hspec.shape (SchemeGeometry_7.SchemeAlgebra.tower_terminal_scheme S s hft [] 0) hVc hP h_mem_1786 h_loc_16078 hj'
  have admissible_finite_algebra : ∀ r : ℕ,
      r ≤ (h_arg_243 j₁ (SchemeGeometry_7.SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).length →
      ∀ z : ↥((h_arg_243 j₁ (SchemeGeometry_7.SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).extend_by_product r),
        z ∈ (Isr_100 r).support →
        ((h_arg_243 j₁ (SchemeGeometry_7.SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).structure_morphism_to_spec r) z
          ∈ h_loc_18454.support := by
    intro r
    induction r with
    | zero =>
      intro _ z hz
      rw [hD0, h_loc_13102] at hz
      exact mem_support_of_eq (apply_congr (SchemeGeometry_7.BlowupSequence_1.structure_morphism_zero _) z)
        (Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp hz)
    | succ r ih =>
      intro hr z hz
      have h_lt_771 : r < (h_arg_243 j₁ (SchemeGeometry_7.SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).length := hr
      have hmem : ((h_arg_243 j₁ (SchemeGeometry_7.SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).transition_map r) z
          ∈ (Isr_100 r).support := by
        by_cases hc : map_polynomial_family_comp = true ∧ r = 0
        · obtain ⟨hb1, hb2⟩ := hc
          subst hb2
          obtain ⟨-, -, hD1⟩ := h_arg_12140 hb1
          have hz' : z ∈ (Isr_100 1).support := hz
          rw [hD1] at hz'
          exact Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp hz'
        · rw [h_arg_1005 r h_lt_771 hc] at hz
          exact SchemeGeometry_7.transform_support_subset_preimage_1 _ _ _ hz
      have hnext := ih (le_of_lt h_lt_771) _ hmem
      exact mem_support_of_eq (apply_congr (SchemeGeometry_7.BlowupSequence_1.structure_morphism_succ_1 _ r) z) hnext
  have h_loc_24000 : ∀ nn : SchemeGeometry_7.SchemeTowerOver (s.obj s.length),
      nn = SchemeGeometry_7.SchemeTowerOver.to_scheme_tower
        (h_arg_243 j₁ (SchemeGeometry_7.SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).toBlowupSequence_1 →
      ∀ (r : ℕ) (z : ↥(nn.obj r)), z ∈ (nn.center r).support → r < nn.length →
        (nn.proj r) z ∈ h_loc_18454.support := by
    rintro nn rfl r z hz hr
    have hr' : r < (h_arg_243 j₁ (SchemeGeometry_7.SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).length := hr
    have hz2 : z ∈ ((h_arg_243 j₁ (SchemeGeometry_7.SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).center r).support :=
      hz
    have hmem := admissible_finite_algebra r (le_of_lt hr') z (center_eq_comap_1 r hr' hz2)
    exact mem_support_of_eq (apply_congr (SchemeGeometry_7.SchemeTowerOver.to_tower_proj_eq
      (h_arg_243 j₁ (SchemeGeometry_7.SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).toBlowupSequence_1 r) z) hmem
  have c : SchemeGeometry_7.ReindexedSchemeTowerMap q s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers := by
    rw [← SchemeGeometry_7.IdealSheafTowerWithProjections.maximal_boundary_tower s,
        ← SchemeGeometry_7.IdealSheafTowerWithProjections.maximal_boundary_tower s']
    exact D
  have hcd : ∀ (tt : SchemeGeometry_7.IdealSheafTowerWithProjections (s.proj s.length ≫ S.structure_morphism_to_spec)
      (s.ideal s.length) S.mult (s.boundary s.length)),
      (s.append_reindexed_tower_maps tt hinv).blowup_sequence_of_tower_with_centers = (s.toSchemeTowerOver.append_reindexed_tower_maps tt.toSchemeTowerOver).blowup_sequence_of_tower_with_centers := fun tt =>
    congrArg SchemeGeometry_7.SchemeTowerOver.blowup_sequence_of_tower_with_centers
      ((SchemeGeometry_7.IdealSheafTowerWithProjections.append_underlying_tower s tt hinv).trans rfl)
  have main : ∀ (tt : SchemeGeometry_7.IdealSheafTowerWithProjections (s.proj s.length ≫ S.structure_morphism_to_spec)
        (s.ideal s.length) S.mult (s.boundary s.length)),
      tt.toSchemeTowerOver = SchemeGeometry_7.SchemeTowerOver.to_scheme_tower
        (h_arg_243 j₁ (SchemeGeometry_7.SchemeAlgebra.tower_terminal_scheme S s hft [] 0)).toBlowupSequence_1 →
      Nonempty (SchemeGeometry_7.ReindexedSchemeTowerMap q s'.boundary_tower_of_maximal.toBlowupSequence_1
        (s.append_reindexed_tower_maps tt hinv).boundary_tower_of_maximal.toBlowupSequence_1) := by
    intro tt h_loc_16547
    have uniform_point_valuation_bound := h_loc_24000 tt.toSchemeTowerOver h_loc_16547
    rw [SchemeGeometry_7.IdealSheafTowerWithProjections.maximal_boundary_tower s',
        SchemeGeometry_7.IdealSheafTowerWithProjections.maximal_boundary_tower (s.append_reindexed_tower_maps tt hinv), hcd tt]
    refine SchemeGeometry_7.ReindexedSchemeTowerMap.append_tail_point_condition q s'.toSchemeTowerOver s.toSchemeTowerOver
      tt.toSchemeTowerOver c ?_
    intro i hi1 norm_inv_two_mul_i_le_one z hz x'' hx
    rcases eq_or_lt_of_le hi1 with he | hlt
    · subst he
      rw [SchemeGeometry_7.SchemeTowerOver.append_center_at_length] at hz
      rw [SchemeGeometry_7.SchemeTowerOver.append_proj_of_le_length _ _ (le_refl _)] at hx
      have coordinate_height_bound_one := Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp hz
      have hz2 := Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp coordinate_height_bound_one
      have hy := uniform_point_valuation_bound 0 _ hz2 (by omega)
      exact false_of_support_over_image q (s.toSchemeTowerOver.proj s.length) h_loc_18454 arithmetic_family_specialization_condition _ z x'' hx
        (mem_support_of_eq (proj_zero_iso_zero_inv _ _).symm hy)
    · rw [SchemeGeometry_7.SchemeTowerOver.append_center_of_length_lt _ _ hlt] at hz
      rw [SchemeGeometry_7.SchemeTowerOver.append_proj_of_length_lt _ _ hlt] at hx
      have coordinate_height_bound_one := Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp hz
      have hy := uniform_point_valuation_bound (i - s.toSchemeTowerOver.length) _ coordinate_height_bound_one (by omega)
      exact false_of_comp_support_over_image q (s.toSchemeTowerOver.proj s.length) h_loc_18454 arithmetic_family_specialization_condition _
        (tt.toSchemeTowerOver.proj (i - s.toSchemeTowerOver.length)) z x'' hx hy
  obtain ⟨uniform_intermediate_valuation_condition_1, heq, -⟩ := SchemeGeometry_7.SchemeConstructions.specialization_by_dimension_induction h_loc_6437 hinv T P h_arg_243 h_arg_9929 j₁ hspec
      (fun S' _ i => h_arg_243 i S') (fun _ _ _ => rfl) S hV hm hO s [] 0 hft hdim hP hVc
      (by simpa using hj) (fun transform_bivariate hne_103 => SchemeGeometry_7.SchemeModification.terminal_order_disjoint_take_zero S s transform_bivariate hne_103)
  rw [heq]
  exact main _ (SchemeGeometry_7.SchemeTowerOver.ideal_sheaf_tower_to_tower _ _ _ _ _ _)

def smooth_tower_comparison
    (P : ℕ → Prop) (h_arg_243 : ℕ → scheme_parameter_type.{u}) (h_arg_9929 : scheme_parameter_type.{u}) (j₁ : ℕ)
    (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (s' : IdealSheafTowerWithProjections (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).ideal (SchemeGeometry_3.pullback_scheme_with_ideal S q).mult
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary)
    (D : ReindexedSchemeTowerMap q s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (h_loc_6437 : ProperCenterCondition.{u}) (hspec : BoundaryBaseChangeCompatibility P j₁ (h_arg_243 j₁) h_arg_9929)
    (hV : S.theta_value_entry_nonvanishing) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).dim)
    (hVc : (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).theta_value_entry_nonvanishing)
    (hj : j₁ < (s.boundary s.length).length)
    (h_loc_24891 : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.terminal_tower_map = ⊤)
    (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (hdim : (SchemeAlgebra.tower_terminal_scheme S s hft [] 0).dim ≤ T.dim) :
    ReindexedSchemeTowerMap q s'.boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S' _ i => h_arg_243 i S') S s [] 0
        j₁).boundary_tower_of_maximal.toBlowupSequence_1 :=
  (boundary_tower_comparison P h_arg_243 h_arg_9929 j₁ S q s s' D hft h_loc_6437 hspec hV hm hO hP hVc hj h_loc_24891
    hinv T hdim).some

end AffineScheme_1

end SchemeGeometry_7

end
