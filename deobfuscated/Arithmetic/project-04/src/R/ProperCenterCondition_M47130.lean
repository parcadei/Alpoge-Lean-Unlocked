import Mathlib
import R.IsNoetherianOfIdealMorphism_M73586
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.IsNoetherianOfAffineSections_M62918
import R.MemOrderAtLeastLocus_M29553
import R.OrderLocusSubsetSupport_M99909
import R.NonemptyOrderLocus_M10459
import R.IdealSheafMulMono_M23363
import R.StableUnderBaseChangedEndomorphism_M91027
import R.CubicSplittingHeightTransfer_M17238
import R.TerminalBoundaryBound_M96559
import R.SchemeTowerOver_M88987
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

structure ProperCenterCondition : Prop where
  char_zero_pair_condition :
    ∀ (k : Type u) [Field k] [CharZero k] {P P₁ : Scheme.{u}}
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.IsLocallyNoetherian P₁]
      (π : P₁ ⟶ P) [AlgebraicGeometry.LocallyOfFiniteType (π ≫ p)]
      (Z : P.IdealSheafData) (E : List P.IdealSheafData),
      boundary_resolution_condition p Z E → ideal_morphism_condition π Z →
      ∀ (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ), 1 ≤ μ →
        (∀ x : ↥P, ideal_order_at A x ≤ (μ : ℕ∞)) →
        (Z.support : Set ↥P) ⊆ order_at_least_locus A μ →
        pullback_ideal_sheaf π Z ^ μ * A₁ = A.comap π →
        ∀ H : P.IdealSheafData, ideal_sheaf_order_condition_1 k p A μ H →
          ideal_sheaf_order_condition_1 k (π ≫ p) A₁ μ (transform_ideal_sheaf π Z H)
  center_morphism_condition :
    ∀ {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData), ideal_morphism_condition π Z →
      ∀ (A : X.IdealSheafData) (A₁ : X₁.IdealSheafData) (μ : ℕ),
        pullback_ideal_sheaf π Z ^ μ * A₁ = A.comap π →
        (Z.support : Set ↥X) ⊆ order_at_least_locus A μ →
        order_at_least_locus A₁ μ ⊆ (⇑π.base) ⁻¹' order_at_least_locus A μ
  specialization_stage_spec :
    ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → ∀ (s : T.UltrafilterSpecialization) (i : ℕ), i ≤ s.toBlowupSequence_1.length →
      scheme_complexity (s.toBlowupSequence_1.extend_by_product i) ≤ T.dim
  normalized_gap_condition_4 :
    ∀ (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing),
      (∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) →
      ∃ D : SchemeGeometry_1.FiniteLocalIdeals T,
        SchemeGeometry_1.AffineIdealCover T D wed_100.membership_eq
          (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T)
  scheme_over_field_condition_1 :
    ∀ (k : Type u) [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] (Z H : P.IdealSheafData) (N : List P.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      ideal_sheaves_over_field p (H :: N) → boundary_resolution_condition p Z N → H ≤ Z →
      boundary_resolution_condition p Z (H :: N)
  specialization_stage_condition :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (s : T.UltrafilterSpecialization) (i : ℕ), i ≤ s.toBlowupSequence_1.length →
      (T.hom_congruence_of_trace_nondegenerate s i).theta_value_entry_nonvanishing
  ideal_order_le_mult_of_specialization :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      (∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (s : T.UltrafilterSpecialization) (i : ℕ), i ≤ s.toBlowupSequence_1.length →
        ∀ x : ↥(s.toBlowupSequence_1.extend_by_product i), ideal_order_at (s.ideal i) x ≤ (T.mult : ℕ∞)
  transform_dim_le :
    ∀ (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing),
      scheme_complexity (SchemeAlgebra.scheme_transform T wed_100).scheme ≤ T.dim
  gap_basis_compatibility_2 :
    ∀ (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing),
      (∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) →
      SchemeGeometry_1.AffineIdealCover T (SchemeAlgebra.finite_local_ideals_1 T wed_100) wed_100.membership_eq
        (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T) →
      (SchemeAlgebra.scheme_transform T wed_100).theta_value_entry_nonvanishing
  transform_ideal_condition_1 :
    ∀ (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing),
      SchemeGeometry_1.AffineIdealCover T (SchemeAlgebra.finite_local_ideals_1 T wed_100) wed_100.membership_eq
        (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T) →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec],
        ideal_sheaf_order_condition_1 (SchemeAlgebra.scheme_transform T wed_100).base
          (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec
          (SchemeAlgebra.scheme_transform T wed_100).ideal (SchemeAlgebra.boundary_length_1 T)
          (SchemeAlgebra.normalized_gap_ideal T wed_100)
  transform_boundary_condition :
    ∀ (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing),
      SchemeGeometry_1.AffineIdealCover T (SchemeAlgebra.finite_local_ideals_1 T wed_100) wed_100.membership_eq
        (SchemeAlgebra.gap_basis_ideal T wed_100) (SchemeAlgebra.boundary_length_1 T) →
      ideal_sheaves_over_field (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec
        [SchemeAlgebra.normalized_gap_ideal T wed_100]
  scheme_condition_13 : SchemeResolutionPrinciples.{u}

theorem ProperCenterCondition.stage_complexity_le_dim (hf : ProperCenterCondition.{u}) {S : SchemeOverField.{u}} (wed_100 : S.theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    scheme_complexity (s.obj i) ≤ S.dim :=
  hf.specialization_stage_spec S wed_100 s.boundary_tower_of_maximal i (by simpa using hi)

theorem ProperCenterCondition.terminal_boundary_extension_condition (hf : ProperCenterCondition.{u}) {T S : SchemeOverField.{u}} (wed_100 : S.theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (hdim : S.dim ≤ T.dim) :
    (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).dim ≤ T.dim :=
  le_trans (hf.stage_complexity_le_dim wed_100 s s.length le_rfl) hdim

private theorem order_condition_congr {k : Type u} [Field k] {X : Scheme.{u}}
    {p q : X ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.LocallyOfFiniteType q] (h : p = q) {A : X.IdealSheafData} {m : ℕ}
    {H : X.IdealSheafData} (hH : ideal_sheaf_order_condition_1 k p A m H) :
    ideal_sheaf_order_condition_1 k q A m H := by
  subst h
  exact hH

theorem ProperCenterCondition.proper_center_at_stage (hf : ProperCenterCondition.{u}) {T : SchemeOverField.{u}}
    (wed_100 : T.theta_value_entry_nonvanishing) (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.UltrafilterSpecialization) (i : ℕ) (hi : i < s.toBlowupSequence_1.length)
    [AlgebraicGeometry.LocallyOfFiniteType (s.boundary_structure_morphism i)]
    [AlgebraicGeometry.LocallyOfFiniteType (s.boundary_structure_morphism (i + 1))]
    (H : (s.toBlowupSequence_1.extend_by_product i).IdealSheafData)
    (hH : ideal_sheaf_order_condition_1 T.base (s.boundary_structure_morphism i) (s.ideal i) T.mult H) :
    ideal_sheaf_order_condition_1 T.base (s.boundary_structure_morphism (i + 1)) (s.ideal (i + 1)) T.mult
      (transform_ideal_sheaf (s.toBlowupSequence_1.transition_map i) (s.toBlowupSequence_1.center i) H) := by
  have hi' : i ≤ s.toBlowupSequence_1.length := le_of_lt hi
  have h_loc_18471 := hf.specialization_stage_condition T wed_100 s i hi'
  have h_loc_10411 := hf.specialization_stage_condition T wed_100 s (i + 1) hi
  have : CharZero T.base := wed_100.charZero
  have : AlgebraicGeometry.Smooth (s.boundary_structure_morphism i) := h_loc_18471.smooth
  have hno : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence_1.extend_by_product (i + 1)) := h_loc_10411.is_noetherian_of_ideal_morphism
  have : AlgebraicGeometry.IsLocallyNoetherian (s.toBlowupSequence_1.extend_by_product (i + 1)) := inferInstance
  have : AlgebraicGeometry.LocallyOfFiniteType
      (s.toBlowupSequence_1.transition_map i ≫ s.boundary_structure_morphism i) := by
    rw [← IdealBoundarySequence.boundary_structure_succ]
    infer_instance
  have h_loc_23664 : boundary_resolution_condition (s.boundary_structure_morphism i) (s.toBlowupSequence_1.center i) (s.boundary i) := by
    rw [IdealBoundarySequence.boundary_structure_map_eq]
    exact s.boundary_open_subscheme_property i hi
  have key := hf.char_zero_pair_condition T.base (s.boundary_structure_morphism i)
    (s.toBlowupSequence_1.transition_map i) (s.toBlowupSequence_1.center i) (s.boundary i) h_loc_23664
    (s.toBlowupSequence_1.transition_is_blowup i hi) (s.ideal i) (s.ideal (i + 1)) T.mult
    wed_100.one_le_mult (hf.ideal_order_le_mult_of_specialization T wed_100 h_loc_11950 s i hi') (s.invariant_boundary_lt_eq i hi)
    (s.boundary_index_lt_1 i hi) H hH
  exact order_condition_congr (IdealBoundarySequence.boundary_structure_succ s i).symm key

theorem ProperCenterCondition.stage_ideal_boundary_condition (hf : ProperCenterCondition.{u}) {T : SchemeOverField.{u}}
    (s : T.UltrafilterSpecialization) (i : ℕ) (hi : i < s.toBlowupSequence_1.length)
    [AlgebraicGeometry.Smooth (s.boundary_structure_morphism i)]
    (H : (s.toBlowupSequence_1.extend_by_product i).IdealSheafData)
    (N : List (s.toBlowupSequence_1.extend_by_product i).IdealSheafData)
    (h_loc_23664 : ideal_sheaves_over_field (s.boundary_structure_morphism i) (H :: N))
    (h_loc_20193 : boundary_resolution_condition (s.boundary_structure_morphism i) (s.toBlowupSequence_1.center i) N)
    (h_mem_1333 : H ≤ s.toBlowupSequence_1.center i) :
    boundary_resolution_condition (s.boundary_structure_morphism i) (s.toBlowupSequence_1.center i) (H :: N) := by
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth
      ((s.toBlowupSequence_1.center i).subschemeι ≫ s.boundary_structure_morphism i) := by
    rw [IdealBoundarySequence.boundary_structure_map_eq]
    exact s.smooth_boundary_strata i hi
  exact hf.scheme_over_field_condition_1 T.base (s.boundary_structure_morphism i) (s.toBlowupSequence_1.center i) H N eval2_smul_of_is_homogeneous h_loc_23664 h_loc_20193 h_mem_1333

theorem smooth_center_support {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z J : P.IdealSheafData)
    (int_109 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (hsupp : (Z.support : Set ↥P) ⊆ (J.support : Set ↥P)) :
    J ≤ Z := by
  have hZ' : Scheme.IdealSheafData.vanishingIdeal Z.support = Z :=
    vanishing_ideal_of_smooth_subscheme p Z int_109
  have hle : Z.support ≤ J.support := SetLike.coe_subset_coe.mp hsupp
  have mem_bot_of_is_algebraic := Scheme.IdealSheafData.gc (X := P) J Z.support
  have h2 : J ≤ Scheme.IdealSheafData.vanishingIdeal Z.support := mem_bot_of_is_algebraic.mp hle
  rw [hZ'] at h2
  exact h2

theorem ProperCenterCondition.proper_center_support (hf : ProperCenterCondition.{u}) {T : SchemeOverField.{u}}
    (wed_100 : T.theta_value_entry_nonvanishing) (s : T.UltrafilterSpecialization) (i : ℕ) (hi : i < s.toBlowupSequence_1.length)
    (J : (s.toBlowupSequence_1.extend_by_product i).IdealSheafData)
    (hsupp : ((s.toBlowupSequence_1.center i).support : Set ↥(s.toBlowupSequence_1.extend_by_product i))
      ⊆ (J.support : Set ↥(s.toBlowupSequence_1.extend_by_product i))) :
    J ≤ s.toBlowupSequence_1.center i := by
  have : CharZero T.base := wed_100.charZero
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (s.boundary_structure_morphism i) :=
    (hf.specialization_stage_condition T wed_100 s i (le_of_lt hi)).smooth
  have hc : AlgebraicGeometry.Smooth
      ((s.toBlowupSequence_1.center i).subschemeι ≫ s.boundary_structure_morphism i) := by
    rw [IdealBoundarySequence.boundary_structure_map_eq]
    exact s.smooth_boundary_strata i hi
  exact smooth_center_support (s.boundary_structure_morphism i) (s.toBlowupSequence_1.center i) J hc hsupp

theorem ProperCenterCondition.specialization_ideal_condition (hf : ProperCenterCondition.{u}) {T : SchemeOverField.{u}}
    (wed_100 : T.theta_value_entry_nonvanishing) (s : T.UltrafilterSpecialization) : boundary_sequence_admissible s := by
  intro i hi
  exact fun J hsupp => hf.proper_center_support wed_100 s i hi J hsupp

theorem ProperCenterCondition.maximal_boundary_tower_condition (hf : ProperCenterCondition.{u}) {S : SchemeOverField.{u}}
    (wed_100 : S.theta_value_entry_nonvanishing) (u : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) :
    boundary_sequence_admissible u.boundary_tower_of_maximal :=
  hf.specialization_ideal_condition wed_100 u.boundary_tower_of_maximal

end SchemeGeometry_7
