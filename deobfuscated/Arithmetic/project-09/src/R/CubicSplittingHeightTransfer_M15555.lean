import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.FlatBaseChangeCompatible_M04576
import R.PlaneInterpolationBound_M40628
import R.OrderLocusSubsetSupport_M99909
import R.NonemptyOrderLocus_M10459
import R.IdealSheafMulMono_M23363
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryIdealFactorization_M28420
import R.TransformBoundaryLength_M91976
import R.SurjectiveOfFiniteLocalIdeals_M69294
import R.ResolutionStepOfSmooth_M49351
import R.CubicSplittingHeightTransfer_M17238
import R.CubicSplittingHeightTransfer_M97270
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.GapIdealCenterAdmissibility_M35643
import R.ProperCenterCondition_M47130
import R.LocallyNoetherianTowerObj_M62695
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem scheme_data_compatible.scheme_data_map_congr {X' X : Scheme.{u}} {g g' : X' ⟶ X}
    {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (h : scheme_data_compatible g t s) (hg : g = g') :
    scheme_data_compatible g' t s := by
  subst hg
  exact h

theorem scheme_data_compatible.scheme_data_compatible_congr_1 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (h : scheme_data_compatible g t s) (ht : t = t') :
    scheme_data_compatible g t' s := by
  subst ht
  exact h

theorem scheme_data_compatible.scheme_data_compatible_congr_right {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSequence_1 X'} {s s' : BlowupSequence_1 X} (h : scheme_data_compatible g t s) (hs : s = s') :
    scheme_data_compatible g t s' := by
  subst hs
  exact h

theorem scheme_data_compatible.compatible_flat_pullback {Q Y X : Scheme.{u}} {φ : Q ⟶ Y} {h : Y ⟶ X}
    [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.Flat h]
    {u : BlowupSequence_1 Q} {s : BlowupSequence_1 X}
    (hu : scheme_data_compatible (φ ≫ h) u s) :
    scheme_data_compatible φ u (s.flat_pullback h) := by
  have ht : scheme_data_compatible h (s.flat_pullback h) s :=
    flat_base_change_compatible s h
  have hw : scheme_data_compatible φ ((s.flat_pullback h).flat_pullback φ) (s.flat_pullback h) :=
    flat_base_change_compatible (s.flat_pullback h) φ
  have hwc : scheme_data_compatible (φ ≫ h) ((s.flat_pullback h).flat_pullback φ) s := hw.comp ht
  exact hw.scheme_data_compatible_of_equivalent (hwc.plane_interpolation_bound hu)

theorem comap_ne_top_iff_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.Surjective f] (J : Y.IdealSheafData) :
    J.comap f ≠ ⊤ ↔ J ≠ ⊤ := by
  have hsurj : Function.Surjective f.base := AlgebraicGeometry.Surjective.surj
  have htop : (⊤ : Y.IdealSheafData).comap f = ⊤ := by simp
  have hpre : ((J.comap f).support : Set ↥X) = f.base ⁻¹' ((J.support : Set ↥Y)) := by simp
  have hbot : J.support = ⊥ → J = ⊤ := by simp
  constructor
  · intro h blo_104
    apply h
    rw [blo_104, htop]
  · intro blo_104 h
    apply blo_104
    apply hbot
    apply SetLike.ext'
    have hsupp : ((J.support : Set ↥Y)) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∈ ((J.comap f).support : Set ↥X) := by
        rw [hpre]
        exact Set.mem_preimage.mpr hy
      rw [h] at hx
      simp at hx
    simpa using hsupp

namespace SchemeConstructions_1

theorem compare_ideals_over_field {T₁ T₂ : SchemeOverField.{u}} (hT : T₁ = T₂)
    (h_arg_1697 : AlgebraicGeometry.LocallyOfFiniteType T₁.structure_morphism_to_spec)
    (h_arg_3388 : AlgebraicGeometry.LocallyOfFiniteType T₂.structure_morphism_to_spec)
    (H₁ : T₁.scheme.IdealSheafData) (H₂ : T₂.scheme.IdealSheafData) (hH : HEq H₁ H₂)
    (h : haveI := h_arg_3388;
      ideal_sheaf_order_condition_1 T₂.base T₂.structure_morphism_to_spec T₂.ideal T₂.mult H₂) :
    haveI := h_arg_1697;
      ideal_sheaf_order_condition_1 T₁.base T₁.structure_morphism_to_spec T₁.ideal T₁.mult H₁ := by
  subst hT
  have h_mem_1351 : H₁ = H₂ := eq_of_heq hH
  subst h_mem_1351
  exact h

theorem ideal_list_property_of_comparison {T₁ T₂ : SchemeOverField.{u}} (hT : T₁ = T₂)
    (L₁ : List T₁.scheme.IdealSheafData) (L₂ : List T₂.scheme.IdealSheafData) (hL : HEq L₁ L₂)
    (h : ideal_sheaves_over_field T₂.structure_morphism_to_spec L₂) :
    ideal_sheaves_over_field T₁.structure_morphism_to_spec L₁ := by
  subst hT
  have h_loc_16413 : L₁ = L₂ := eq_of_heq hL
  subst h_loc_16413
  exact h

theorem empty_order_locus_comap (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) {Y : Scheme.{u}}
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hemp : order_at_least_locus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    order_at_least_locus (T.ideal.comap h) T.mult = (∅ : Set ↥Y) := by
  have hcz : CharZero T.base := by
    cases wed_100
    assumption
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := by
    cases wed_100
    assumption
  rw [order_at_least_locus_comap_smooth T.base T.structure_morphism_to_spec h T.ideal T.mult, hemp, Set.preimage_empty]

private theorem terminal_boundary_extension_condition (h_loc_6437 : _root_.SchemeGeometry_7.ProperCenterCondition.{u})
    (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).dim ≤ S.dim :=
  h_loc_6437.specialization_stage_spec S hV s.boundary_tower_of_maximal s.length le_rfl

private theorem normalized_tower_dimension_bound (h_loc_6437 : _root_.SchemeGeometry_7.ProperCenterCondition.{u})
    (hinv : IdealSheafLocusInvariance.{u})
    (A : ℕ → scheme_parameter_type.{u}) (T₁ T₂ : SchemeOverField.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing) (hS : S.dim ≤ T₁.dim)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep h_arg_7643 : ℕ) :
    SchemeGeometry_1.extend_tower_with_ideals hinv T₁ (specialization_by_dimension A T₁) S s extra keep h_arg_7643 =
      SchemeGeometry_1.extend_tower_with_ideals hinv T₂ (specialization_by_dimension A T₂) S s extra keep h_arg_7643 := by
  by_cases hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec)
  · have h1 : (SchemeAlgebra.tower_terminal_scheme S s hft extra keep).dim ≤ T₁.dim :=
      le_trans (terminal_boundary_extension_condition h_loc_6437 S hV s hft extra keep) hS
    exact (SchemeAlgebra.terminal_boundary_condition hinv T₁ (specialization_by_dimension A T₁) S s extra keep h_arg_7643
        hft h1).trans
      (SchemeAlgebra.terminal_boundary_condition hinv T₂ (specialization_by_dimension A T₂) S s extra keep h_arg_7643
        hft (le_trans h1 hdim)).symm
  · exact (SchemeAlgebra.tower_with_extra_boundary hinv T₁ (specialization_by_dimension A T₁) S s extra
        keep h_arg_7643 hft).trans
      (SchemeAlgebra.tower_with_extra_boundary hinv T₂ (specialization_by_dimension A T₂) S s extra
        keep h_arg_7643 hft).symm

private theorem dimension_bound_induction_step (h_loc_6437 : _root_.SchemeGeometry_7.ProperCenterCondition.{u})
    (hinv : IdealSheafLocusInvariance.{u})
    (A : ℕ → scheme_parameter_type.{u}) (T₁ T₂ : SchemeOverField.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing) (hS : S.dim ≤ T₁.dim) (j : ℕ) :
    SchemeGeometry_1.iterated_ideal_tower hinv T₁ (specialization_by_dimension A T₁) S j =
      SchemeGeometry_1.iterated_ideal_tower hinv T₂ (specialization_by_dimension A T₂) S j := by
  induction j with
  | zero =>
    rw [SchemeAlgebra.specialization_induction_step hinv T₁ (specialization_by_dimension A T₁) S,
      SchemeAlgebra.specialization_induction_step hinv T₂ (specialization_by_dimension A T₂) S]
  | succ n ih =>
    rw [SchemeAlgebra.boundary_specialization_induction_step hinv T₁ (specialization_by_dimension A T₁) S n,
      SchemeAlgebra.boundary_specialization_induction_step hinv T₂ (specialization_by_dimension A T₂) S n, ih]
    exact normalized_tower_dimension_bound h_loc_6437 hinv A T₁ T₂ hdim S hV hS
      (SchemeGeometry_1.iterated_ideal_tower hinv T₂ (specialization_by_dimension A T₂) S n) [] 0 n

theorem normalized_scheme_with_ideal (h_loc_6437 : _root_.SchemeGeometry_7.ProperCenterCondition.{u})
    (hinv : IdealSheafLocusInvariance.{u})
    (A : ℕ → scheme_parameter_type.{u}) (T₁ T₂ : SchemeOverField.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing) (hS : S.dim ≤ T₁.dim)
    (H : S.scheme.IdealSheafData) :
    SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T₁ (specialization_by_dimension A T₁) S H =
      SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T₂ (specialization_by_dimension A T₂) S H := by
  rw [SchemeAlgebra.invariant_tower_eq_extension hinv T₁ (specialization_by_dimension A T₁) S H,
    SchemeAlgebra.invariant_tower_eq_extension hinv T₂ (specialization_by_dimension A T₂) S H,
    dimension_bound_induction_step h_loc_6437 hinv A T₁ T₂ hdim S hV hS S.boundary.length]
  exact normalized_tower_dimension_bound h_loc_6437 hinv A T₁ T₂ hdim S hV hS _ _ S.boundary.length 0

theorem ideal_transport_heq (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : (S : SchemeOverField.{u}) → S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization)
    {S₁ S₂ : SchemeOverField.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T rc S₁ H₁).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T rc S₂ H₂).boundary_tower_of_maximal.toBlowupSequence_1 := by
  subst hS
  have h_mem_1351 : H₁ = H₂ := eq_of_heq hH
  subst h_mem_1351
  exact HEq.refl _

def tower_parameter_condition (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → scheme_parameter_type.{u}) : Prop :=
  ∀ (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T) (d : SchemeTowerOver T.scheme),
    scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection T h.valid)
        (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (specialization_by_dimension A T)).blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers →
      d.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary

def dimension_bound_condition (P : ℕ → Prop) : Prop :=
  ∀ (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T),
    AlgebraicGeometry.Surjective (SchemeAlgebra.normalized_scheme_projection T h.valid) ∧
      AlgebraicGeometry.Flat (SchemeAlgebra.normalized_scheme_projection T h.valid)

def normalized_gap_basis_transfer : Prop :=
  ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → (SchemeGeometry_1.cubic_splitting_height_transfer T).theta_value_entry_nonvanishing

def proper_center_hypothesis : Prop :=
  ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ d : SchemeTowerOver T.scheme,
    d.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary →
      d.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary

theorem scheme_induction_rules_imply_locus_rule {hinv : IdealSheafLocusInvariance.{u}} {P : ℕ → Prop}
    {A : ℕ → scheme_parameter_type.{u}} {B : scheme_parameter_type.{u}}
    (hd : SchemeInductionRules hinv P A B) : tower_parameter_condition hinv P A := by
  intro T h d hpb
  have hm : d.SchemeTowerIdealConditions T.structure_morphism_to_spec (SchemeAlgebra.gap_basis_ideal T h.valid)
      (SchemeAlgebra.boundary_length_1 T) T.boundary := hd.ideal_sheaf_tower_spec T h d hpb
  exact ((gap_basis_boundary_conditions hinv P A B hd T h d).1).mpr hm

theorem scheme_induction_rules_imply_algebra_rule {hinv : IdealSheafLocusInvariance.{u}} {P : ℕ → Prop}
    {A : ℕ → scheme_parameter_type.{u}} {B : scheme_parameter_type.{u}}
    (hd : SchemeInductionRules hinv P A B) : dimension_bound_condition.{u} P := by
  intro T h
  exact ⟨hd.surjective_of_finite_local_ideals T h, hd.structure_map_flat T h⟩

theorem resolution_of_scheme_induction {hinv : IdealSheafLocusInvariance.{u}} {P : ℕ → Prop}
    {A : ℕ → scheme_parameter_type.{u}} {B : scheme_parameter_type.{u}}
    (hd : SchemeInductionRules hinv P A B) : normalized_gap_basis_transfer.{u} := by
  intro T hT
  exact hd.transform_normalized_gap_basis T hT

theorem scheme_induction_rules_imply_scheme_rule {hinv : IdealSheafLocusInvariance.{u}} {P : ℕ → Prop}
    {A : ℕ → scheme_parameter_type.{u}} {B : scheme_parameter_type.{u}}
    (hd : SchemeInductionRules hinv P A B) : proper_center_hypothesis.{u} := by
  intro T wed_100 d hm
  exact hd.normalized_gap_condition_3 T wed_100 d T.ideal T.mult hm

theorem CubicSplittingHeightData.cubic_splitting_height_transfer_1 {P : ℕ → Prop} {T : SchemeOverField.{u}} (h : CubicSplittingHeightData P T)
    (htv : normalized_gap_basis_transfer.{u}) : CubicSplittingHeightData P (SchemeGeometry_1.cubic_splitting_height_transfer T) := by
  refine ⟨?_, ?_, ?_, htv T h.valid⟩
  · exact h.dimension_condition
  · exact h.smooth_ideal_reduction
  · exact h.order_locus_nonempty

theorem exists_tower_of_reduction {hinv : IdealSheafLocusInvariance.{u}} {P : ℕ → Prop}
    {A : ℕ → scheme_parameter_type.{u}} (h_loc_6437 : ProperCenterCondition hinv P A)
    (hdesc : tower_parameter_condition hinv P A) (htv : normalized_gap_basis_transfer.{u}) (htm : proper_center_hypothesis.{u})
    (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T) :
    ∃ d : SchemeTowerOver T.scheme,
      scheme_data_compatible
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer_1 htv).valid)
          (SchemeAlgebra.transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer_1 htv).valid hinv
            (specialization_by_dimension A (SchemeGeometry_1.cubic_splitting_height_transfer T))).blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers ∧
        (combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1 = d.blowup_sequence_of_tower_with_centers := by
  obtain ⟨d0, has_matrix_derivative_at_ratio⟩ := h_loc_6437.submodule_descent (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer_1 htv)
  obtain ⟨d, h_arg_6935⟩ :=
    SchemeAlgebra.exists_induced_tower
      (T := SchemeGeometry_1.cubic_splitting_height_transfer T)
      (S := SchemeAlgebra.scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer_1 htv).valid)
      (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer_1 htv).valid)
      (SchemeAlgebra.transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer_1 htv).valid hinv
        (specialization_by_dimension A (SchemeGeometry_1.cubic_splitting_height_transfer T)))
      ⟨d0, has_matrix_derivative_at_ratio⟩
  have hpb : scheme_data_compatible
      (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer_1 htv).valid)
      (SchemeAlgebra.transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer_1 htv).valid hinv
        (specialization_by_dimension A (SchemeGeometry_1.cubic_splitting_height_transfer T))).blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers :=
    SchemeAlgebra.induced_tower_compatible _ _ h_arg_6935
  have hm0 : d.SchemeTowerIdealConditions (SchemeGeometry_1.cubic_splitting_height_transfer T).structure_morphism_to_spec (SchemeGeometry_1.cubic_splitting_height_transfer T).ideal
      (SchemeGeometry_1.cubic_splitting_height_transfer T).mult (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary :=
    hdesc (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer_1 htv) d hpb
  have hm : d.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary := htm T h.valid d hm0
  refine ⟨d, hpb, ?_⟩
  rw [specialization_by_dimension_eq,
    SchemeAlgebra.tower_of_normalized_boundary hinv T (specialization_by_dimension A T) h.valid h.order_locus_ne_empty
      (h.cubic_splitting_height_transfer_1 htv).valid d h_arg_6935]
  exact SchemeAlgebra.tower_of_centers_eq T d hm

theorem gap_basis_tower_congr (hinv : IdealSheafLocusInvariance.{u})
    (A : ℕ → scheme_parameter_type.{u}) {T₁ T₂ : SchemeOverField.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.theta_value_entry_nonvanishing) (hv₂ : T₂.theta_value_entry_nonvanishing) (d : SchemeTowerOver T₁.scheme) {Z : Scheme.{u}}
    (ψ : T₂.scheme ⟶ Z) (w : BlowupSequence_1 Z)
    (automorphy_function_size : ∀ e : SchemeTowerOver T₂.scheme,
      scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection T₂ hv₂)
          (SchemeAlgebra.transformed_ideal_tower T₂ hv₂ hinv (specialization_by_dimension A T₂)).blowup_sequence_of_tower_with_centers e.blowup_sequence_of_tower_with_centers →
        scheme_data_compatible ψ e.blowup_sequence_of_tower_with_centers w)
    (hd : scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection T₁ hv₁)
      (SchemeAlgebra.transformed_ideal_tower T₁ hv₁ hinv (specialization_by_dimension A T₁)).blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) :
    scheme_data_compatible (eqToHom (congrArg SchemeOverField.scheme hT) ≫ ψ) d.blowup_sequence_of_tower_with_centers w := by
  cases hT
  have h : scheme_data_compatible ψ d.blowup_sequence_of_tower_with_centers w := automorphy_function_size d hd
  refine h.scheme_data_map_congr ?_
  simp

end SchemeConstructions_1

end SchemeGeometry_7

end
