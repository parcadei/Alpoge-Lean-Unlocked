import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.MarkedIdealReductionOfTwoLe_M44920
import R.SmoothCenterHypotheses_M37205
import R.BddAboveOfOrderBound_M63285
import R.BoundaryAdjustedIdealEqOfUnique_M50169
import R.BoundaryIdealFactorization_M28420
import R.ExistsRootReflectionMatrix_M99844
import R.TowerDimLe_M81764
import R.NormalizedGapOfFactorization_M44066
import R.NormalizedGapBasisSupPow_M29997
import R.EventuallySiegelFamilyEstimate_M44529
import R.AdmissibleNonemptyCenter_M37079
import R.IntegralLieBracketBasis_M20838
import R.IsBoundaryCompatibleGapBasis_M63390
import R.MonomialIdealFactorization_M04777
import R.SmoothPushforward_M01475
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

section h_arg_8286

abbrev terminal_scheme_with_ideal_1 (T : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) : SchemeOverField.{u} :=
  tower_end_with_ideal T s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)

theorem terminal_order_le_tower_length (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}}
    (hT : T.theta_value_entry_nonvanishing) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    ∀ x ∈ order_at_least_locus (s.ideal s.length) T.mult,
      ideal_order_at (terminal_ideal T s) x ≤ ((ideal_tower_length T s : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := exists_terminal_order_bound hG hT s
  intro x hx
  have h := order_at_le_order_on_set (terminal_ideal T s) hB
    (order_at_least_locus (s.ideal s.length) T.mult) hx
  exact h

theorem terminal_ideal_order_le (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) (hcont : ideal_tower_condition T s) :
    ∀ x : ↥(s.obj s.length),
      ideal_order_at (terminal_ideal_sheaf T s) x ≤ ((T.mult * ideal_tower_length T s : ℕ) : ℕ∞) := by
  have hs : 1 ≤ ideal_tower_length T s := (tower_condition_iff_positive_length T s).mp hcont
  have hT' : (tower_end_with_ideal T s (s.ideal s.length) T.mult).theta_value_entry_nonvanishing := normalized_gap_basis_terminal hG hT s
  have h_loc_11950 := terminal_order_le_tower_length hG hT s
  intro x
  exact (normalized_gap_basis_sup_pow hT' hs h_loc_11950).2 x

theorem terminal_stage_normalized (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) (hcont : ideal_tower_condition T s) :
    (terminal_scheme_with_ideal_1 T s).theta_value_entry_nonvanishing := by
  have h1 : (tower_end_with_ideal T s (s.ideal s.length) T.mult).theta_value_entry_nonvanishing := normalized_gap_basis_terminal hG hT s
  have wed_100 : 1 ≤ ideal_tower_length T s := (tower_condition_iff_positive_length T s).mp hcont
  have h_loc_11950 : ∀ x ∈ order_at_least_locus (s.ideal s.length) T.mult,
      ideal_order_at (terminal_ideal T s) x ≤ ((ideal_tower_length T s : ℕ) : ℕ∞) :=
    terminal_order_le_tower_length hG hT s
  exact (normalized_gap_basis_sup_pow h1 wed_100 h_loc_11950).1

theorem ideal_order_comap_eq_to_hom {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData) (x : ↥A) :
    ideal_order_at (J.comap (eqToHom h)) x = ideal_order_at J ((eqToHom h).base x) := by
  subst h
  simp

end h_arg_8286

section Round

theorem terminal_specialization_condition (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (A : scheme_parameter_type.{u}) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : ideal_tower_condition T s) :
    (IdealSheafTowerWithProjections.compatible_tower_of_centers
          (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)
            (tower_dim_le hG hT s _ _))).toSchemeTowerOver.SchemeTowerIdealConditions
      (s.proj s.length ≫ T.structure_morphism_to_spec) (s.ideal s.length) T.mult (s.boundary s.length) := by
  have hs : 1 ≤ ideal_tower_length T s := (tower_condition_iff_positive_length T s).mp hcont
  have hT' : (tower_end_with_ideal T s (s.ideal s.length) T.mult).theta_value_entry_nonvanishing := normalized_gap_basis_terminal hG hT s
  have hsplit := terminal_ideal_transform_relation hG hT s
  have h_loc_11950 := terminal_order_le_tower_length hG hT s
  exact order_bound_on_locus_1 hG hT' hsplit hs h_loc_11950
    (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)
      (tower_dim_le hG hT s _ _))

def continue_ideal_tower (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (A : scheme_parameter_type.{u}) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : ideal_tower_condition T s) :
    IdealSheafTowerWithProjections (s.proj s.length ≫ T.structure_morphism_to_spec) (s.ideal s.length) T.mult
      (s.boundary s.length) :=
  SchemeTowerOver.ideal_sheaf_tower_of_centers
    (IdealSheafTowerWithProjections.compatible_tower_of_centers
        (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)
          (tower_dim_le hG hT s _ _))).toSchemeTowerOver
    (s.proj s.length ≫ T.structure_morphism_to_spec) (s.ideal s.length) T.mult (s.boundary s.length)
    (terminal_specialization_condition hG hT A s hcont)

@[simp]
theorem dimension_induction_specialization_terminal (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (A : scheme_parameter_type.{u}) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : ideal_tower_condition T s) :
    (continue_ideal_tower hG hT A s hcont).length =
      (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)
        (tower_dim_le hG hT s _ _)).length :=
  rfl

private theorem empty_order_locus_of_iso {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (e : Y ≅ X) (J : X.IdealSheafData) (c : ℕ)
    (blo_104 : order_at_least_locus (J.comap e.hom) c = ∅) : order_at_least_locus J c = ∅ := by
  have hhom : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hinv : AlgebraicGeometry.Smooth e.inv := inferInstance
  have hp : AlgebraicGeometry.Smooth (e.hom ≫ p) := inferInstance
  have hcomp : (J.comap e.hom).comap e.inv = J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have key := image_order_locus_subset k (e.hom ≫ p) e.inv (J.comap e.hom) c
  rw [hcomp, blo_104] at key
  exact Set.image_eq_empty.mp (Set.subset_empty_iff.mp key)

theorem tower_condition_pos (hG : SmoothCenterHypotheses_1.{u}) {n : ℕ} {A B : scheme_parameter_type.{u}}
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (hdim : T.dim ≤ n) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : ideal_tower_condition T s) :
    0 < (recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)
      (tower_dim_le hG hT s _ _)).length := by
  have wed_100 : 1 ≤ ideal_tower_length T s := (tower_condition_iff_positive_length T s).mp hcont
  have hm : 1 ≤ T.mult := hT.one_le_mult
  have h_loc_19547 : (terminal_scheme_with_ideal_1 T s).theta_value_entry_nonvanishing := terminal_stage_normalized hG hT s hcont
  have h_le_2251 : (terminal_scheme_with_ideal_1 T s).dim ≤ n :=
    le_trans (tower_dim_le hG hT s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)) hdim
  have h_loc_9442 : (terminal_scheme_with_ideal_1 T s).admissible_scheme_with_ideal :=
    (SchemeOverField.order_bound_iff _).mpr (terminal_ideal_order_le hG hT s hcont)
  have h_loc_16327 : recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)
      (tower_dim_le hG hT s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)) =
      A (terminal_scheme_with_ideal_1 T s) := rfl
  rw [h_loc_16327]
  rcases Nat.eq_zero_or_pos (A (terminal_scheme_with_ideal_1 T s)).length with h0 | hpos
  · exfalso
    have hcz : CharZero T.base := hT.charZero
    have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (s.proj s.length ≫ T.structure_morphism_to_spec) := h_loc_19547.smooth
    have hres := (IdealBoundarySequence.terminal_iff_order_locus_empty (A (terminal_scheme_with_ideal_1 T s))).mp
      (hspec.smooth_scheme_of_char_zero (terminal_scheme_with_ideal_1 T s) h_loc_19547 h_le_2251 h_loc_9442)
    rw [IdealBoundarySequence.terminal_ideal_eq, h0, IdealBoundarySequence.eq_zero_of_pderiv_closed] at hres
    have hempty : order_at_least_locus (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s) = ∅ :=
      empty_order_locus_of_iso (s.proj s.length ≫ T.structure_morphism_to_spec)
        (A (terminal_scheme_with_ideal_1 T s)).isoZero (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s) hres
    have h_loc_5044 := (order_locus_sup_empty_iff T.base (s.proj s.length ≫ T.structure_morphism_to_spec)
      (terminal_ideal T s) (s.ideal s.length) hm wed_100).mp hempty
    obtain ⟨has_normalized_inverse_data, h_le_2249⟩ := exists_terminal_order_bound hG hT s
    have hlt := order_on_set_lt_of_forall (terminal_ideal T s) h_le_2249
      (order_at_least_locus (s.ideal s.length) T.mult) wed_100 h_loc_5044
    have hpi : ideal_tower_length T s =
        ideal_order_on_set (terminal_ideal T s) (order_at_least_locus (s.ideal s.length) T.mult) := rfl
    rw [hpi] at hlt
    exact lt_irrefl _ hlt
  · exact hpos

theorem specialize_tower_eq_append (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (A : scheme_parameter_type.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) (hcont : ideal_tower_condition T s) :
    specialized_ideal_tower hinv T (dimension_induction_specialization T A) s =
      s.append_reindexed_tower_maps (continue_ideal_tower hG hT A s hcont) hinv := by
  exact specialization_by_dimension_induction hinv T (dimension_induction_specialization T A) s (terminal_ideal_sheaf T s)
    (T.mult * ideal_tower_length T s) (tower_dim_le hG hT s _ _)
    (terminal_specialization_condition hG hT A s hcont)

private noncomputable def marked_scheme_complexity_1 {k : Type u} [Field k] (μ : ℕ)
    (D : MarkedScheme k) : ℕ :=
  ideal_order_on_set (boundary_adjusted_ideal D.boundary D.ideal) (order_at_least_locus D.ideal μ)

private theorem invariant_eq_to_iso {k : Type u} [Field k] (μ : ℕ)
    (D : MarkedScheme k) {A : Scheme.{u}} (h : A = D.embedding_comparison_of_general_type) :
    marked_scheme_complexity_1 μ (D.eventually_siegel_family_estimate (eqToIso h)) = marked_scheme_complexity_1 μ D := by
  subst h
  exact congrArg (marked_scheme_complexity_1 μ) (MarkedScheme.transport_refl D)

private noncomputable def boundary_sequence_of_tower (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}}
    (hT : T.theta_value_entry_nonvanishing) (A : scheme_parameter_type.{u})
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    IdealBoundarySequence (s.proj s.length ≫ T.structure_morphism_to_spec) (terminal_ideal_sheaf T s)
      (T.mult * ideal_tower_length T s) (s.boundary s.length) :=
  recursive_specialization_1 T (dimension_induction_specialization T A) s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)
    (tower_dim_le hG hT s _ _)

private theorem boundary_sequence_ideal (hG : SmoothCenterHypotheses_1.{u}) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (A : scheme_parameter_type.{u}) (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hcont : ideal_tower_condition T s) : ∀ i : ℕ,
    (continue_ideal_tower hG hT A s hcont).ideal i
      = IdealBoundarySequence.controlled_transform_1 (boundary_sequence_of_tower hG hT A s) (s.ideal s.length)
          T.mult i := by
  intro i
  induction i with
  | zero => rfl
  | succ j ih =>
      rw [IdealBoundarySequence.tower_transition_ideal_transform, ← ih]
      rfl

theorem tower_continuation_criterion (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) (hcont : ideal_tower_condition T s) :
    ideal_tower_length T (specialized_ideal_tower hinv T (dimension_induction_specialization T A) s) < ideal_tower_length T s := by
  have hs1 : 1 ≤ ideal_tower_length T s := (tower_condition_iff_positive_length T s).mp hcont
  have ht : 0 < (continue_ideal_tower hG hT A s hcont).length :=
    tower_condition_pos hG hspec hT hdim s hcont
  have polynomial_relation_iff : (tower_end_with_ideal T s (s.ideal s.length) T.mult).theta_value_entry_nonvanishing := normalized_gap_basis_terminal hG hT s
  have hsplit := terminal_ideal_transform_relation hG hT s
  have h_loc_11950 := terminal_order_le_tower_length hG hT s
  have polynomial_comparison : (continue_ideal_tower hG hT A s hcont).boundary (continue_ideal_tower hG hT A s hcont).length
      = (boundary_sequence_of_tower hG hT A s).boundary
          (boundary_sequence_of_tower hG hT A s).length := by
    exact transform_ideal_list_eq_boundary (boundary_sequence_of_tower hG hT A s)
      (boundary_sequence_of_tower hG hT A s).length le_rfl
  have diff_integral_of_matrix_bounds : (continue_ideal_tower hG hT A s hcont).ideal (continue_ideal_tower hG hT A s hcont).length
      = IdealBoundarySequence.controlled_transform_1 (boundary_sequence_of_tower hG hT A s) (s.ideal s.length)
          T.mult (boundary_sequence_of_tower hG hT A s).length := by
    exact boundary_sequence_ideal hG hT A s hcont (continue_ideal_tower hG hT A s hcont).length
  have h_loc_11580 : (continue_ideal_tower hG hT A s hcont).ideal (continue_ideal_tower hG hT A s hcont).length
      = IdealBoundarySequence.controlled_transform_1 (boundary_sequence_of_tower hG hT A s)
          (tower_end_with_ideal T s (s.ideal s.length) T.mult).ideal
          (tower_end_with_ideal T s (s.ideal s.length) T.mult).mult
          (boundary_sequence_of_tower hG hT A s).length := by
    exact diff_integral_of_matrix_bounds
  have hempty : order_at_least_locus ((boundary_sequence_of_tower hG hT A s).ideal
      (boundary_sequence_of_tower hG hT A s).length) (T.mult * ideal_tower_length T s) = ∅ := by
    have hres := hspec.smooth_scheme_of_char_zero (terminal_scheme_with_ideal_1 T s) (terminal_stage_normalized hG hT s hcont)
      (le_trans (tower_dim_le hG hT s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)) hdim)
      ((SchemeOverField.order_bound_iff _).mpr (terminal_ideal_order_le hG hT s hcont))
    have h2 := (IdealBoundarySequence.terminal_iff_order_locus_empty _).mp hres
    rw [IdealBoundarySequence.terminal_ideal_eq] at h2
    exact h2
  have h_loc_6654 := tower_order_bound hG polynomial_relation_iff hsplit hs1 h_loc_11950
    (boundary_sequence_of_tower hG hT A s) hempty
  have hlt : ∀ x ∈ order_at_least_locus (IdealBoundarySequence.controlled_transform_1 (boundary_sequence_of_tower hG hT A s)
        (s.ideal s.length) T.mult (boundary_sequence_of_tower hG hT A s).length) T.mult,
      ideal_order_at (IdealBoundarySequence.controlled_transform_iterate (boundary_sequence_of_tower hG hT A s)
        (terminal_ideal T s) (ideal_tower_length T s)
        (boundary_sequence_of_tower hG hT A s).length) x
        < ((ideal_tower_length T s : ℕ) : ℕ∞) := by
    exact h_loc_6654
  have commuting_matrix_polynomial_relation := (reduction_of_residual_order_bound hG polynomial_relation_iff hsplit hs1 h_loc_11950 (boundary_sequence_of_tower hG hT A s)
    (boundary_sequence_of_tower hG hT A s).length le_rfl).2.1
  have h_loc_15016 : MonomialIdealFactorization
      ((continue_ideal_tower hG hT A s hcont).boundary (continue_ideal_tower hG hT A s hcont).length)
      ((continue_ideal_tower hG hT A s hcont).ideal (continue_ideal_tower hG hT A s hcont).length)
      (IdealBoundarySequence.tower_exceptional_transform (boundary_sequence_of_tower hG hT A s)
        (transform_ideal_sheaf_1 (s.boundary s.length) (s.ideal s.length)) T.mult (ideal_tower_length T s)
        (boundary_sequence_of_tower hG hT A s).length)
      (IdealBoundarySequence.controlled_transform_iterate (boundary_sequence_of_tower hG hT A s) (terminal_ideal T s)
        (ideal_tower_length T s) (boundary_sequence_of_tower hG hT A s).length) := by
    rw [polynomial_comparison, h_loc_11580]
    exact commuting_matrix_polynomial_relation
  have hT' := normalized_gap_basis_terminal hG polynomial_relation_iff (continue_ideal_tower hG hT A s hcont)
  have h_loc_12700 := hG.boundary_adjusted_ideal_eq_of_unique _ hT' _ _ h_loc_15016
  have hNM : boundary_adjusted_ideal
      ((continue_ideal_tower hG hT A s hcont).boundary (continue_ideal_tower hG hT A s hcont).length)
      ((continue_ideal_tower hG hT A s hcont).ideal (continue_ideal_tower hG hT A s hcont).length)
      = IdealBoundarySequence.controlled_transform_iterate (boundary_sequence_of_tower hG hT A s) (terminal_ideal T s)
          (ideal_tower_length T s) (boundary_sequence_of_tower hG hT A s).length := by
    exact h_loc_12700
  obtain ⟨has_normalized_inverse_data, h_le_2249⟩ := exists_terminal_order_bound hG polynomial_relation_iff (continue_ideal_tower hG hT A s hcont)
  have h_loc_10749 : ∀ x : ↥((boundary_sequence_of_tower hG hT A s).extend_by_product
        (boundary_sequence_of_tower hG hT A s).length),
      ideal_order_at (IdealBoundarySequence.controlled_transform_iterate (boundary_sequence_of_tower hG hT A s)
        (terminal_ideal T s) (ideal_tower_length T s)
        (boundary_sequence_of_tower hG hT A s).length) x ≤ (has_normalized_inverse_data : ℕ∞) := by
    intro x
    have h0 : ideal_order_at (boundary_adjusted_ideal
        ((continue_ideal_tower hG hT A s hcont).boundary (continue_ideal_tower hG hT A s hcont).length)
        ((continue_ideal_tower hG hT A s hcont).ideal (continue_ideal_tower hG hT A s hcont).length)) x
          ≤ (has_normalized_inverse_data : ℕ∞) := h_le_2249 x
    rw [hNM] at h0
    exact h0
  have key : ideal_tower_length T (s.append_reindexed_tower_maps (continue_ideal_tower hG hT A s hcont) hinv)
      = marked_scheme_complexity_1 T.mult
        ((continue_ideal_tower hG hT A s hcont).exp_bound_of_based_comparison (continue_ideal_tower hG hT A s hcont).length) := by
    have h1 : ideal_tower_length T (s.append_reindexed_tower_maps (continue_ideal_tower hG hT A s hcont) hinv)
        = marked_scheme_complexity_1 T.mult ((s.append_reindexed_tower_maps (continue_ideal_tower hG hT A s hcont) hinv).exp_bound_of_based_comparison
            (s.append_reindexed_tower_maps (continue_ideal_tower hG hT A s hcont) hinv).length) := rfl
    rw [h1, IdealSheafTowerWithProjections.tower_terminal_iso_compatibility s (continue_ideal_tower hG hT A s hcont) hinv ht]
    exact invariant_eq_to_iso T.mult
      ((continue_ideal_tower hG hT A s hcont).exp_bound_of_based_comparison (continue_ideal_tower hG hT A s hcont).length) _
  rw [specialize_tower_eq_append hG hinv hT A s hcont, key]
  show ideal_order_on_set (boundary_adjusted_ideal
      ((continue_ideal_tower hG hT A s hcont).boundary (continue_ideal_tower hG hT A s hcont).length)
      ((continue_ideal_tower hG hT A s hcont).ideal (continue_ideal_tower hG hT A s hcont).length))
      (order_at_least_locus ((continue_ideal_tower hG hT A s hcont).ideal (continue_ideal_tower hG hT A s hcont).length)
        T.mult) < ideal_tower_length T s
  rw [hNM, diff_integral_of_matrix_bounds]
  exact order_on_set_lt_of_forall _ h_loc_10749 _ hs1 hlt

private theorem support_nonempty_comap_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (h : (J.support : Set ↥Y).Nonempty) :
    ((J.comap e.hom).support : Set ↥X).Nonempty := by
  obtain ⟨y, hy⟩ := h
  refine ⟨e.inv y, ?_⟩
  have hy2 : e.hom (e.inv y) ∈ J.support := by
    rw [Scheme.inv_hom_apply]
    exact hy
  exact (mem_comap_support_iff e.hom J (e.inv y)).mpr hy2

private theorem admissible_nonempty_center_induction {k : Type u} [Field k] {μ : ℕ}
    (hμ : 2 ≤ μ) : marked_scheme_property (fun D : MarkedScheme.{u} k => AdmissibleNonemptyCenter μ D) := by
  intro D A e hD
  exact ⟨support_nonempty_comap_iso e D.center hD.center_nonempty,
    MarkedIdealTransform.marked_ideal_reduction_of_two_le _ _ _ _ _ _ hμ⟩

theorem specialization_tower_condition_1 (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n)
    (s : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) (hcont : ideal_tower_condition T s)
    (hm : 2 ≤ T.mult) (hs : ∀ i < s.length, AdmissibleNonemptyCenter T.mult (s.exp_bound_of_based_comparison i)) (i : ℕ)
    (hi : i < (specialized_ideal_tower hinv T (dimension_induction_specialization T A) s).length) :
    AdmissibleNonemptyCenter T.mult ((specialized_ideal_tower hinv T (dimension_induction_specialization T A) s).exp_bound_of_based_comparison i) := by
  have com_102 : (terminal_scheme_with_ideal_1 T s).theta_value_entry_nonvanishing := terminal_stage_normalized hG hT s hcont
  have hd : (terminal_scheme_with_ideal_1 T s).dim ≤ n :=
    le_trans (tower_dim_le hG hT s (terminal_ideal_sheaf T s) (T.mult * ideal_tower_length T s)) hdim
  have h_loc_25128 : (terminal_scheme_with_ideal_1 T s).admissible_scheme_with_ideal :=
    (SchemeOverField.order_bound_iff (terminal_scheme_with_ideal_1 T s)).mpr
      (terminal_ideal_order_le hG hT s hcont)
  have ht : ∀ j < (continue_ideal_tower hG hT A s hcont).length,
      AdmissibleNonemptyCenter T.mult ((continue_ideal_tower hG hT A s hcont).exp_bound_of_based_comparison j) := by
    intro j hj
    exact ⟨hspec.center_nonempty (terminal_scheme_with_ideal_1 T s) com_102 hd h_loc_25128 j hj,
      MarkedIdealTransform.marked_ideal_reduction_of_two_le _ _ _ _ _ _ hm⟩
  rw [specialize_tower_eq_append hG hinv hT A s hcont] at hi ⊢
  exact IdealSheafTowerWithProjections.append_preserves_stage_property s (continue_ideal_tower hG hT A s hcont) hinv
    (fun D => AdmissibleNonemptyCenter T.mult D) (admissible_nonempty_center_induction hm) hs ht i hi

end Round

section Loop

theorem tower_condition_of_iterate (hinv : IdealSheafLocusInvariance.{u})
    (T : SchemeOverField.{u}) (rc : (S : SchemeOverField.{u}) → S.dim ≤ T.dim → S.UltrafilterSpecialization)
    (s₀ : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) (f : ℕ)
    (h : ideal_tower_condition T (iterate_ideal_sheaf_tower_1 hinv T rc s₀ f)) : ideal_tower_condition T s₀ := by
  revert h
  induction f with
  | zero =>
      intro h
      rwa [iterate_tower_zero] at h
  | succ n ih =>
      intro h
      by_cases hc : ideal_tower_condition T (iterate_ideal_sheaf_tower_1 hinv T rc s₀ n)
      · exact ih hc
      · rw [iterate_tower_succ_eq hinv T rc s₀ n hc] at h
        exact ih h

theorem two_le_of_specialization_continues (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    {n : ℕ} {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n)
    (hcont : ideal_tower_condition T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A))) : 2 ≤ T.mult := by
  have wed_100 : 1 ≤ ideal_tower_length T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) :=
    (tower_condition_iff_positive_length T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A))).mp hcont
  obtain ⟨has_normalized_inverse_data, h_le_2249⟩ := exists_terminal_order_bound hG hT (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A))
  have hlt : ideal_order_on_set (terminal_ideal T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)))
      (order_at_least_locus ((ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)).ideal
        (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)).length) T.mult) < T.mult :=
    order_on_set_lt_of_forall (terminal_ideal T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A))) h_le_2249
      (order_at_least_locus ((ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)).ideal
        (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)).length) T.mult) hT.one_le_mult
      (fun x _ => specialization_terminal_object hG hinv hspec hT hdim x)
  have hpi : ideal_tower_length T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) =
      ideal_order_on_set (terminal_ideal T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)))
        (order_at_least_locus ((ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)).ideal
          (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)).length) T.mult) := rfl
  rw [← hpi] at hlt
  omega

theorem specialization_iterate_step (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n)
    (s₀ : IdealSheafTowerWithProjections T.structure_morphism_to_spec T.ideal T.mult T.boundary) (f : ℕ)
    (h : ideal_tower_condition T (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) s₀ f)) :
    ideal_tower_length T (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) s₀ f) + f ≤ ideal_tower_length T s₀ := by
  revert h
  induction f with
  | zero =>
      intro h
      rw [iterate_tower_zero]
      omega
  | succ m ih =>
      intro h
      by_cases hc : ideal_tower_condition T (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) s₀ m)
      · have exists_square_parameter_configuration := iterate_resolution_succ hinv T (dimension_induction_specialization T A) s₀ m hc
        have hlt : ideal_tower_length T (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) s₀ (m + 1)) <
            ideal_tower_length T (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) s₀ m) := by
          rw [exists_square_parameter_configuration]
          exact tower_continuation_criterion hG hinv hspec hT hdim
            (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) s₀ m) hc
        have h_loc_17198 := ih hc
        omega
      · exfalso
        rw [iterate_tower_succ_eq hinv T (dimension_induction_specialization T A) s₀ m hc] at h
        exact hc h

theorem iterate_specialization_center (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (f : ℕ) (i : ℕ)
    (hi : i <
      (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) f).length) :
    AdmissibleNonemptyCenter T.mult
      ((iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) f).exp_bound_of_based_comparison i) := by
  revert i
  induction f with
  | zero =>
      intro i hi
      rw [iterate_tower_zero] at hi ⊢
      exact specialization_ideal_tower_center hG hinv hspec hT hdim i hi
  | succ m ih =>
      intro i hi
      by_cases hc : ideal_tower_condition T
          (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m)
      · have h_cont_72 : ideal_tower_condition T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) :=
          tower_condition_of_iterate hinv T (dimension_induction_specialization T A)
            (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m hc
        have hm : 2 ≤ T.mult :=
          two_le_of_specialization_continues hG hinv hspec hT hdim h_cont_72
        rw [iterate_resolution_succ hinv T (dimension_induction_specialization T A)
          (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m hc] at hi ⊢
        exact specialization_tower_condition_1 hG hinv hspec hT hdim
          (iterate_ideal_sheaf_tower_1 hinv T (dimension_induction_specialization T A) (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m) hc hm
          (fun j hj => ih j hj) i hi
      · rw [iterate_tower_succ_eq hinv T (dimension_induction_specialization T A)
          (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) m hc] at hi ⊢
        exact ih i hi

theorem specialization_tower_condition (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) :
    ¬ ideal_tower_condition T (tower_of_specialization hinv T (dimension_induction_specialization T A)) := by
  intro h
  rw [specialization_tower_order_bound hinv T (dimension_induction_specialization T A)] at h
  have hle := specialization_iterate_step hG hinv hspec hT hdim
    (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) (ideal_tower_length T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) + 1) h
  omega

theorem specialization_tower_center (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) {n : ℕ}
    {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (i : ℕ)
    (hi : i < (tower_of_specialization hinv T (dimension_induction_specialization T A)).length) :
    AdmissibleNonemptyCenter T.mult ((tower_of_specialization hinv T (dimension_induction_specialization T A)).exp_bound_of_based_comparison i) := by
  rw [specialization_tower_order_bound hinv T (dimension_induction_specialization T A)] at hi ⊢
  exact iterate_specialization_center hG hinv hspec hT hdim
    (ideal_tower_length T (ideal_tower_of_specialization hinv T (dimension_induction_specialization T A)) + 1) i hi

theorem specialization_terminal_locus (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    {n : ℕ} {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) :
    ∀ x ∈ order_at_least_locus ((tower_of_specialization hinv T (dimension_induction_specialization T A)).ideal
        (tower_of_specialization hinv T (dimension_induction_specialization T A)).length) T.mult,
      ideal_order_at (terminal_ideal T (tower_of_specialization hinv T (dimension_induction_specialization T A))) x = 0 := by
  have hnc := specialization_tower_condition hG hinv hspec hT hdim
  have house_zero_2 : ideal_tower_length T (tower_of_specialization hinv T (dimension_induction_specialization T A)) = 0 := by
    by_contra eva_108
    exact hnc ((tower_condition_iff_positive_length T (tower_of_specialization hinv T (dimension_induction_specialization T A))).mpr
      (Nat.one_le_iff_ne_zero.mpr eva_108))
  obtain ⟨has_normalized_inverse_data, h_le_2249⟩ := exists_terminal_order_bound hG hT (tower_of_specialization hinv T (dimension_induction_specialization T A))
  have hpi : ideal_tower_length T (tower_of_specialization hinv T (dimension_induction_specialization T A)) =
      ideal_order_on_set (terminal_ideal T (tower_of_specialization hinv T (dimension_induction_specialization T A)))
        (order_at_least_locus ((tower_of_specialization hinv T (dimension_induction_specialization T A)).ideal
          (tower_of_specialization hinv T (dimension_induction_specialization T A)).length) T.mult) := rfl
  rw [hpi] at house_zero_2
  exact (order_on_set_eq_zero_iff (terminal_ideal T (tower_of_specialization hinv T (dimension_induction_specialization T A))) h_le_2249
    (order_at_least_locus ((tower_of_specialization hinv T (dimension_induction_specialization T A)).ideal
      (tower_of_specialization hinv T (dimension_induction_specialization T A)).length) T.mult)).mp house_zero_2

private theorem foldr_mul_of_fn_2 {X : Scheme.{u}} (m : ℕ)
    (g : Fin m → X.IdealSheafData) :
    (List.ofFn g).foldr (· * ·) ⊤ = ∏ i, g i := by
  induction m with
  | zero =>
      have h1 : List.ofFn g = [] := by simp
      rw [h1, List.foldr_nil, Fin.prod_univ_zero]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ p ih =>
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]

theorem specialization_tower_end (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u})
    {n : ℕ} {A B : scheme_parameter_type.{u}} (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B)
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) :
    BlowupSequence.IsBoundaryCompatibleGapBasis
      (tower_end_with_ideal T (tower_of_specialization hinv T (dimension_induction_specialization T A))
        ((tower_of_specialization hinv T (dimension_induction_specialization T A)).ideal (tower_of_specialization hinv T (dimension_induction_specialization T A)).length) T.mult) := by
  refine ⟨normalized_gap_basis_terminal hG hT (tower_of_specialization hinv T (dimension_induction_specialization T A)), ?_⟩
  intro x hx
  have hx' : x ∈ order_at_least_locus ((tower_of_specialization hinv T (dimension_induction_specialization T A)).ideal
      (tower_of_specialization hinv T (dimension_induction_specialization T A)).length) T.mult := hx
  have house_zero_2 := specialization_terminal_locus hG hinv hspec hT hdim x hx'
  obtain ⟨U, e, hxU, hU⟩ :=
    (terminal_ideal_transform_relation hG hT
      (tower_of_specialization hinv T (dimension_induction_specialization T A))).exists_local_boundary_product house_zero_2
  exact ⟨U, hxU, e, hU.trans (foldr_mul_of_fn_2 _ _).symm⟩

end Loop

end SchemeGeometry_7

end
