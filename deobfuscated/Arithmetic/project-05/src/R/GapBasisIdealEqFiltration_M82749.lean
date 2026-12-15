import Mathlib
import R.RestrictCoordinateIdeal_M86799
import R.EtaleCoordinateChart_M97060
import R.IdealSpanRestrict_M32175
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.RestrictLeOfOpenLe_M04820
import R.NonemptyOrderLocus_M10459
import R.IdealSheafMulMono_M23363
import R.StableUnderBaseChangedEndomorphism_M91027
import R.EventuallySiegelFamilyEstimate_M11996
import R.MapMaximalIdealLeOfRetraction_M17816
import R.IdealSpecializationAxioms_M37858
import R.ComapFiniteInfimum_M73015
import R.CubicSplittingHeightTransfer_M17238
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.IdealOrderLeMultOfSpecialization_M11070
import R.GapIdealCenterAdmissibility_M35643
import R.ProperCenterCondition_M47130
import R.SchemeIdealPrinciple_M07460
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeMorphisms

def scheme_center_condition : Prop :=
  ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.structure_morphism_to_spec = q → (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing

theorem smooth_base_change_resolution :
    scheme_center_condition.{u} ↔
      ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (Y : Scheme.{u})
        (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
        h ≫ T.structure_morphism_to_spec = q → (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing :=
  Iff.rfl

theorem IdealSpecializationAxioms.specialization_of_ideal_axioms (ci : IdealSpecializationAxioms.{u}) :
    scheme_center_condition.{u} :=
  ci.scheme_condition_of_normalized_gap

end SchemeMorphisms

namespace SchemeAlgebra

private theorem support_pow_subset_1 {X : Scheme.{u}} (I : X.IdealSheafData) (s : ℕ) :
    ((I ^ s).support : Set ↥X) ⊆ (I.support : Set ↥X) := by
  intro x hx
  simp only [SetLike.mem_coe] at hx ⊢
  rw [mem_support_iff_stalk_ne_top] at hx ⊢
  intro hI
  refine hx ?_
  rw [ideal_stalk_pow, hI, Ideal.top_pow]

private theorem prod_range_single_pow {X : Scheme.{u}} (A : ℕ → X.IdealSheafData) (n s : ℕ) :
    (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range (n + 1))).prod = A n ^ s := by
  have h1 : (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range n)).prod = 1 := by
    refine List.prod_eq_one ?_
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [if_neg (Nat.ne_of_lt hj), pow_zero]
  rw [List.range_succ, List.map_append, List.prod_append, h1, one_mul]
  simp

private theorem exists_filtration_power_bound (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m s : ℕ) (hm : 1 ≤ m) :
    ∃ J : X.IdealSheafData, I ≤ J ∧ J ^ s ≤ iterated_coefficient_ideal k p I m s := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨iterate_ideal_sheaf_1 k p n I, le_iterated_differential_ideal k p n I, ?_⟩
  have h0 : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0))
      = (n + 1 - n) * (if n = n then s else 0) := by
    refine Finset.sum_eq_single n (fun b _ hb => by simp [hb]) (fun h => ?_)
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h
  have hsum : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0)) = s := by
    rw [h0, if_pos rfl, Nat.add_sub_cancel_left, one_mul]
  have hc : s ≤ ∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0) := hsum.ge
  have h := weighted_product_bound_1 k p I (n + 1) s
    (fun j => if j = n then s else 0) hc
  rw [prod_range_single_pow] at h
  exact h

theorem gap_basis_ideal_eq_filtration (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] :
    gap_basis_ideal T wed_100 = SchemeGeometry_7.relative_ideal_filtration T.base T.structure_morphism_to_spec T.ideal T.mult :=
  rfl

theorem gap_basis_ideal_admissible (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    is_admissible_center (gap_basis_ideal T wed_100) := by
  have := wed_100.membership_eq
  obtain ⟨J, hIJ, blo_104⟩ :=
    exists_filtration_power_bound T.base T.structure_morphism_to_spec T.ideal T.mult (multiplicity_bound T.mult) wed_100.one_le_mult
  have hle : J ^ multiplicity_bound T.mult ≤ gap_basis_ideal T wed_100 := by
    rw [gap_basis_ideal_eq_filtration T wed_100, relative_filtration_eq_coefficient_ideal]
    exact blo_104
  have hnz := wed_100.sheaf_membership_identity
  rw [admissible_center_iff] at hnz ⊢
  intro C hC hsub
  refine hnz C hC ?_
  intro x hx
  have h1 := hsub hx
  have h2 := SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hle) h1
  have h3 := support_pow_subset_1 J (multiplicity_bound T.mult) h2
  exact SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hIJ) h3

theorem gap_basis_order_le (htf : SchemeResolutionPrinciples.{u}) (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) (x : ↥T.scheme) :
    ideal_order_at (gap_basis_ideal T wed_100) x ≤ ((boundary_length_1 T : ℕ) : ℕ∞) := by
  have := wed_100.membership_eq
  have := wed_100.charZero
  have := wed_100.smooth
  by_cases hemp : order_at_least_locus T.ideal T.mult = ∅
  · have htop : gap_basis_ideal T wed_100 = ⊤ := by
      rw [gap_basis_ideal_eq_filtration T wed_100]
      exact empty_order_locus_of_smooth T.base T.structure_morphism_to_spec T.ideal wed_100.one_le_mult hemp
    rw [htop, ideal_order_top_1]
    simp
  · have hmax : NonemptyOrderLocus T.ideal T.mult :=
      ⟨(order_bound_iff_1 T.ideal T.mult).2 h_loc_11950, Set.nonempty_iff_ne_empty.2 hemp⟩
    have hLE := htf.scheme_resolution_condition_holds.smooth_ideal_reduction T.base T.scheme T.structure_morphism_to_spec
      T.ideal T.mult wed_100.one_le_mult hmax (multiplicity_bound T.mult) (one_le_multiplicity_bound T.mult)
    rw [order_bound_iff_1] at hLE
    have h2 : gap_basis_ideal T wed_100 = iterated_coefficient_ideal T.base T.structure_morphism_to_spec T.ideal T.mult (multiplicity_bound T.mult) := by
      rw [gap_basis_ideal_eq_filtration T wed_100, relative_filtration_eq_coefficient_ideal]
    rw [h2]
    exact hLE x

theorem normalized_gap_basis_transform_2 (hpb : SchemeMorphisms.scheme_center_condition.{u})
    (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (hlo_168 : SchemeGeometry_1.AffineIdealCover T (finite_local_ideals_1 T wed_100) wed_100.membership_eq
      (gap_basis_ideal T wed_100) (boundary_length_1 T)) :
    (scheme_transform T wed_100).theta_value_entry_nonvanishing := by
  have hvt := SchemeGeometry_4.normalized_gap_basis_transform_1 T wed_100 (gap_basis_ideal_admissible T wed_100)
  have hqc := SchemeGeometry_4.quasi_compact_normalized_projection T wed_100 hlo_168
  rw [SchemeGeometry_4.normalized_projection_compatibility T wed_100]
  exact @hpb (SchemeGeometry_4.normalized_scheme_with_ideal_1 T wed_100) hvt (finite_local_ideals_1 T wed_100).lie_word_functional_of_graph_condition
    (normalized_scheme_projection T wed_100 ≫ T.structure_morphism_to_spec) (normalized_scheme_projection T wed_100) (SchemeAlgebra.smooth_normalized_projection T wed_100) hqc rfl

theorem normalized_gap_ideal_over_field (h_arg_4591 : SchemeMorphisms.scheme_center_condition.{u})
    (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (hlo_168 : SchemeGeometry_1.AffineIdealCover T (finite_local_ideals_1 T wed_100) wed_100.membership_eq
      (gap_basis_ideal T wed_100) (boundary_length_1 T)) :
    ideal_sheaf_over_field_condition (scheme_transform T wed_100).structure_morphism_to_spec (normalized_gap_ideal T wed_100) := by
  refine SchemeGeometry_7.field_condition_of_coordinate_stratum (normalized_gap_ideal T wed_100) ?_
  intro x
  obtain ⟨U, hxU, m, c, a, h_arg_950, hnone, hsome⟩ :=
    (SchemeFibers.transform_structure_morphism_1 T wed_100 hlo_168 x).exists_siegel_combination_matrix
  refine ⟨U, hxU, m, c, ?_⟩
  rcases ha : a 0 with _ | t
  · exact Or.inl (hnone 0 (by simp) ha)
  · exact Or.inr ⟨t, hsome 0 (by simp) t ha⟩

end SchemeAlgebra

namespace SchemeMorphisms

theorem proper_center_of_pullback (htf : SchemeResolutionPrinciples.{u}) (hdim : scheme_comparison_property.{u})
    (hpb : scheme_center_condition.{u}) : ProperCenterCondition.{u} := by
  refine
    { char_zero_pair_condition := ?_
      center_morphism_condition := ?_
      specialization_stage_spec := ?_
      normalized_gap_condition_4 := ?_
      scheme_over_field_condition_1 := ?_
      specialization_stage_condition := ?_
      ideal_order_le_mult_of_specialization := ?_
      transform_dim_le := ?_
      gap_basis_compatibility_2 := ?_
      transform_ideal_condition_1 := ?_
      transform_boundary_condition := ?_
      scheme_condition_13 := htf }
  · intro k _ _ P P₁ p _ _ _ π _ Z E int_109 hπ A A₁ μ hμ h_loc_7108 hsupp trace_bound_of_entry_bounds H hH
    exact SchemeGeometry_7.finite_type_pullback_condition k p π Z E int_109 hπ A A₁ μ hμ h_loc_7108
      hsupp trace_bound_of_entry_bounds H hH
  · intro X X₁ π Z hπ A A₁ μ trace_bound_of_entry_bounds hsupp
    exact SchemeGeometry_7.LocalIdealSheaf.transform_of_center_subset_order_locus π Z hπ A A₁ μ trace_bound_of_entry_bounds hsupp
  · intro T hT s i hi
    exact hdim T hT s i hi
  · intro T wed_100 h_loc_11950
    exact SchemeGeometry_4.gap_basis_ideal_cover T wed_100 (SchemeAlgebra.gap_basis_order_le htf T wed_100 h_loc_11950)
  · intro k _ P p _ Z H N h_arg_9364 h_loc_23664 h_loc_20193 h_mem_1333
    exact SchemeGeometry_7.boundary_resolution_restrict p Z H N h_loc_23664 h_loc_20193 h_mem_1333
  · intro T hT s i hi
    exact SchemeOverField.theta_value_entry_nonvanishing.hom_congruence_of_trace_nondegenerate scheme_ideal_principle hT s i hi
  · intro T hT h_loc_11950 s i hi x
    exact SchemeGeometry_7.ideal_order_le_mult_of_specialization T hT h_loc_11950 s i hi x
  · intro T wed_100
    exact SchemeGeometry_4.transform_dim_le T wed_100
  · intro T wed_100 h_arg_9887 hlo_168
    exact SchemeAlgebra.normalized_gap_basis_transform_2 hpb T wed_100 hlo_168
  · intro T wed_100 hlo_168 _
    exact SchemeFibers.normalized_gap_order_condition T wed_100 hlo_168
  · intro T wed_100 hlo_168
    exact SchemeFibers.normalized_gap_ideal_condition T wed_100 hlo_168
      (SchemeAlgebra.normalized_gap_ideal_over_field hpb T wed_100 hlo_168)

theorem proper_center_of_specialization_axioms (htf : SchemeResolutionPrinciples.{u}) (hdim : scheme_comparison_property.{u})
    (ci : IdealSpecializationAxioms.{u}) : ProperCenterCondition.{u} :=
  proper_center_of_pullback htf hdim (IdealSpecializationAxioms.specialization_of_ideal_axioms ci)

end SchemeMorphisms

end SchemeGeometry_7

end
