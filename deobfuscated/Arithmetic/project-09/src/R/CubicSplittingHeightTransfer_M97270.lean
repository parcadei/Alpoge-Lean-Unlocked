import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafPullbackEqComap_M66304
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.PlaneInterpolationBound_M40628
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.CubicSplittingHeightTransfer_M17238
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.CartesianSchemeTowerMap_M00782
import R.SmoothPushforward_M01475
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

theorem empty_order_locus_of_comap {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.Surjective f] (J : B.IdealSheafData) (μ : ℕ)
    (h : order_at_least_locus (J.comap f) μ = ∅) : order_at_least_locus J μ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, rfl⟩ := f.surjective x
  have hmem : y ∈ order_at_least_locus (J.comap f) μ := by
    rw [mem_order_at_least_locus]
    exact le_trans ((mem_order_at_least_locus J μ (f.base y)).mp hx)
      (order_le_comap_order f J y)
  rw [h] at hmem
  simp at hmem

theorem ne_top_of_comap_ne_top {A B : Scheme.{u}} (f : A ⟶ B) (J : B.IdealSheafData)
    (h : J.comap f ≠ ⊤) : J ≠ ⊤ := by
  intro blo_104
  apply h
  subst blo_104
  simp

namespace SchemeConstructions_1

theorem CubicSplittingHeightData.cubic_splitting_height_transfer {P : ℕ → Prop} {T : SchemeOverField.{u}} (h : CubicSplittingHeightData P T)
    {hinv : IdealSheafLocusInvariance.{u}} {A : ℕ → scheme_parameter_type.{u}} {B : scheme_parameter_type.{u}}
    (hd : SchemeInductionRules hinv P A B) : CubicSplittingHeightData P (SchemeGeometry_1.cubic_splitting_height_transfer T) := by
  refine ⟨?_, ?_, ?_, hd.transform_normalized_gap_basis T h.valid⟩
  · have hdim := h.dimension_condition
    rwa [← SchemeGeometry_1.normalize_boundary_dim T] at hdim
  · intro x
    exact h.smooth_ideal_reduction x
  · exact h.order_locus_nonempty

section

variable (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (A : ℕ → scheme_parameter_type.{u})
  (B : scheme_parameter_type.{u})

theorem gap_basis_boundary_conditions (hd : SchemeInductionRules hinv P A B) (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T)
    (d : SchemeTowerOver T.scheme) :
    (d.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary ↔
      d.SchemeTowerIdealConditions T.structure_morphism_to_spec (SchemeAlgebra.gap_basis_ideal T h.valid)
        (SchemeAlgebra.boundary_length_1 T) T.boundary) ∧
    (d.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary →
      ∀ i ≤ d.length,
        order_at_least_locus (d.ideal_transform_tower (SchemeAlgebra.gap_basis_ideal T h.valid)
            (SchemeAlgebra.boundary_length_1 T) i) (SchemeAlgebra.boundary_length_1 T) =
          order_at_least_locus (d.ideal_transform_tower T.ideal T.mult i) T.mult) := by
  have := h.valid.charZero
  have := h.valid.smooth
  have := h.valid.membership_eq
  have h2 := hd.scheme_condition_13
  unfold center_extension_condition at h2
  have key := h2 T.base T.scheme T.structure_morphism_to_spec T.ideal T.mult h.valid.one_le_mult
    ⟨(order_bound_iff_1 T.ideal T.mult).mpr h.smooth_ideal_reduction, h.order_locus_nonempty⟩ T.boundary d
  exact ⟨key.1, key.2.1⟩

theorem exists_compatible_scheme_tower (h_loc_6437 : ProperCenterCondition hinv P A)
    (hd : SchemeInductionRules hinv P A B) (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T) :
    ∃ (d : SchemeTowerOver T.scheme)
      (hm : d.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary),
      scheme_data_compatible
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer hd).valid)
          (SchemeAlgebra.transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer hd).valid hinv
            (specialization_by_dimension A (SchemeGeometry_1.cubic_splitting_height_transfer T))).toSchemeTowerOver.blowup_sequence_of_tower_with_centers
          d.blowup_sequence_of_tower_with_centers ∧
        combine_ideal_sheaf_loci hinv A T =
          (d.ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary hm).boundary_tower_of_maximal := by
  obtain ⟨d0, h_ne_zero_1272⟩ := h_loc_6437.submodule_descent (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer hd)
  obtain ⟨d, hdesc⟩ :
      ∃ e : SchemeTowerOver (SchemeGeometry_1.cubic_splitting_height_transfer T).scheme,
        SchemeGeometry_1.ten_variable_degree_induction (SchemeGeometry_1.cubic_splitting_height_transfer T)
            (SchemeAlgebra.scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer hd).valid)
            (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer hd).valid)
            (SchemeAlgebra.transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer hd).valid hinv
              (specialization_by_dimension A (SchemeGeometry_1.cubic_splitting_height_transfer T))) = some e :=
    SchemeAlgebra.exists_induced_tower _ _ ⟨d0, h_ne_zero_1272⟩
  have hpb : scheme_data_compatible
      (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer hd).valid)
      (SchemeAlgebra.transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer hd).valid hinv
        (specialization_by_dimension A (SchemeGeometry_1.cubic_splitting_height_transfer T))).toSchemeTowerOver.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers :=
    SchemeAlgebra.induced_tower_compatible _ _ hdesc
  have hm0 : d.SchemeTowerIdealConditions (SchemeGeometry_1.cubic_splitting_height_transfer T).structure_morphism_to_spec
      (SchemeAlgebra.gap_basis_ideal (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer hd).valid)
      (SchemeAlgebra.boundary_length_1 (SchemeGeometry_1.cubic_splitting_height_transfer T))
      (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary :=
    hd.ideal_sheaf_tower_spec (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer hd) d hpb
  have hm1 : d.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary :=
    ((gap_basis_boundary_conditions hinv P A B hd (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer hd) d).1).mpr hm0
  have hm : d.SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary :=
    hd.normalized_gap_condition_3 T h.valid d T.ideal T.mult hm1
  refine ⟨d, hm, hpb, ?_⟩
  exact SchemeAlgebra.normalized_tower_reduction hinv T (specialization_by_dimension A T) h.valid
    h.order_locus_ne_empty (h.cubic_splitting_height_transfer hd).valid d hdesc hm

theorem combined_length_zero (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) (h_arg_1931 : P T.dim)
    (h_arg_9887 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (hemp : order_at_least_locus T.ideal T.mult = ∅) :
    (combine_ideal_sheaf_loci hinv A T).length = 0 := by
  have h1 : SchemeGeometry_1.recursive_specialization hinv T (specialization_by_dimension A T) = SchemeGeometry_1.terminal_specialization T :=
    SchemeGeometry_1.recursive_specialization_of_empty hinv T (specialization_by_dimension A T) wed_100 hemp
  rw [specialization_by_dimension_eq, h1, SchemeAlgebra.empty_sequence_length]

theorem combined_tower_step (h_loc_6437 : ProperCenterCondition hinv P A) (hd : SchemeInductionRules hinv P A B)
    (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) (hdim : P T.dim)
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (i : ℕ) (hi : i < (combine_ideal_sheaf_loci hinv A T).length) :
    (↑((combine_ideal_sheaf_loci hinv A T).center i).support :
      Set ↥((combine_ideal_sheaf_loci hinv A T).extend_by_product i)).Nonempty := by
  by_cases hemp : order_at_least_locus T.ideal T.mult = ∅
  · exfalso
    have hb : combine_ideal_sheaf_loci hinv A T = SchemeGeometry_1.terminal_specialization T :=
      SchemeGeometry_1.recursive_specialization_of_empty hinv T (specialization_by_dimension A T) wed_100 hemp
    rw [hb, SchemeAlgebra.empty_sequence_length] at hi
    exact Nat.not_lt_zero i hi
  · have h : CubicSplittingHeightData P T := ⟨hdim, h_loc_11950, Set.nonempty_iff_ne_empty.mpr hemp, wed_100⟩
    obtain ⟨d, hm, hpb, heq⟩ := exists_compatible_scheme_tower hinv P A B h_loc_6437 hd T h
    have h_loc_9484 : ∀ j : ℕ,
        j < (SchemeAlgebra.transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer hd).valid hinv
              (specialization_by_dimension A (SchemeGeometry_1.cubic_splitting_height_transfer T))).toSchemeTowerOver.blowup_sequence_of_tower_with_centers.length →
        (SchemeAlgebra.transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer hd).valid hinv
              (specialization_by_dimension A (SchemeGeometry_1.cubic_splitting_height_transfer T))).toSchemeTowerOver.blowup_sequence_of_tower_with_centers.center j ≠ ⊤ := by
      intro j hj
      rw [SchemeTowerOver.scheme_tower_of_centers_length] at hj
      exact h_loc_6437.finite_type_scheme_reduction (SchemeGeometry_1.cubic_splitting_height_transfer T) (h.cubic_splitting_height_transfer hd) j hj
    have h_loc_7264 := hpb.center_ne_top_of_compatible h_loc_9484
    rw [heq] at hi ⊢
    rw [SchemeTowerOver.associated_tower_eq] at hi ⊢
    exact (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mpr (h_loc_7264 i hi)

private theorem locus_descent_of_surjective {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    (exists_chain_preimage : AlgebraicGeometry.Flat g) (hsurj : AlgebraicGeometry.Surjective g)
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : SchemeTowerOver X}
    (t : IdealSheafTowerWithProjections q (I.comap g) m (List.map (fun Z => Z.comap g) E))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (height_ratio_le : ∀ i < d.length, ∃ block_fractional_action,
      pullback_ideal_sheaf (d.map i) (d.center i) ^ m * block_fractional_action = (d.ideal_transform_tower I m i).comap (d.map i))
    (hres : order_at_least_locus (t.ideal t.length) m = ∅) :
    order_at_least_locus (d.ideal_transform_tower I m d.length) m = ∅ := by
  have := exists_chain_preimage
  have := hsurj
  have : AlgebraicGeometry.Surjective (t.tower_component_map D t.length le_rfl) :=
    IdealSheafTowerWithProjections.surjective_stage_of_tower t D t.length le_rfl
  have local_valuation_transfer_of_variable_family : t.ideal t.length
      = (d.ideal_transform_tower I m t.length).comap (t.tower_component_map D t.length le_rfl) :=
    IdealSheafTowerWithProjections.exists_transform_factor t D height_ratio_le t.length le_rfl
  have hlen : t.length = d.length := IdealSheafTowerWithProjections.cartesian_tower_length_eq t D
  have h0 : order_at_least_locus ((d.ideal_transform_tower I m t.length).comap (t.tower_component_map D t.length le_rfl)) m = ∅ := by
    rw [← local_valuation_transfer_of_variable_family]
    exact hres
  have h1 := empty_order_locus_of_comap (t.tower_component_map D t.length le_rfl)
    (d.ideal_transform_tower I m t.length) m h0
  rwa [hlen] at h1

theorem combined_tower_condition (h_loc_6437 : ProperCenterCondition hinv P A) (hd : SchemeInductionRules hinv P A B)
    (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) (hdim : P T.dim)
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) :
    (combine_ideal_sheaf_loci hinv A T).boundary_sequence_admissible_1 := by
  rw [IdealBoundarySequence.terminal_iff_order_locus_empty, IdealBoundarySequence.terminal_ideal_eq]
  by_cases hemp : order_at_least_locus T.ideal T.mult = ∅
  · have h1 : SchemeGeometry_1.recursive_specialization hinv T (specialization_by_dimension A T) = SchemeGeometry_1.terminal_specialization T :=
      SchemeGeometry_1.recursive_specialization_of_empty hinv T (specialization_by_dimension A T) wed_100 hemp
    rw [specialization_by_dimension_eq, h1, SchemeAlgebra.empty_sequence_length, IdealBoundarySequence.eq_zero_of_pderiv_closed,
      hinv.order_at_least_locus_comap_smooth, hemp, Set.preimage_empty]
  · have h : CubicSplittingHeightData P T := ⟨hdim, h_loc_11950, Set.nonempty_iff_ne_empty.mpr hemp, wed_100⟩
    have h' : CubicSplittingHeightData P (SchemeGeometry_1.cubic_splitting_height_transfer T) := h.cubic_splitting_height_transfer hd
    obtain ⟨d, hm, hpb, heq⟩ := exists_compatible_scheme_tower hinv P A B h_loc_6437 hd T h
    rw [heq]
    simp only [IdealSheafTowerWithProjections.boundary_tower_ideal_eq, IdealSheafTowerWithProjections.induced_tower_length,
      SchemeTowerOver.tower_ideal_eq_transform, SchemeTowerOver.ideal_tower_of_centers_length]
    have hm0 : d.SchemeTowerIdealConditions (SchemeGeometry_1.cubic_splitting_height_transfer T).structure_morphism_to_spec
        (SchemeAlgebra.gap_basis_ideal (SchemeGeometry_1.cubic_splitting_height_transfer T) h'.valid)
        (SchemeAlgebra.boundary_length_1 (SchemeGeometry_1.cubic_splitting_height_transfer T))
        (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary :=
      hd.ideal_sheaf_tower_spec (SchemeGeometry_1.cubic_splitting_height_transfer T) h' d hpb
    have htc := (gap_basis_boundary_conditions hinv P A B hd (SchemeGeometry_1.cubic_splitting_height_transfer T) h' d).2
      ((gap_basis_boundary_conditions hinv P A B hd (SchemeGeometry_1.cubic_splitting_height_transfer T) h' d).1.mpr hm0) d.length le_rfl
    have D : CartesianSchemeTowerMap (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h'.valid)
        (SchemeAlgebra.transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) h'.valid hinv
          (specialization_by_dimension A (SchemeGeometry_1.cubic_splitting_height_transfer T))).boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers := by
      rw [IdealSheafTowerWithProjections.maximal_boundary_tower]
      exact hpb.tower_map_condition
    have key : order_at_least_locus (d.ideal_transform_tower
        (SchemeAlgebra.gap_basis_ideal (SchemeGeometry_1.cubic_splitting_height_transfer T) h'.valid)
        (SchemeAlgebra.boundary_length_1 (SchemeGeometry_1.cubic_splitting_height_transfer T)) d.length)
        (SchemeAlgebra.boundary_length_1 (SchemeGeometry_1.cubic_splitting_height_transfer T)) = ∅ :=
      locus_descent_of_surjective (hd.structure_map_flat (SchemeGeometry_1.cubic_splitting_height_transfer T) h')
        (hd.surjective_of_finite_local_ideals (SchemeGeometry_1.cubic_splitting_height_transfer T) h')
        (I := SchemeAlgebra.gap_basis_ideal (SchemeGeometry_1.cubic_splitting_height_transfer T) h'.valid)
        (m := SchemeAlgebra.boundary_length_1 (SchemeGeometry_1.cubic_splitting_height_transfer T))
        (E := (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary) (d := d)
        (SchemeAlgebra.transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) h'.valid hinv
          (specialization_by_dimension A (SchemeGeometry_1.cubic_splitting_height_transfer T)))
        D hm0.exists_pow_eq_point (h_loc_6437.smooth_scheme_of_char_zero (SchemeGeometry_1.cubic_splitting_height_transfer T) h')
    exact htc.symm.trans key

theorem combined_loci_stage_point (hd : SchemeInductionRules hinv P A B) (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (h_arg_1931 : P T.dim) (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (i : ℕ) (hi : i ≤ (combine_ideal_sheaf_loci hinv A T).length)
    (x : ↥((combine_ideal_sheaf_loci hinv A T).extend_by_product i)) :
    ideal_order_at ((combine_ideal_sheaf_loci hinv A T).ideal i) x ≤ (T.mult : ℕ∞) :=
  hd.order_le T wed_100 h_loc_11950 (combine_ideal_sheaf_loci hinv A T) i hi x

end

end SchemeConstructions_1

end SchemeGeometry_7
