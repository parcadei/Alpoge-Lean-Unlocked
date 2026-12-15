import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.LaurentCoefficientBound_M09965
import R.ExistsAffineOpenSubset_M61815
import R.MemOrderAtLeastLocus_M29553
import R.SmoothPullbackDifferentialIdeal_M29073
import R.BlowupSequencePullbackCompatibility_M16510
import R.MemSupportComapOfMemSupport_M17658
import R.MatrixMeasureMulLe_M80962
import R.StableUnderBaseChangedEndomorphism_M91027
import R.MapMaximalIdealLeOfRetraction_M17816
import R.ResolutionStepOfSmooth_M49351
import R.IdealSpecializationAxioms_M37858
import R.IdealMulLeRight_M58810
import R.LePowOne_M58960
import R.BlowupSequenceProperty_M78482
import R.SchemeIdealPrinciple_M07460
import R.EventuallySiegelFamilyEstimate_M47355
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeResolution_1

theorem ideal_resolution_condition_holds : ideal_resolution_condition.{u} := ideal_sheaf_comparison_principle

theorem smooth_center_support_inclusion : ∀ (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData),
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
    ∀ J : X.IdealSheafData,
      (((Z.support : Set ↥X)) ⊆ ((J.support : Set ↥X))) → J ≤ Z :=
  blowup_sequence_property

theorem locally_noetherian_tower_obj : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (s : T.UltrafilterSpecialization) (i : ℕ),
    i ≤ s.length → AlgebraicGeometry.IsLocallyNoetherian (s.extend_by_product i) := by
  intro T hT s i hi
  have : AlgebraicGeometry.IsNoetherian (s.extend_by_product i) :=
    IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hT s i hi
  infer_instance

theorem smooth_over_base_of_normalized_gap : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
    ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
      [AlgebraicGeometry.LocallyOfFiniteType q],
    ideal_sheaf_order_condition T.base T.structure_morphism_to_spec T.ideal T.mult →
    ideal_sheaf_order_condition T.base q (T.ideal.comap h) T.mult := by
  intro T hT Y q f _ hq _ _ h_loc_19390
  subst hq
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hT.smooth
  refine order_condition_of_iterate_pow_le T.base (f ≫ T.structure_morphism_to_spec) ?_
  intro i hi
  rw [smooth_pullback_differential_ideal T.base T.structure_morphism_to_spec f i T.ideal,
    ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_pow]
  exact Scheme.IdealSheafData.comap_mono f (ideal_sheaf_order_condition.pow_le_span_bounded_monomials T.base T.structure_morphism_to_spec h_loc_19390 hi)

theorem scheme_transform_property : boundary_sequence_property.{u} := by
  intro k _ _ X X₁ p _ _ π Z E int_109 hπ _ _ _ A μ hμ hA A₁ hA₁
  have hct : A₁ = controlled_transform π Z A μ hπ hA :=
    eq_controlled_transform π Z A μ hπ hA A₁ hA₁
  have key := smooth_blowup_boundary k p π Z E int_109 hπ A μ hA
    (μ - 1) (Nat.sub_le μ 1)
  have hsub : μ - (μ - 1) = 1 := by omega
  rw [hsub, pow_one] at key
  simp only [ideal_transform_eq_iterate]
  rw [hct]
  exact key

theorem scheme_induction_step : ideal_resolution_property_1.{u} :=
  boundary_criterion_of_square_condition scheme_transform_property

theorem tower_maps_order_locus :
    ∀ (T : SchemeOverField.{u}) (s : T.UltrafilterSpecialization) (i : ℕ), i ≤ s.length → ∀ x : ↥(s.extend_by_product i),
      x ∈ order_at_least_locus (s.ideal i) T.mult →
      (s.structure_morphism_to_spec i).base x ∈ order_at_least_locus T.ideal T.mult := by
  intro T s i
  induction i with
  | zero =>
      intro _ x hx
      rw [s.eq_zero_of_pderiv_closed, order_locus_comap_iso] at hx
      rw [BlowupSequence_1.structure_morphism_zero]
      exact hx
  | succ n ih =>
      intro hn x hx
      have hn' : n < s.length := hn
      have h1 : (s.transition_map n).base x ∈ order_at_least_locus (s.ideal n) T.mult :=
        LocalIdealSheaf.transform_of_center_subset_order_locus (s.transition_map n) (s.center n)
          (s.transition_is_blowup n hn') (s.ideal n) (s.ideal (n + 1)) T.mult
          (s.boundary_index_lt_1 n hn') (s.invariant_boundary_lt_eq n hn') hx
      have h2 := ih (le_of_lt hn') _ h1
      rw [IdealBoundarySequence.transition_projection_apply]
      exact h2

theorem center_maps_to_order_at_least_locus : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (s : T.UltrafilterSpecialization) (i : ℕ),
    i < s.length → ∀ x : ↥(s.extend_by_product i),
      x ∈ (((s.center i).support : Set ↥(s.extend_by_product i))) →
      (s.structure_morphism_to_spec i).base x ∈ order_at_least_locus T.ideal T.mult := by
  intro T hT s i hi x hx
  exact tower_maps_order_locus T s i (le_of_lt hi) x (s.invariant_boundary_lt_eq i hi hx)

theorem blowup_sequence_pullback_compatibility : ∀ (X' X : Scheme.{u}) (φ : X' ⟶ X) (s' : BlowupSequence_1 X')
    (s : BlowupSequence_1 X), compatible_blowup_sequences φ s' s →
    (∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.extend_by_product i))).Nonempty) →
    (∀ i : ℕ, i < s.length → ∀ x ∈ (((s.center i).support : Set ↥(s.extend_by_product i))),
      (s.structure_morphism_to_spec i).base x ∈ Set.range φ.base) →
    scheme_data_compatible φ s' s := by
  intro X' X φ s' s hpb eva_108 h_mem_236
  exact hpb.blowup_sequence_pullback_compatibility (tower_center_support_condition_1 φ s eva_108 h_mem_236)

end SchemeResolution_1

end SchemeGeometry_7

end
