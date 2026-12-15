import Mathlib
import R.IsNoetherianOfIdealMorphism_M73586
import R.TransitionIsBlowup_M98547
import R.CompAppTopApply_M28711
import R.SmoothCompOfCenterCondition_M40120
import R.TransformBoundaryLength_M82921
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SupportComapIso_M53566
import R.SchemeIdealPrinciple_M07460
import R.EventuallySiegelFamilyEstimate_M47355
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem boundary_over_field_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (L : List Y.IdealSheafData)
    (h : ideal_sheaves_over_field q L) :
    ideal_sheaves_over_field (e.hom ≫ q) (L.map (fun D => D.comap e.hom)) := by
  rw [boundary_condition_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D', hD', rfl⟩ := hD
    exact SchemeResolution.ideal_over_field_iso q e D' (h.1 D' hD')
  · intro x
    obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := h.2 (e.hom.base x)
    refine ⟨(TopologicalSpace.Opens.map e.hom.base).obj U, hxU, m,
      EtaleCoordinateChart.eventually_siegel_family_estimate q e c, a, ?_, ?_, ?_⟩
    · intro i hi j hj t hti integral_polynomial_relation_holds
      exact hinj i (by simpa using hi) j (by simpa using hj) t hti integral_polynomial_relation_holds
    · intro i hi ha
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [restrict_comap_ideal, hnone i hi' ha, Scheme.IdealSheafData.comap_top]
    · intro i hi t ht
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [restrict_comap_ideal, hsome i hi' t ht, EtaleCoordinateChart.coordinate_stratum_comap_iso]

namespace IdealBoundarySequence

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem boundary_structure_map_zero (s : IdealBoundarySequence p I m E) :
    s.boundary_structure_morphism 0 = s.toBlowupSequence_1.isoZero.hom ≫ p := by
  rw [IdealBoundarySequence.boundary_structure_map_eq, IdealBoundarySequence.structure_morphism_zero]

theorem boundary_structure_succ (s : IdealBoundarySequence p I m E) (i : ℕ) :
    s.boundary_structure_morphism (i + 1) = s.toBlowupSequence_1.transition_map i ≫ s.boundary_structure_morphism i := by
  have h : s.toBlowupSequence_1.transition_map i ≫ s.toBlowupSequence_1.structure_morphism_to_spec i
      = s.toBlowupSequence_1.structure_morphism_to_spec (i + 1) := by
    rw [s.toBlowupSequence_1.transition_map_eq_descend i]
    exact s.toBlowupSequence_1.transition_comp_structure_morphism (Nat.le_succ i)
  rw [IdealBoundarySequence.boundary_structure_map_eq, IdealBoundarySequence.boundary_structure_map_eq, ← h, Category.assoc]

theorem is_noetherian_extend_by_product (h_arg_14398 : scheme_resolution_hypothesis.{u}) {T : SchemeOverField.{u}}
    (hT : T.theta_value_entry_nonvanishing) (s : T.UltrafilterSpecialization) (i : ℕ) (hi : i ≤ s.toBlowupSequence_1.length) :
    AlgebraicGeometry.IsNoetherian (s.toBlowupSequence_1.extend_by_product i) := by
  induction i with
  | zero =>
      have : AlgebraicGeometry.IsNoetherian T.scheme := hT.is_noetherian_of_ideal_morphism
      exact noetherian_of_iso s.toBlowupSequence_1.isoZero.symm
  | succ n ih =>
      have hn : n < s.toBlowupSequence_1.length := hi
      have : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence_1.extend_by_product n) := ih (le_of_lt hn)
      exact noetherian_of_ideal_morphism (s.toBlowupSequence_1.transition_is_blowup n hn)

end IdealBoundarySequence

private theorem boundary_over_field (h_loc_21380 : scheme_resolution_hypothesis.{u}) {T : SchemeOverField.{u}}
    (hT : T.theta_value_entry_nonvanishing) (s : T.UltrafilterSpecialization) :
    ∀ i : ℕ, i ≤ s.toBlowupSequence_1.length →
      AlgebraicGeometry.Smooth (s.boundary_structure_morphism i) ∧ ideal_sheaves_over_field (s.boundary_structure_morphism i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hT.smooth
      refine ⟨?_, ?_⟩
      · rw [IdealBoundarySequence.boundary_structure_map_zero]
        infer_instance
      · rw [IdealBoundarySequence.boundary_structure_map_zero, s.boundary_zero]
        exact boundary_over_field_iso T.structure_morphism_to_spec s.toBlowupSequence_1.isoZero T.boundary hT.scheme_compatibility
  | succ n ih =>
      intro hn
      have hn' : n < s.toBlowupSequence_1.length := hn
      obtain ⟨eval2_smul_of_is_homogeneous, h_loc_23664⟩ := ih (le_of_lt hn')
      have : AlgebraicGeometry.Smooth (s.boundary_structure_morphism n) := eval2_smul_of_is_homogeneous
      have : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence_1.extend_by_product (n + 1)) :=
        IdealBoundarySequence.is_noetherian_extend_by_product h_loc_21380 hT s (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(s.toBlowupSequence_1.extend_by_product (n + 1)) := inferInstance
      have hπ := s.toBlowupSequence_1.transition_is_blowup n hn'
      have h_loc_11651 : boundary_resolution_condition (s.boundary_structure_morphism n) (s.toBlowupSequence_1.center n) (s.boundary n) := by
        rw [IdealBoundarySequence.boundary_structure_map_eq]
        exact s.boundary_open_subscheme_property n hn'
      refine ⟨?_, ?_⟩
      · rw [IdealBoundarySequence.boundary_structure_succ]
        exact smooth_comp_of_center_condition h_loc_11651 hπ
      · rw [IdealBoundarySequence.boundary_structure_succ, s.local_index_lt n hn']
        exact boundary_resolution_blowup_step (s.boundary_structure_morphism n) (s.toBlowupSequence_1.transition_map n)
          (s.toBlowupSequence_1.center n) (s.boundary n) hπ h_loc_23664 h_loc_11651

namespace IdealBoundarySequence

theorem smooth_boundary_morphism (h_loc_21380 : scheme_resolution_hypothesis.{u}) {T : SchemeOverField.{u}}
    (hT : T.theta_value_entry_nonvanishing) (s : T.UltrafilterSpecialization) (i : ℕ) (hi : i ≤ s.toBlowupSequence_1.length) :
    AlgebraicGeometry.Smooth (s.boundary_structure_morphism i) :=
  (boundary_over_field h_loc_21380 hT s i hi).1

theorem boundary_over_field_at_stage (h_loc_21380 : scheme_resolution_hypothesis.{u}) {T : SchemeOverField.{u}}
    (hT : T.theta_value_entry_nonvanishing) (s : T.UltrafilterSpecialization) (i : ℕ) (hi : i ≤ s.toBlowupSequence_1.length) :
    ideal_sheaves_over_field (s.boundary_structure_morphism i) (s.boundary i) :=
  (boundary_over_field h_loc_21380 hT s i hi).2

theorem boundary_sequence_stage_structure (h_loc_21380 : scheme_resolution_hypothesis.{u}) {T : SchemeOverField.{u}}
    (hT : T.theta_value_entry_nonvanishing) (s : T.UltrafilterSpecialization) (i : ℕ) (hi : i ≤ s.toBlowupSequence_1.length) :
    AlgebraicGeometry.Smooth (s.toBlowupSequence_1.structure_morphism_to_spec i ≫ T.structure_morphism_to_spec) := by
  rw [← IdealBoundarySequence.boundary_structure_map_eq]
  exact smooth_boundary_morphism h_loc_21380 hT s i hi

theorem stage_boundary_condition (h_loc_21380 : scheme_resolution_hypothesis.{u})
    {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing) (s : T.UltrafilterSpecialization) (i : ℕ)
    (hi : i ≤ s.toBlowupSequence_1.length) :
    ideal_sheaves_over_field (s.toBlowupSequence_1.structure_morphism_to_spec i ≫ T.structure_morphism_to_spec) (s.boundary i) := by
  rw [← IdealBoundarySequence.boundary_structure_map_eq]
  exact boundary_over_field_at_stage h_loc_21380 hT s i hi

end IdealBoundarySequence

def scheme_comparison_property : Prop :=
  ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → ∀ (s : T.UltrafilterSpecialization) (i : ℕ), i ≤ s.toBlowupSequence_1.length →
    scheme_complexity (s.toBlowupSequence_1.extend_by_product i) ≤ T.dim

namespace SchemeOverField

def hom_congruence_of_trace_nondegenerate (T : SchemeOverField.{u}) (s : T.UltrafilterSpecialization) (i : ℕ) : SchemeOverField.{u} where
  base := T.base
  instField := T.instField
  scheme := s.toBlowupSequence_1.extend_by_product i
  structure_morphism_to_spec := s.boundary_structure_morphism i
  ideal := s.ideal i
  mult := T.mult
  boundary := s.boundary i

@[simp]
theorem stage_base (T : SchemeOverField.{u}) (s : T.UltrafilterSpecialization) (i : ℕ) :
    (T.hom_congruence_of_trace_nondegenerate s i).base = T.base := rfl

@[simp]
theorem stage_scheme_3 (T : SchemeOverField.{u}) (s : T.UltrafilterSpecialization) (i : ℕ) :
    (T.hom_congruence_of_trace_nondegenerate s i).scheme = s.toBlowupSequence_1.extend_by_product i := rfl

@[simp]
theorem stage_structure_morphism_2 (T : SchemeOverField.{u}) (s : T.UltrafilterSpecialization) (i : ℕ) :
    (T.hom_congruence_of_trace_nondegenerate s i).structure_morphism_to_spec = s.boundary_structure_morphism i := rfl

@[simp]
theorem stage_ideal (T : SchemeOverField.{u}) (s : T.UltrafilterSpecialization) (i : ℕ) :
    (T.hom_congruence_of_trace_nondegenerate s i).ideal = s.ideal i := rfl

@[simp]
theorem stage_multiplicity (T : SchemeOverField.{u}) (s : T.UltrafilterSpecialization) (i : ℕ) :
    (T.hom_congruence_of_trace_nondegenerate s i).mult = T.mult := rfl

@[simp]
theorem stage_boundary_1 (T : SchemeOverField.{u}) (s : T.UltrafilterSpecialization) (i : ℕ) :
    (T.hom_congruence_of_trace_nondegenerate s i).boundary = s.boundary i := rfl

@[simp]
theorem stage_dim_eq_scheme_complexity (T : SchemeOverField.{u}) (s : T.UltrafilterSpecialization) (i : ℕ) :
    (T.hom_congruence_of_trace_nondegenerate s i).dim = scheme_complexity (s.toBlowupSequence_1.extend_by_product i) := rfl

theorem theta_value_entry_nonvanishing.hom_congruence_of_trace_nondegenerate (h_loc_21380 : scheme_resolution_hypothesis.{u}) {T : SchemeOverField.{u}}
    (hT : T.theta_value_entry_nonvanishing) (s : T.UltrafilterSpecialization) (i : ℕ) (hi : i ≤ s.toBlowupSequence_1.length) :
    (T.hom_congruence_of_trace_nondegenerate s i).theta_value_entry_nonvanishing := by
  obtain ⟨eval2_smul_of_is_homogeneous, h_loc_23664⟩ := boundary_over_field h_loc_21380 hT s i hi
  have : AlgebraicGeometry.Smooth (s.boundary_structure_morphism i) := eval2_smul_of_is_homogeneous
  have : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence_1.extend_by_product i) :=
    IdealBoundarySequence.is_noetherian_extend_by_product h_loc_21380 hT s i hi
  have : TopologicalSpace.NoetherianSpace ↥(s.toBlowupSequence_1.extend_by_product i) := inferInstance
  refine
    { charZero := hT.charZero
      membership_eq := ?_
      sheaf_membership_identity := IdealBoundarySequence.admissible_center_tower_invariant h_loc_21380 hT s i hi
      one_le_mult := hT.one_le_mult
      quasi_compact := ?_
      smooth := eval2_smul_of_is_homogeneous
      scheme_compatibility := h_loc_23664 }
  · show AlgebraicGeometry.LocallyOfFiniteType (s.boundary_structure_morphism i)
    infer_instance
  · show AlgebraicGeometry.QuasiCompact (s.boundary_structure_morphism i)
    exact ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

theorem stage_dim_le_initial_dim (hdim : scheme_comparison_property.{u}) {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    (s : T.UltrafilterSpecialization) (i : ℕ) (hi : i ≤ s.toBlowupSequence_1.length) :
    (T.hom_congruence_of_trace_nondegenerate s i).dim ≤ T.dim :=
  hdim T hT s i hi

end SchemeOverField

end SchemeGeometry_7

end
