import Mathlib
import R.SchemeResolutionProperty_M25534
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.MatrixMeasureMulLe_M80962
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.OrderLocusSubsetOfPowLe_M14553
import R.ExistsPointOfPrimeIdeal_M67829
import R.BoundaryResolutionData_M68970
import R.ResolutionStepOfSmooth_M77064
import R.IdealSheafImageEqKer_M03029
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.EventuallySiegelFamilyEstimate_M47355
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeTowerOver

theorem SchemeTowerIdealConditions.eventually_siegel_family_estimate {k : Type u} [Field k] {X : Scheme.{u}}
    {d : SchemeTowerOver X} {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ}
    {I I' : X.IdealSheafData} {E E' : List X.IdealSheafData}
    (hI : I.comap d.isoZero.hom = I'.comap d.isoZero.hom)
    (hE : List.map (fun D => D.comap d.isoZero.hom) E =
      List.map (fun D => D.comap d.isoZero.hom) E')
    (h : d.SchemeTowerIdealConditions p I m E) : d.SchemeTowerIdealConditions p I' m E' := by
  have hIc : ∀ t : ℕ, d.ideal_transform_tower I m t = d.ideal_transform_tower I' m t := fun t =>
    d.ideal_transform_tower_congr I I' (by rw [d.proj_zero_1]; exact hI) m t
  have hlo_107 : ∀ t : ℕ, d.transform_ideal_list_2 E t = d.transform_ideal_list_2 E' t := fun t =>
    d.tower_transform_list_congr E E' (by simp only [d.proj_zero_1]; exact hE) t
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [← hIc i]
    exact h.exists_pow_eq_point i hi
  · intro i hi
    rw [← hIc i]
    exact h.invariant_boundary_lt_eq i hi
  · exact h.smooth_boundary_strata
  · intro i hi
    rw [← hlo_107 i]
    exact h.boundary_open_subscheme_property i hi

end SchemeTowerOver

namespace SchemeGeometry

theorem resolve_boundary_component (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (h_loc_19390 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing) (hlift : boundary_resolution_condition_2.{u})
    (h_loc_16118 : ideal_sheaves_over_field T.structure_morphism_to_spec E₀) (h_le_5530 : j < E₀.length)
    (h_loc_13102 : E₀[j] = T.boundary[j])
    (h_loc_22376 : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j)
    (t : ℕ) (ht : t ≤ s.length) :
    BoundaryResolutionData hres hno T j hj I₀ E₀ s hpr t := by
  induction t with
  | zero => exact smooth_boundary_index_condition hres hno T j hj I₀ E₀ s hpr h_loc_16118 h_le_5530 h_loc_13102 h_loc_22376
  | succ n ih =>
      exact BoundaryResolutionData.resolution_step_of_smooth (ih (Nat.le_of_succ_le ht)) h_loc_19390 hm hV hlift (Nat.lt_of_succ_le ht)

theorem smooth_boundary_stage_property (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (h_loc_19390 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing) (hlift : boundary_resolution_condition_2.{u})
    (h_loc_16118 : ideal_sheaves_over_field T.structure_morphism_to_spec E₀) (h_le_5530 : j < E₀.length)
    (h_loc_13102 : E₀[j] = T.boundary[j])
    (h_loc_22376 : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j) :
    (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).SchemeTowerIdealConditions T.structure_morphism_to_spec I₀ T.mult E₀ := by
  have hlen : (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).length = s.length :=
    replace_boundary_sequence_1 hres hno T j hj I₀ E₀ s hpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    exact (resolve_boundary_component hres hno T j hj I₀ E₀ s hpr h_loc_19390 hm hV hlift h_loc_16118 h_le_5530 h_loc_13102 h_loc_22376
      (i + 1) hi).boundary_resolution_of_smooth i (Nat.lt_succ_self i)
  · intro i hi
    rw [hlen] at hi
    exact (resolve_boundary_component hres hno T j hj I₀ E₀ s hpr h_loc_19390 hm hV hlift h_loc_16118 h_le_5530 h_loc_13102 h_loc_22376
      i (le_of_lt hi)).boundary_resolution_compatibility h_loc_19390 hm hV hi
  · intro i hi
    rw [hlen] at hi
    exact replace_boundary_tower_compatibility_2 hres hno T j hj I₀ E₀ s hpr i hi
  · intro i hi
    rw [hlen] at hi
    exact (resolve_boundary_component hres hno T j hj I₀ E₀ s hpr h_loc_19390 hm hV hlift h_loc_16118 h_le_5530 h_loc_13102 h_loc_22376
      i (le_of_lt hi)).boundary_component_resolution hlift hi

theorem smooth_boundary_stage_comparison (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (h_loc_19390 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (replace_boundary_data T j hj I₀ E₀).theta_value_entry_nonvanishing) (hlift : boundary_resolution_condition_2.{u})
    (h_loc_16118 : ideal_sheaves_over_field T.structure_morphism_to_spec E₀) (h_le_5530 : j < E₀.length)
    (h_loc_13102 : E₀[j] = T.boundary[j])
    (h_loc_22376 : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j)
    (t : ℕ) (ht : t ≤ s.length) :
    ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t).comap
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  (resolve_boundary_component hres hno T j hj I₀ E₀ s hpr h_loc_19390 hm hV hlift h_loc_16118 h_le_5530 h_loc_13102 h_loc_22376
    t ht).boundary_resolution_stage ht

private theorem distinguished_ideal_eq (T : SchemeOverField.{u}) :
    distinguished_ideal T = T.ideal :=
  Scheme.IdealSheafData.comap_id T.ideal

theorem marked_ideal_order_bound
    (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (hlift : boundary_resolution_condition_2.{u})
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) [AlgebraicGeometry.IsNoetherian T.scheme]
    (h_arg_9887 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (h_loc_19390 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec],
      ideal_sheaf_order_condition T.base T.structure_morphism_to_spec T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (h_arg_13124 : boundary_ideal_sheaf T j hj = ⊤)
    (h_arg_5015 : (boundary_stage_1 T j hj).theta_value_entry_nonvanishing)
    (s : (boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary := by
  have := hV.charZero
  have := hV.membership_eq
  have := hV.smooth
  have h_loc_8609 : boundary_ideals T = T.boundary := boundary_ideals_eq T
  have h_loc_13933 : distinguished_ideal T = T.ideal := distinguished_ideal_eq T
  have h_le_5530 : j < (boundary_ideals T).length := by rw [h_loc_8609]; exact hj
  have h_loc_16118 : ideal_sheaves_over_field T.structure_morphism_to_spec (boundary_ideals T) := by rw [h_loc_8609]; exact hV.scheme_compatibility
  have h_loc_10499 : ∀ h : j < (boundary_ideals T).length,
      (boundary_ideals T)[j]'h = T.boundary[j] := by
    rw [h_loc_8609]
    intro _
    rfl
  have h_loc_842 : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  have h_loc_22376 : List.take (T.boundary.length - 1) ((boundary_ideals T).eraseIdx j)
      = (boundary_ideals T).eraseIdx j := by
    rw [h_loc_8609, ← h_loc_842, List.take_length]
  have h_loc_4733 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec (distinguished_ideal T) T.mult := by
    rw [h_loc_13933]; exact h_loc_19390
  have main := smooth_boundary_stage_property hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr
    h_loc_4733 hV.one_le_mult h_arg_5015 hlift h_loc_16118 h_le_5530 (h_loc_10499 h_le_5530) h_loc_22376
  exact SchemeTowerOver.SchemeTowerIdealConditions.eventually_siegel_family_estimate (by simp only [h_loc_13933]) (by simp only [h_loc_8609]) main

theorem normalized_ideal_order_bound
    (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (hlift : boundary_resolution_condition_2.{u})
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) [AlgebraicGeometry.IsNoetherian T.scheme]
    (h_arg_9887 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (h_loc_19390 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec],
      ideal_sheaf_order_condition T.base T.structure_morphism_to_spec T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (h_arg_13124 : boundary_ideal_sheaf T j hj = ⊤)
    (h_arg_5015 : (boundary_stage_1 T j hj).theta_value_entry_nonvanishing)
    (s : (boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (t : ℕ) (ht : t ≤ s.length) :
    ((resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).ideal_transform_tower
        T.ideal T.mult t).comap
      (boundary_resolution_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr t) = s.ideal t := by
  have := hV.charZero
  have := hV.membership_eq
  have := hV.smooth
  have h_loc_8609 : boundary_ideals T = T.boundary := boundary_ideals_eq T
  have h_loc_13933 : distinguished_ideal T = T.ideal := distinguished_ideal_eq T
  have h_le_5530 : j < (boundary_ideals T).length := by rw [h_loc_8609]; exact hj
  have h_loc_16118 : ideal_sheaves_over_field T.structure_morphism_to_spec (boundary_ideals T) := by rw [h_loc_8609]; exact hV.scheme_compatibility
  have h_loc_10499 : ∀ h : j < (boundary_ideals T).length,
      (boundary_ideals T)[j]'h = T.boundary[j] := by
    rw [h_loc_8609]
    intro _
    rfl
  have h_loc_842 : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  have h_loc_22376 : List.take (T.boundary.length - 1) ((boundary_ideals T).eraseIdx j)
      = (boundary_ideals T).eraseIdx j := by
    rw [h_loc_8609, ← h_loc_842, List.take_length]
  have h_loc_4733 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec (distinguished_ideal T) T.mult := by
    rw [h_loc_13933]; exact h_loc_19390
  have main := smooth_boundary_stage_comparison hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr
    h_loc_4733 hV.one_le_mult h_arg_5015 hlift h_loc_16118 h_le_5530 (h_loc_10499 h_le_5530) h_loc_22376 t ht
  have hc := SchemeTowerOver.ideal_transform_tower_congr
    (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr)
    (distinguished_ideal T) T.ideal (by simp only [h_loc_13933]) T.mult t
  rw [← hc]
  exact main

end SchemeGeometry

end SchemeGeometry_7

end
