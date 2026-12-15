import Mathlib
import R.IsNoetherianOfIdealMorphism_M73586
import R.TransitionIsBlowup_M98547
import R.SmoothCompOfCenterCondition_M40120
import R.TransformBoundaryLength_M82921
import R.RestrictCoordinateIdeal_M86799
import R.EtaleCoordinateChart_M97060
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem local_ideal_condition_of_iso {X X₀ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (e : X₀ ≅ X) (E : List X.IdealSheafData) (x₀ : X₀)
    (h : local_ideal_sheaf_condition p E (e.hom.base x₀)) :
    local_ideal_sheaf_condition (e.hom ≫ p) (E.map (fun D => D.comap e.hom)) x₀ := by
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := h.exists_siegel_combination_matrix
  have hiso : IsIso (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]; infer_instance
  have h_loc_12729 : AlgebraicGeometry.Etale c.map := c.scheme_compatibility_2
  have h_loc_15300 : AlgebraicGeometry.Etale (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl) := inferInstance
  have hmem : x₀ ∈ e.hom ⁻¹ᵁ U := hxU
  refine boundary_chart_criterion
    ⟨e.hom ⁻¹ᵁ U, hmem, m,
      ⟨e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl ≫ c.map, ?_, inferInstance⟩, a, ?_, ?_, ?_⟩
  · rw [Category.assoc, c.scheme_relation, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
  · intro i hi j hj t exists_strip_exp_power h_loc_6798
    exact h1 i (by simpa using hi) j (by simpa using hj) t exists_strip_exp_power h_loc_6798
  · intro i hi hnone
    have hi' : i < E.length := by simpa using hi
    have h_loc_13102 : (E.map (fun D => D.comap e.hom))[i]'hi = (E[i]'hi').comap e.hom := by simp
    rw [h_loc_13102,
      restrict_comap_1 e.hom (E[i]'hi') U (e.hom ⁻¹ᵁ U) le_rfl,
      h2 i hi' hnone]
    simp
  · intro i hi t exists_strip_exp_power
    have hi' : i < E.length := by simpa using hi
    have key : restrict_ideal_sheaf ((E[i]'hi').comap e.hom) (e.hom ⁻¹ᵁ U)
        = (coordinate_ideal_sheaf k m {t}).comap
            (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl ≫ c.map) := by
      rw [restrict_comap_1 e.hom (E[i]'hi') U (e.hom ⁻¹ᵁ U) le_rfl,
        h3 i hi' t exists_strip_exp_power, EtaleCoordinateChart.coordinate_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp]
    have h_loc_13102 : (E.map (fun D => D.comap e.hom))[i]'hi = (E[i]'hi').comap e.hom := by simp
    rw [h_loc_13102]
    exact key

theorem boundary_over_field_comap_iso {X X₀ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (e : X₀ ≅ X) (E : List X.IdealSheafData)
    (h : ideal_sheaves_over_field p E) :
    ideal_sheaves_over_field (e.hom ≫ p) (E.map (fun D => D.comap e.hom)) := by
  obtain ⟨-, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := (boundary_condition_iff p E).mp h
  refine (boundary_condition_iff _ _).mpr
    ⟨?_, fun x₀ => local_ideal_condition_of_iso p e E x₀ (exists_ad_nilpotent_eigenvector_of_row_pairings (e.hom.base x₀))⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine field_condition_of_coordinate_stratum _ ?_
  intro x
  obtain ⟨U₀, h_arg_9068, n, c₀, a, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ :=
    (local_ideal_condition_of_iso p e E x (exists_ad_nilpotent_eigenvector_of_row_pairings (e.hom.base x))).exists_siegel_combination_matrix
  refine ⟨U₀, h_arg_9068, n, c₀, ?_⟩
  rcases hai : a i with _ | t
  · exact Or.inl (mul_106 i hi hai)
  · exact Or.inr ⟨t, ad_mul_vec_eq_inclusion_mul_ad_mul_projection i hi t hai⟩

namespace MarkedBlowupSequence

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

theorem marked_structure_map_zero (s : MarkedBlowupSequence p I E) :
    s.stage_structure_map 0 = s.toBlowupSequence_1.isoZero.hom ≫ p := by
  rw [structure_map_eq_comp, BlowupSequence_1.structure_morphism_zero]

theorem marked_structure_map_succ (s : MarkedBlowupSequence p I E) (i : ℕ) :
    s.stage_structure_map (i + 1) = s.toBlowupSequence_1.transition_map i ≫ s.stage_structure_map i := by
  rw [structure_map_eq_comp, structure_map_eq_comp, BlowupSequence_1.transition_map_eq_descend, ← Category.assoc,
    BlowupSequence_1.transition_comp_structure_morphism]

theorem smooth_blowup_stage [AlgebraicGeometry.Smooth p] (s : MarkedBlowupSequence p I E) (i : ℕ)
    (hi : i ≤ s.toBlowupSequence_1.length) :
    AlgebraicGeometry.Smooth (s.stage_structure_map i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    rw [marked_structure_map_zero]
    infer_instance
  | succ n ih =>
    intro hi
    have hn : n < s.toBlowupSequence_1.length := hi
    have := ih (le_of_lt hn)
    rw [marked_structure_map_succ]
    exact smooth_comp_of_center_condition (s.tower_center_boundary_resolution n hn)
      (s.toBlowupSequence_1.transition_is_blowup n hn)

theorem boundary_over_field_at_stage [AlgebraicGeometry.Smooth p] (s : MarkedBlowupSequence p I E)
    (hE : ideal_sheaves_over_field p E)
    (hN : ∀ i, i ≤ s.toBlowupSequence_1.length → NoetherianSpace ↥(s.toBlowupSequence_1.extend_by_product i)) :
    ∀ i, i ≤ s.toBlowupSequence_1.length → ideal_sheaves_over_field (s.stage_structure_map i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hb : s.boundary 0 = E.map (fun D => D.comap s.toBlowupSequence_1.isoZero.hom) := by
      rw [s.boundary_zero, BlowupSequence_1.structure_morphism_zero]
    rw [hb, marked_structure_map_zero]
    exact boundary_over_field_comap_iso p s.toBlowupSequence_1.isoZero E hE
  | succ n ih =>
    intro hi
    have hn : n < s.toBlowupSequence_1.length := hi
    have : NoetherianSpace ↥(s.toBlowupSequence_1.extend_by_product (n + 1)) := hN (n + 1) hi
    have key := boundary_resolution_blowup_step (s.stage_structure_map n)
      (s.toBlowupSequence_1.transition_map n) (s.toBlowupSequence_1.center n) (s.boundary n)
      (s.toBlowupSequence_1.transition_is_blowup n hn) (ih (le_of_lt hn))
      (s.tower_center_boundary_resolution n hn)
    rw [marked_structure_map_succ, s.affine_embedding_stage_property_2 n hn]
    exact key

theorem is_noetherian_extend_by_product [AlgebraicGeometry.IsNoetherian X] (s : MarkedBlowupSequence p I E) (i : ℕ)
    (hi : i ≤ s.toBlowupSequence_1.length) :
    AlgebraicGeometry.IsNoetherian (s.toBlowupSequence_1.extend_by_product i) :=
  noetherian_extend_by_product s.toBlowupSequence_1 i hi

theorem boundary_over_field_at_each_step [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.IsNoetherian X] (s : MarkedBlowupSequence p I E) (hE : ideal_sheaves_over_field p E) :
    ∀ i, i ≤ s.toBlowupSequence_1.length → ideal_sheaves_over_field (s.stage_structure_map i) (s.boundary i) := by
  refine boundary_over_field_at_stage s hE ?_
  intro i hi
  have := s.is_noetherian_extend_by_product i hi
  infer_instance

end MarkedBlowupSequence

end SchemeGeometry_7

end
