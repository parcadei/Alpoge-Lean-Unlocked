import P.PrimeResidueOfResidueMeasure_M44110
import P.DistNormalizedEqAbsShift_M98400
import P.DistNormalizeLeOfZero_M88122

namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.ArithmeticCore
open Ari_102 w_arith.E w_arith.E.SubmoduleLimitModel

theorem finite_type_theorem : modular_action_condition := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP h_loc_24806 E hE => (h P hP h_loc_24806 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem residue_class_condition_of_local_data : backward_orbit_bound_pointwise_transfer := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  rw [Ari_102.PrimeLocalAnalysis.Lift.map_residue_centered]
  exact (Mri_100.dist_normalize_le_of_zero (show Ari_102.paired_integrals_eq_diagonal ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
      (h P hP h_loc_24806 E hE)

theorem finite_property_of_residue_measure (hV : residue_measure_condition_3) : prime_residue_condition_50 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, finite_residue_criterion_holds, _, _, _, _, _, finite_measure_property_1,
      _⟩ := hV
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => h P hP h_loc_24806 E ?_⟩
  have := finite_residue_criterion_holds _ Z' Z E (p - π) π hE (finite_measure_property_1 Z Z' π hoff)
  rwa [sub_add_cancel] at this

theorem finite_type_estimate_2 : prime_residue_bound_13 := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  have h1 : dist (A.map_105 P y') (A.map_105 P y) ≤ dist y' y := by
    simpa using (DenseRationalPlaceSystem.dist_map_to_residue_field_le (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.map_105 P y') (A.map_105 P y) (w P E), h P hP h_loc_24806 E hE]

theorem finite_type_comparison_1 : prime_residue_hypothesis_4 := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  linarith [dist_triangle (A.map_105 P y) (w P E) (w' P E), h P hP h_loc_24806 E hE, hw P hP E hE.1]

theorem basic_condition_holds : basic_assumption := fun _ _ => finite_type_theorem
theorem auxiliary_condition_holds : auxiliary_assumption := fun _ _ => residue_class_condition_of_local_data
theorem comparison_property_holds : general_condition := fun hV _ => finite_property_of_residue_measure hV
theorem compatibility_property_holds : local_hypothesis_1 := fun _ _ => finite_type_estimate_2
theorem extension_property_holds : global_hypothesis_1 := fun _ _ => finite_type_comparison_1

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.ArithmeticCore
