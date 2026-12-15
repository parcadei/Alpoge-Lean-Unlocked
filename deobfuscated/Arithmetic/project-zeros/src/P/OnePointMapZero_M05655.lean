module
public import P.CompatibleProjectiveFiltrations_M90152
public import P.SubmoduleLeOfPrimeScale_M56535

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
open weighted_atlas_transform Fin_101 MetricCone
variable {K : Type} [Field K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem one_point_map_zero : exists_intermediate_field_with_indep_generators (K := K) p (0 : ZMod p) = (0 : K) := by
  simp [exists_intermediate_field_with_indep_generators]
omit [CharP K p] [IsAlgClosed K] in
theorem exists_polynomial_multiplier_of_growth : exists_intermediate_field_with_indep_generators (K := K) p (1 : ZMod p) = (1 : K) := by
  simp [exists_intermediate_field_with_indep_generators]
omit [CharP K p] [IsAlgClosed K] in
theorem representative_infty : exists_intermediate_field_with_indep_generators (K := K) p OnePoint.infty = OnePoint.infty := by
  simp [exists_intermediate_field_with_indep_generators]

variable {L : OnePoint K → BoundedLieFiltration M}

open Classical in
theorem finite_point_modification_at_one (hL : CompatibleProjectiveFiltrations p L) (e : ℕ) :
    finite_point_modification p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  let C : Finset (OnePoint (ZMod p)) :=
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
  have hN : C.map (exists_intermediate_field_with_indep_generators p) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [C, Finset.map_insert, one_point_map_zero, exists_polynomial_multiplier_of_growth, representative_infty]
  have h := rectification_map p L (exists_intermediate_field_with_indep_generators p ((1 : ZMod p) : OnePoint (ZMod p))) C e
  rw [(specialization_independent p e _).1, hN, hL.place_outside, exists_polynomial_multiplier_of_growth] at h
  exact h

theorem controlled_differential_dist_le (hL : CompatibleProjectiveFiltrations p L) (e : ℕ) (T : ControlledDifferential M) : dist (T.valuation_estimate_of_local_coordinates.exi_107.exi_113 (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → BoundedLieFiltration M := fun v => if v = ((0 : K) : OnePoint K) then T.x₀ else
    if v = OnePoint.infty then T.x' else T.x₁
  have hlo_133 : finite_point_modification p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.valuation_estimate_of_local_coordinates.exi_107.exi_113 (1, 1) := by
    refine finite_point_modification_eq_data p _ z _ T.valuation_estimate_of_local_coordinates ![((0 : K) : OnePoint K), OnePoint.infty, ((1 : K) : OnePoint K)] ?_ ?_ ?_
    · intro v
      simp
      tauto
    · intro v
      fin_cases v <;> simp [ControlledDifferential.valuation_estimate_of_local_coordinates, ControlledDifferential.filtration_data_of_injective_cast, Data_1.polynomial_expression_bound_map_of_monomials, field_range_le_of_ratios_generate]
    · intro v
      fin_cases v <;> simp [ControlledDifferential.valuation_estimate_of_local_coordinates, z]
  rw [← hlo_133, ← finite_point_modification_at_one p hL e]
  refine (dist_finite_modification_le p _ z _ _).trans (le_of_eq ?_)
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    finite_point_modification_at_one p hL e]
  simp only [z, OnePoint.coe_eq_coe, one_ne_zero, OnePoint.infty_ne_coe, OnePoint.coe_ne_infty, ite_true, ite_false]
  ring

end Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1
