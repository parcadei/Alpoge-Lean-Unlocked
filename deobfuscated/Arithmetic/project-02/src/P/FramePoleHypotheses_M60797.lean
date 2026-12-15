module
public import P.PolynomialAtlasIndexCondition_M01166

@[expose] public section

noncomputable section

open Polynomial

namespace w_arith.scalar_extension_condition_1

abbrev admissible_support_index (ι : Type) : Type := ι × ι × ι × ι

abbrev polynomial_index_space (ι : Type) : Type := {v : Finset ι × ι × ι // v.2.1 ≠ v.2.2 ∧ v.2.1 ∈ v.1 ∧ v.2.2 ∈ v.1}

variable {ι : Type} [DecidableEq ι]

abbrev admissible_polynomial_support (Q : Set (admissible_support_index ι)) (v : polynomial_index_space ι) : Prop := FramePoleData.AnalyticLocalSection Q v.1.1 v.1.2.1 v.1.2.2

abbrev polynomial_of_indexed_coefficients [Fintype ι] {R : Type} [CommRing R] (r : admissible_support_index ι → R) (v : polynomial_index_space ι) : R[X] :=
  FramePoleData.witt_auxiliary_polynomial_1 r v.1.1 v.1.2.1 v.1.2.2

theorem map_indexed_polynomial [Fintype ι] {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : admissible_support_index ι → R) (v : polynomial_index_space ι) : polynomial_of_indexed_coefficients (fun q => f (r q)) v = (polynomial_of_indexed_coefficients r v).map f := by
  simp only [polynomial_of_indexed_coefficients, FramePoleData.witt_auxiliary_polynomial_1, FramePoleData.indexed_coefficient_poly, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem exists_pole_witness {Q : Set (admissible_support_index ι)} {A : Finset ι} {i : ι} (h : FramePoleData.SublatticeShiftAndTailConditions Q A i) (hA : 2 ≤ A.card) :
    ∃ v, admissible_polynomial_support Q v := by
  cases h with
  | leaf => simp at hA
  | node _ _ _ hc _ _ _ => exact ⟨⟨(_, _, _), hc.1, hc.2.1, hc.2.2.1⟩, hc⟩

structure FramePoleHypotheses : Prop where
  finite_prime_condition_25 : FramePoleData.witt_coordinate_difference_level_bound
  prime_field_condition_2 : FramePoleData.witt_coordinate_of_power_relation
  finite_abs_value_bound : FramePoleData.bounded_sum_of_nonarchimedean
  finite_abs_value_condition_1 : FramePoleData.infinite_place_bound_condition
  pole_log_bound : FramePoleData.place_family_condition
  finite_pole_condition : FramePoleData.exists_multiplier_with_log_bound
  pole_absolute_value : FramePoleData.exists_nat_between_exponential_bounds

end w_arith.scalar_extension_condition_1
