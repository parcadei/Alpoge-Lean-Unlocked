import P.ExistsAnalyticInverseAdd_M06739
import P.TenVariableDegreeInduction_M84801
import P.MatrixBoundOfFourDvd_M44555
import P.ExistsSubgroupBoundedIndex_M94362
import P.ExistsFactorialMultipleRepresentation_M52044
import P.AuxiliaryPolynomialBoundsPow_M60051

namespace NumberFieldEmbeddings_1

open Finset

open private period_action_multiple_bound torsion_encard_le_fixed_torsion from P.TenVariableDegreeInduction_M84801

private theorem double_sum_bound (f : ℕ → ℕ → ℕ) {g k t : ℕ} (h : g + k ≤ t) :
    f g k ≤ ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega)))

theorem ComplexTorusAction.valuation_subrings_agree_at.automorphism_encard_le {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (pow_dvd_of_mem_sup_span : NumberFieldPolynomials_2.degree_coefficient_bounds e C)
    {g k t : ℕ} {X : ComplexTorusAction g k ⊤} (ht : g + k ≤ t) (h : X.valuation_subrings_agree_at (torsion_iteration_bound e t)) :
    X.nor_100.encard ≤ index_count e C t := by
  have h_loc_9582 : 8 ∣ 2 * matrix_dimension_bound_1 g := ((pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)).mul_right _).mul_left 2
  refine (h.galois_matrix_factorization_bound pow_dvd_of_mem_sup_span (mat_108 le_rfl ((by norm_num : 4 ∣ 8).trans h_loc_9582))
    (by rw [matrix_dimension_bound_1]; positivity) h_loc_9582 (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) rfl rfl
    ((Nat.factorial_dvd_factorial ?_).mul_left 2)).trans (Nat.cast_le.2 ?_)
  · refine le_trans ?_ (double_sum_bound _ ht)
    exact le_rfl
  · unfold index_count
    refine le_trans ?_ (double_sum_bound _ ht)
    exact le_rfl

theorem field_degree_condition_for_torsion_bound : field_degree_condition_of_torsion_bound := by
  intro e C pow_dvd_of_mem_sup_span g d K _ A hK hA
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := exi_125 A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := number_field_matrix_condition_holds_3 _ Γ X i₀
  have hG : 8 * Eff_100.dim A * Γ.index ≤ 8 * g * torsion_growth_bound (g + d) := by gcongr
  have bound := period_action_multiple_bound number_field_condition_holds_4 (c := fun t => (logarithmic_error_term (t + torsion_iteration_bound e t)).factorial)
    (B := index_count e C) (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => (em _).imp
      (ComplexTorusAction.valuation_subrings_agree_at.automorphism_encard_le pow_dvd_of_mem_sup_span ht) (X.exists_factorial_multiple_representation (Nat.add_le_add_right ht _)
        (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _))) _ _ 1 Y hG (Nat.lt_succ_of_le hG)
  rw [Nat.cast_one, one_mul] at bound
  have k := hX.trans (hY.trans bound)
  exact ⟨(torsion_encard_le_fixed_torsion A).trans k, k⟩

end NumberFieldEmbeddings_1
