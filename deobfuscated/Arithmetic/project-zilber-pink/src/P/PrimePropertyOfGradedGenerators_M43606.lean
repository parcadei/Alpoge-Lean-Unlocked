import P.AnalyticParametrization_M78877
import P.ContDiffAtSmulFderivApply_M57764
import P.ExistsBoundedAnnihilatorOfAeval_M52583
import P.ContDiffAndPolynomialOfLinearGenerator_M90223

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.M.special_linear_polynomial_differential_condition
open finite_scale_index finite_scale_index.L Matrix Filter PolynomialMethods.K

theorem pri_107 {F : ℕ → ℕ} (G : GradedFractionGenerators F) : number_field_valuation_compatibility_1 (mem_succ_of_bounded_iteration F) := by
  intro D c 𝔱 R r w m h δ ⟨sd, definable_vector_combination, al, _⟩ hr rR ⟨tendsto_inv_pow_at_top_zero, hm, β, _, _, e, exi_145⟩ t i j
  have b := sd.1
  have := automorphic_norm_condition.coordinate_row_pairing box_parametrization_principle.local_height_condition_holds_3 b
  have : DomainScaleBound (coordinate_row_pairing b) D 0 := ⟨sd⟩
  have : BoundedProjectionData ℝ (coordinate_row_pairing b) c 0 := ⟨al⟩
  have : BoundedProjectionData ℝ (coordinate_row_pairing b) (D.exists_exponential_summability c) 12 := ⟨exists_uniform_bound_of_small_sq_integral (coordinate_row_pairing b) 12⟩
  have : ScaleDominates (coordinate_row_pairing b) r 0 := ⟨rR⟩
  have fx : exists_positive_trace_ratio δ *ᵥ c = c := (mul_vec_mem_of_generators (W := LinearMap.eqLocus (exists_positive_trace_ratio δ).mulVecLin .id)).2
    (fun a k => (lifted_matrix_mul_vec δ a).trans (congrArg cartier_operator_of_perfect_field (t.2.1 a k))) definable_vector_combination.1.2.2
  have q := Z.PolynomialAbsoluteValue_3.quadratic_form_invariant_1 (L := D.L) (hom_intertwines_ad hm) ((matrix_transform_mul_1 δ β).symm.trans ((congrArg exists_positive_trace_ratio e).trans trace_ratio_one)) c (Pi.single j 1)
  rw [fx] at q
  obtain ⟨v, wed_100⟩ : ∃ v, scaled_mul_mem_filtration D.L ℝ *ᵥ v = Pi.single i 1 :=
    ⟨(scaled_mul_mem_filtration D.L ℝ)⁻¹ *ᵥ Pi.single i 1, by rw [mulVec_mulVec, mul_nonsing_inv _ (killing_det_ne_zero D.mem).isUnit, one_mulVec]⟩
  have k := (box_parametrization_principle.difference_eq_sum_self_pairings _ ((coordinate_row_pairing b).definable_vector_combination 40)).1 (fun s => ∀ u : complex_coordinate_condition D.n ℝ, u ⬝ᵥ D.exists_exponential_summability c *ᵥ u = D.exists_exponential_summability c j j → |u i| ≤ s) (unary_relation_complexity_bound (coordinate_row_pairing b) 40)
    ((eventually_ge_atTop (D.exists_exponential_summability c j j * (v ⬝ᵥ finite_type_of_open_fiber_point D.L c *ᵥ v) + 1)).mono fun s l u e => by
      have := Z.PolynomialAbsoluteValue_3.quadratic_form_cauchy_schwarz_1 (connectedComponentIn_subset _ _ definable_vector_combination.1.1) u v
      rw [wed_100, dotProduct_single_one, show u ⬝ᵥ finite_type_of_open_fiber_point D.L c *ᵥ u = _ from e, ← sq_abs] at this
      nlinarith [sq_nonneg (|u i| - 1), abs_nonneg (u i)]).frequently _ le_rfl _ (q.trans (by rw [mulVec_single_one, single_one_dotProduct]; rfl))
  rw [mulVec_single_one] at k
  replace k : |((δ i j : ℚ) : ℝ)| ≤ ((coordinate_row_pairing b).arithmetic_function_family_of_intertwining 41 : ℕ) := k.trans_eq (congrArg _ ((coordinate_row_pairing b).resolution_step_of_smooth 40).symm)
  replace k : |δ i j| ≤ ((coordinate_row_pairing b).arithmetic_function_family_of_intertwining 41 : ℕ) := by exact_mod_cast k
  have n := Rat.coe_int_num_of_den_eq_one (exi_145 i j).1
  have l : (coordinate_row_pairing b).arithmetic_function_family_of_intertwining 42 ≤ mem_succ_of_bounded_iteration F R := generated_subring_le G (j := 42) (n := 99) (by decide) R
  refine Z.PolynomialAbsoluteValue_3.dependent_of_bounded_fraction (u := r) (v := (r * δ i j).num) (Nat.cast_pos.2 tendsto_inv_pow_at_top_zero) (Nat.cast_le.2 ((o097893 (coordinate_row_pairing b) r 42).trans l))
    (le_trans ?_ (Nat.cast_le.2 ((o097893 (coordinate_row_pairing b) (r * (coordinate_row_pairing b).arithmetic_function_family_of_intertwining 41) 42).trans l))) (by rw [n, Int.cast_natCast])
  have : |((r * δ i j).num : ℚ)| ≤ r * ((coordinate_row_pairing b).arithmetic_function_family_of_intertwining 41 : ℕ) := by rw [n, abs_mul, Nat.abs_cast]; gcongr
  exact_mod_cast this

end PolynomialMethods.M.special_linear_polynomial_differential_condition
