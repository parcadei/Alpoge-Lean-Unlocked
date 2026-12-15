module
public import P.ConeFieldMembership_M46924
public import P.ArithmeticParameterBound_M65291
public import P.WeierstrassHeightEstimate_M61718

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.AbelianHeights_1 Fintype
open scoped Nat TensorProduct

theorem polynomial_equation_condition_holds : polynomial_equation_condition := by
  intro G G' h_le_5658 hT map_product_le_add_degree_1 g M s T hlo_168 hs
  obtain ⟨N, F, hN₀, h_mem_1729, h_loc_9509, hrank, complex_function_pairing, hcard, h_loc_18213, ⟨hF⟩⟩ := map_product_le_add_degree_1 g M s T hlo_168 hs
  obtain ⟨hg2, -⟩ := hlo_168
  have hg : 0 < g := by omega
  have hN : 0 < N := Nat.pos_of_dvd_of_pos h_mem_1729 (Nat.factorial_pos _)
  have hgs : g ≤ s := by have := hs.level; omega
  have hb := arithmetic_parameter_bound h_le_5658 hgs h_mem_1729 h_loc_9509 hrank complex_function_pairing hN₀
  refine ⟨_, hb.1, ?_⟩
  have hA := cone_field_membership h_le_5658.1 hT T hs hg hN hN₀ h_mem_1729 hF h_loc_18213 hcard
  have hη : card T.cone.η ≤ s := by
    obtain ⟨_, _, _, _, extended_function_family⟩ := hs.sized
    have := extended_function_family.2.1
    simp only [Fintype.card_sum] at this
    omega
  have hc : T.cone.polynomial_complexity_bound_11 (s * s) := by
    obtain ⟨f, hf, -, hq, -⟩ := hs.exists_curve_derivation_bound
    refine ExplicitInequalities_1.polynomial_condition_sq hη fun y => ?_
    obtain ⟨q, hqm, hqb, h_mem_1049⟩ := hq y
    refine ⟨q, hqm, hqb.1, ?_⟩
    exact Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1) h_mem_1049
  exact ExplicitInequalities_1.degree_growth_mono (fun _ => hb.2) (ExplicitInequalities_1.exists_uniform_height_condition hg hA hc le_rfl)

end w_arith.AbelianHeights_1.PolynomialRelations_11
