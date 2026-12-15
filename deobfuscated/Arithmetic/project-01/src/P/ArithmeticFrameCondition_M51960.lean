import P.TowerMonotone_M59878
import P.LeRecursiveComplexityBound_M63039
import P.HeightLeOfSumBounds_M53357

namespace w_arith.FieldPointFunctor
open w_arith.V w_arith.V.CoprimeSumHypotheses ArithmeticDegree

theorem arithmetic_frame_condition_1 : log_height_number_field_polynomial_condition_1 := by
  intro special_linear local_measure_eq hsum h_loc_18314 h_arg_9318 h_arg_7322 h_arg_2915 h_arg_10280 h_arg_8630 h_arg_5397 h_arg_3576 h_arg_12798 g P T m k N f 𝒞 p s h_loc_16134 h_loc_24806 h𝒞 _ hps
    F _ _ y hy
  obtain ⟨h_le_3110, -, h_loc_23921⟩ := local_measure_eq (g + 1)
  obtain ⟨-, -, -, exists_square_parameter_configuration⟩ := h_loc_23921 (power_growth_bound (g + 1)) h_le_3110
  have hKM := h_arg_7322 (g + 1) _ _ (exists_square_parameter_configuration 0 _ fun _ => le_rfl)
  have h12 := exists_square_parameter_configuration 1 _ fun _ => le_rfl
  have h_loc_13446 := h_arg_9318 (g + 1) _ _ h12
  have h23 := exists_square_parameter_configuration 2 _ fun _ => le_rfl
  have hm : m ≤ g := by have := h𝒞.1; omega
  obtain ⟨h_le_7478, h_le_5658, h_loc_9028, hC⟩ := parameter_power_bounds local_measure_eq hm
  exact invariant_family_arithmetic_estimate hsum h_loc_18314 (h_arg_10280 (g + 1) _ _ h23 h_loc_13446 (h_arg_2915 (g + 1) _ _ h12 hKM))
    (h_arg_8630 (g + 1) _ _ h23 h_loc_13446) (h_arg_5397 _ (g + 1) _ _ h23 h_loc_13446 (h_arg_3576 special_linear _ h_arg_12798)) h_loc_16134 h_loc_24806 h𝒞 hps F hy
    (by have := h_loc_24806.1; omega) h_le_7478 h_le_5658 h_loc_9028 (recursive_complexity_nonneg special_linear F _) fun R hR => recursive_complexity_step special_linear F (hC R hR)

end w_arith.FieldPointFunctor
