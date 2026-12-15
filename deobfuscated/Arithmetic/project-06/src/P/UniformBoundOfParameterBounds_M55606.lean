import P.ProjectiveDirectionResidueBound_M76642
import P.BivariateTransformBoundInequalities_M65823
import P.CombinedGrowthEstimate_M06860
import P.ExplicitConstantsOfJetBound_M21910

namespace w_arith.IntegralPoints_1.AllDegrees_1
open AllDegreesForm_1 PlaneModel_1
open D (polynomial_degree_bound_1 degree_sum_le_cubic_bound cross_ratios_in_subfield)

theorem genus_lift_bound {a N s : ℕ} (hs : a + N + 2 = s) (h : 16 ≤ s) : polynomial_degree_bound_1 a N ≤ s ^ 8 ∧ transform_bivariate_polynomial a N + 1 ≤ s ^ 15 ∧
    ternary_function_degree_bound a N + 1 ≤ s ^ 10 ∧ combined_degree_bound_3 a N + natural_parameter_bound_2 a N + 1 ≤ s ^ 25 := by
  have ha : a ≤ s := by omega
  have hN : N + 1 ≤ s := by omega
  have hN' : N ≤ s := by omega
  have up : ∀ {i j : ℕ}, i ≤ j → s ^ i ≤ s ^ j := Nat.pow_le_pow_right (by omega)
  have one : ∀ i j, i + 1 = j → 16 * s ^ i ≤ s ^ j := fun i j e => by
    rw [← e, pow_succ']; exact Nat.mul_le_mul_right _ h
  have p0 : ∀ i, 1 ≤ s ^ i := fun i => Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : polynomial_degree_bound_1 a N ≤ 8 * s * s ^ 2 * (s * s + 2) + 2 * s * s + 100 * s ^ 2 * s ^ 4 + 5 := by
      unfold polynomial_degree_bound_1 degree_sum_le_cubic_bound cross_ratios_in_subfield
      gcongr
      omega
    have e : 8 * s * s ^ 2 * (s * s + 2) + 2 * s * s + 100 * s ^ 2 * s ^ 4 + 5 =
      8 * s ^ 5 + 16 * s ^ 3 + 2 * s ^ 2 + 100 * s ^ 6 + 5 := by ring
    have := @up 5 6 (by omega); have := @up 3 6 (by omega); have := @up 2 6 (by omega)
    have := one 6 7 rfl; have := one 7 8 rfl; have := p0 6
    omega
  · have h1 : transform_bivariate_polynomial a N ≤ (2 * s ^ 2 * (s * s + s) + 1) * (64 * s ^ 8) := by
      unfold transform_bivariate_polynomial polynomial_data_size_bound
      rw [hs, add_assoc (a * N)]
      gcongr
    have e : (2 * s ^ 2 * (s * s + s) + 1) * (64 * s ^ 8) = 128 * s ^ 12 + 128 * s ^ 11 + 64 * s ^ 8 := by ring
    have := @up 11 12 (by omega); have := @up 8 12 (by omega)
    have := one 12 13 rfl; have := one 13 14 rfl; have := one 14 15 rfl; have := p0 12
    omega
  · unfold ternary_function_degree_bound
    rw [hs]
    have := one 8 9 rfl; have := one 9 10 rfl; have := p0 8
    omega
  · unfold combined_degree_bound_3 arithmetic_parameter_cutoff iteration_bound natural_parameter_bound_2
    rw [hs]
    have := @up 16 24 (by omega); have := one 24 25 rfl; have := p0 24
    omega

theorem combine_iterate_bounds {δ N B g : ℕ} (hδ : 2 ≤ δ) (hN : N ≤ δ) (hB : B ≤ polynomial_degree_bound_1 (28 * δ ^ 9) N ^ g) :
    stable_lift_of_fibre_and_high transform_bivariate_polynomial ternary_function_degree_bound combined_degree_bound_3 natural_parameter_bound_2 (fun _ => B) (28 * δ ^ 9) N ≤ δ ^ (14 * (59 + 8 * g)) := by
  have h_loc_102 : 2 ^ 8 * δ ≤ δ ^ 9 := by rw [pow_succ δ 8]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hδ 8)
  have h_le_3817 : 2 ^ 5 * δ ^ 9 ≤ δ ^ 14 := by
    rw [show δ ^ 14 = δ ^ 5 * δ ^ 9 by ring]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hδ 5)
  obtain ⟨s, hs⟩ : ∃ s, 28 * δ ^ 9 + N + 2 = s := ⟨_, rfl⟩
  have h_lt_382 : 16 ≤ s := by omega
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := genus_lift_bound hs h_lt_382
  have curve_point_bound_of_auxiliary_bounds : B + 1 ≤ 2 * (s ^ 8) ^ g := by
    have := hB.trans (Nat.pow_le_pow_left c1 g)
    have : 1 ≤ (s ^ 8) ^ g := Nat.one_le_pow _ _ (by positivity)
    omega
  calc _ ≤ 8 * s ^ 8 * s ^ 15 * s ^ 10 * s ^ 25 * (2 * (s ^ 8) ^ g) := by unfold stable_lift_of_fibre_and_high; gcongr
    _ = 16 * s ^ (58 + 8 * g) := by ring
    _ ≤ s * s ^ (58 + 8 * g) := Nat.mul_le_mul_right _ h_lt_382
    _ = s ^ (59 + 8 * g) := by ring
    _ ≤ (δ ^ 14) ^ (59 + 8 * g) := Nat.pow_le_pow_left (by omega) _
    _ = _ := (pow_mul _ _ _).symm

theorem combined_power_estimate {x H T D t h C : ℝ} {e e' : ℕ} (hx : 2 ≤ x) (hH : 0 ≤ H) (hT : 1 ≤ T) (hC₀ : 0 ≤ C) (hC : C ≤ x ^ e)
    (he : e + 434 ≤ e') (hD : D ≤ (x + 2) ^ 210 * (H + T)) (ht : t ≤ C * (D + T))
    (hh : h ≤ (x + 2) ^ 6 * (H + 1 + t)) : h ≤ x ^ e' * (H + T) := by
  have h1 : 1 ≤ x := by linarith
  have h2 : x + 2 ≤ x ^ 2 := by nlinarith
  have a1 := pow_le_pow_left₀ (by linarith) h2 210
  have a2 := pow_le_pow_left₀ (by linarith) h2 6
  have a3 : 1 ≤ (x ^ 2) ^ 210 := one_le_pow₀ (one_le_pow₀ h1)
  have le_one_sub_inv_mul : 1 ≤ x ^ e := one_le_pow₀ h1
  have iterate_two_pow_le_ack : x ^ (e + 434) = x ^ 2 * ((x ^ 2) ^ 6 * (x ^ e * (x ^ 2) ^ 210)) := by ring
  have iterate_ack_le_higher_ack : 0 ≤ (x + 2) ^ 6 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 he) (by linarith))
  rw [iterate_two_pow_le_ack]
  generalize (x ^ 2) ^ 210 = c at *
  generalize (x + 2) ^ 210 = c' at *
  generalize (x ^ 2) ^ 6 = a at *
  generalize (x + 2) ^ 6 = a' at *
  generalize x ^ e = y at *
  have exi_122 : H + T ≤ c * (H + T) := le_mul_of_one_le_left (by linarith) a3
  have evr_100 : D + T ≤ 2 * (c * (H + T)) := by linarith [mul_le_mul_of_nonneg_right a1 (show 0 ≤ H + T by linarith)]
  have blm_100 : t ≤ y * (2 * (c * (H + T))) :=
    ht.trans ((mul_le_mul_of_nonneg_left evr_100 hC₀).trans (mul_le_mul_of_nonneg_right hC (by linarith)))
  have def_100 : c * (H + T) ≤ y * (c * (H + T)) := le_mul_of_one_le_left (by linarith) le_one_sub_inv_mul
  have par_102 : h ≤ a * (3 * (y * (c * (H + T)))) :=
    hh.trans ((mul_le_mul_of_nonneg_left (by linarith) iterate_ack_le_higher_ack).trans (mul_le_mul_of_nonneg_right a2 (by linarith)))
  have auxiliary_height_bound := mul_le_mul_of_nonneg_right (show 3 ≤ x ^ 2 by linarith)
    (show 0 ≤ a * (y * (c * (H + T))) from mul_nonneg (by linarith) (by linarith))
  linarith

theorem uni_113 {g g' : ℕ} (h : 14 + g = g') : 14 * (59 + 8 * 2 ^ g) + 434 ≤ 2 ^ g' := by
  have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  rw [← h, pow_add]
  omega

theorem mordell_of_polynomial_bound (hC : uniform_coordinate_bound) : Mordell_1 := by
  intro δ K _ _ i G H exists_weighted_homogeneous_monic_relation h_loc_13721 hH P hP j
  obtain ⟨N, hN, G', α, β, lam, hlo_122, h_diff_78, h_mem_1423⟩ := ring_of_integers_criterion_1 number_field_polynomial_property_11 placewise_absolute_value_bound_holds_1
    (tower_height_condition_of_extension_bounds integral_integer_criterion_1 number_field_extension_condition_holds_9 (intermediate_field_height_of_extension number_field_extension_condition_holds_9) placewise_absolute_value_bound_holds_1 exists_cleared_numerator) height_bound_or_specialized_root
    exists_denominator_of_polynomial_relation prime_ideal_approximation δ K i G H exists_weighted_homogeneous_monic_relation h_loc_13721 hH
  obtain ⟨B, hB, h_loc_14243⟩ := hC _ (D.five_le_polynomial_size_bound (28 * δ ^ 9) N)
  have hδ : 2 ≤ δ := hlo_122.N2.trans hN
  have hx : (2 : ℝ) ≤ δ := by exact_mod_cast hδ
  have h_ne_zero_173 : 0 ≤ H := (D.CommonModulusApproximation_1.abc_height_nonnegative _).trans (hH 0)
  have hT := one_le_logarithmic_field_height.trans (log_field_height_le_field_term K)
  have hfe : ((δ : ℝ) + 2) ^ 210 * (H + logarithmic_field_height K) ≤ ((δ : ℝ) + 2) ^ 210 * (H + fieldTerm_1 K) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (log_field_height_le_field_term K))
      (pow_nonneg (add_nonneg (Nat.cast_nonneg δ) zero_le_two) _)
  have hb := (Nat.cast_le (α := ℝ)).2 (combine_iterate_bounds hδ hN hB)
  have he : 14 * (59 + 8 * 2 ^ 406) + 434 ≤ 2 ^ 420 := uni_113 rfl
  clear hB
  generalize 14 * (59 + 8 * 2 ^ 406) = e at hb he
  generalize 2 ^ 420 = e' at he ⊢
  rw [Nat.cast_pow] at hb
  rcases h_mem_1423 P hP j with h | ⟨s, t, hst, h⟩
  · exact combined_power_estimate (C := 1) (t := AbcStatement_1.ht (P j)) hx h_ne_zero_173 hT zero_le_one (one_le_pow₀ (by linarith)) he (h.trans hfe)
      (by linarith) (le_trans (by linarith) (le_mul_of_one_le_left
        (by linarith [D.CommonModulusApproximation_1.abc_height_nonnegative (P j)]) (one_le_pow₀ (by linarith))))
  · exact combined_power_estimate hx h_ne_zero_173 hT (Nat.cast_nonneg _) hb he (h_diff_78.trans hfe)
      (projective_direction_residue_bound bivariate_transform_estimate exists_field_map_of_not_finite combined_degree_integrality_bound number_field_polynomial_estimate_41 D.polynomial_computability (h_loc_14243 K) hlo_122 hst) h

end w_arith.IntegralPoints_1.AllDegrees_1
