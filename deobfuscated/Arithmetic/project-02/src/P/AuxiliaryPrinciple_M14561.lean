import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



theorem auxiliary_principle : uniform_estimate_condition := by
  intro _ _ hV X _ n n' c s r k _ hP E _ p a b m ha hb
  obtain ⟨φ, hφ, h_le_170⟩ := (hV X E p).1
  obtain ⟨u0, ⟨hs0, i0, mul_vec_mem_kernel⟩, ⟨hr0, eventually_eq_of_equal_invariants, hj0⟩⟩ := hP (combine_projector_height_bounds p)
  obtain ⟨ha0, u, hu⟩ := ha
  obtain ⟨analytic_polynomial_condition_of_special_linear, v, wed_100⟩ := hb
  obtain ⟨ist_101, hi1⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; exact ha0 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  obtain ⟨derivation_coordinate_eq_sum, hj1⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; exact analytic_polynomial_condition_of_special_linear (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have residue_matrix_condition_holds_2 : ∀ f z, has_rational_function_value p f z → z ≠ 0 → is_unit_at (combine_projector_height_bounds p) f := by
    intro f z hf hz
    obtain ⟨h, rfl⟩ := (hφ f z).1 hf
    exact (h_le_170 ⟨f, h⟩).1 hz
  have h_mem_2106 : ∀ f z, has_rational_function_value p f z → f ∈ localRing_1 (combine_projector_height_bounds p) := fun f z hf => ((hφ f z).1 hf).1
  have dedekind_valuation_condition_1 := residue_matrix_condition_holds_2 _ _ (hu ist_101) hi1
  have half_support_integral := residue_matrix_condition_holds_2 _ _ (wed_100 derivation_coordinate_eq_sum) hj1
  have hu0 : u0 ≠ 0 := left_ne_zero_of_mul mul_vec_mem_kernel.1
  have h_ne_zero_1201 : s i0 ≠ 0 := right_ne_zero_of_mul mul_vec_mem_kernel.1
  have h_loc_24255 : c (combine_projector_height_bounds p) ^ k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hj0.1)
  have h_ne_zero_821 : r eventually_eq_of_equal_invariants ≠ 0 := right_ne_zero_of_mul hj0.1
  have h_loc_23147 : u ≠ 0 := left_ne_zero_of_mul dedekind_valuation_condition_1.1
  have h_ne_zero_1260 : s ist_101 ≠ 0 := right_ne_zero_of_mul dedekind_valuation_condition_1.1
  have h_loc_21870 : v ≠ 0 := left_ne_zero_of_mul half_support_integral.1
  have h_ne_zero_800 : r derivation_coordinate_eq_sum ≠ 0 := right_ne_zero_of_mul half_support_integral.1
  set w := u * c (combine_projector_height_bounds p) ^ k / v with hw
  have hw1 : w = (u * s i0) * (u0 * s i0)⁻¹ * (u0 * c (combine_projector_height_bounds p) ^ k * r derivation_coordinate_eq_sum) * (v * r derivation_coordinate_eq_sum)⁻¹ := by
    rw [hw]; field_simp
  have exists_norm_reduction : w⁻¹ = (v * r eventually_eq_of_equal_invariants) * (u0 * c (combine_projector_height_bounds p) ^ k * r eventually_eq_of_equal_invariants)⁻¹ * (u0 * s ist_101) * (u * s ist_101)⁻¹ := by
    rw [hw]; field_simp
  have h_loc_11357 : w ∈ localRing_1 (combine_projector_height_bounds p) := by
    rw [hw1]
    exact mul_mem (mul_mem (mul_mem (h_mem_2106 _ _ (hu i0)) mul_vec_mem_kernel.2.2) (hr0 derivation_coordinate_eq_sum)) half_support_integral.2.2
  have hwI : w⁻¹ ∈ localRing_1 (combine_projector_height_bounds p) := by
    rw [exists_norm_reduction]
    exact mul_mem (mul_mem (mul_mem (h_mem_2106 _ _ (wed_100 eventually_eq_of_equal_invariants)) hj0.2.2) (hs0 ist_101)) dedekind_valuation_condition_1.2.2
  have h_mem_1579 : is_unit_at (combine_projector_height_bounds p) w := ⟨div_ne_zero (mul_ne_zero h_loc_23147 h_loc_24255) h_loc_21870, h_loc_11357, hwI⟩
  have hω : φ ⟨w, h_loc_11357⟩ ≠ 0 := (h_le_170 ⟨w, h_loc_11357⟩).2 h_mem_1579
  refine ⟨(φ ⟨w, h_loc_11357⟩ ^ m)⁻¹, inv_ne_zero (pow_ne_zero _ hω), ?_⟩
  intro η G α G' i j hrel hG hα
  obtain ⟨h_loc_24413, rfl⟩ := (hφ _ _).1 hG
  obtain ⟨h_arg_3100, rfl⟩ := (hφ _ _).1 hα
  obtain ⟨h_mem_925, hae⟩ := (hφ _ _).1 (hu i)
  obtain ⟨h_mem_1178, hbe⟩ := (hφ _ _).1 (wed_100 j)
  rw [← hae, ← hbe]
  have ten_101 : (c (combine_projector_height_bounds p) ^ k) ^ m * (η / c (combine_projector_height_bounds p) ^ m) ^ k = η ^ k := by
    rcases eq_or_ne (c (combine_projector_height_bounds p)) 0 with h0 | h0
    · have hk : k = 0 := by
        by_contra hk; exact h_loc_24255 (by simp [h0, hk])
      subst hk; simp
    · rw [div_pow, ← pow_mul, ← pow_mul, mul_comm m k]
      field_simp
  have local_valuation_transfer_of_variable_family : (u * s i) ^ m = w ^ m * ((v * r j) ^ m * (η / c (combine_projector_height_bounds p) ^ m) ^ k * G) := by
    have hwv : w * v = u * c (combine_projector_height_bounds p) ^ k := by rw [hw]; field_simp
    calc (u * s i) ^ m = u ^ m * (G * r j ^ m * η ^ k) := by rw [mul_pow, hrel]
      _ = u ^ m * r j ^ m * ((c (combine_projector_height_bounds p) ^ k) ^ m * (η / c (combine_projector_height_bounds p) ^ m) ^ k) * G := by
          rw [ten_101]; ring
      _ = (w * v) ^ m * r j ^ m * (η / c (combine_projector_height_bounds p) ^ m) ^ k * G := by
          rw [hwv]; ring
      _ = _ := by ring
  have hsub : (⟨(u * s i) ^ m, pow_mem h_mem_925 m⟩ : localRing_1 (combine_projector_height_bounds p)) =
      ⟨w, h_loc_11357⟩ ^ m * (⟨v * r j, h_mem_1178⟩ ^ m * ⟨η / c (combine_projector_height_bounds p) ^ m, h_arg_3100⟩ ^ k * ⟨G, h_loc_24413⟩) :=
    Subtype.ext (by simpa using local_valuation_transfer_of_variable_family)
  have is_unit_of_matrix_base_change := congrArg φ hsub
  simp only [map_mul, map_pow] at is_unit_of_matrix_base_change
  have h_loc_4719 : φ ⟨(u * s i) ^ m, pow_mem h_mem_925 m⟩ = φ ⟨u * s i, h_mem_925⟩ ^ m := by
    rw [← map_pow]; rfl
  rw [h_loc_4719] at is_unit_of_matrix_base_change
  rw [is_unit_of_matrix_base_change]
  field_simp

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
