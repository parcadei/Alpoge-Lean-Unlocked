module
public import P.AugmentedMatrix_M31977

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

theorem intermediate_field_of_independence {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : effective_subspace_bound A) (hF : linear_independence_degree_condition)
    (h_loc_11661 : linear_independence_height_condition) (h_loc_11844 : linear_independence_bound_condition_1) (hR : linear_independence_condition_4) (hB : form_and_integer_vector_height_bounds) : abc_height_bound_condition (augmented_matrix_bound_of_shifted_parameters A) := by
  intro n d t F _ _ hd σ α hind q hq
  obtain ⟨hα0, h_le_594⟩ := hB.1 F n α
  have h_le_3732 : 1 ≤ field_tuple_height α := by linarith
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have h_mem_1226 : (0 : ℝ) < |(q : ℝ)| := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have h_le_1809 : ∀ i, 0 ≤ abc_error_term ((q : ℝ) * σ (α i)) := fun i => abs_nonneg _
  have h_ne_zero_42 : 0 ≤ ∏ i, abc_error_term ((q : ℝ) * σ (α i)) := Finset.prod_nonneg fun i _ => h_le_1809 i
  have h_le_2393 : 1 ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) := Real.one_le_rpow tangent_size_one_of_height_axioms (by positivity)
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_ne_zero_368 : (0 : ℝ) ≤ A (n + 1) (n + 1) d (2 * t + 1) := Nat.cast_nonneg _
  have hcast : (augmented_matrix_bound_of_shifted_parameters A n d t : ℝ) = (1 + d) + n * d * (3 + d + (((n : ℝ) + 1) +
      A (n + 1) (n + 1) d (2 * t + 1) + d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1)))) := by
    simp only [augmented_matrix_bound_of_shifted_parameters]; push_cast; ring
  rw [hcast]
  set h_loc_8132 : ℝ := (A (n + 1) (n + 1) d (2 * t + 1) : ℝ) with h_loc_16921
  set Int_101 : ℝ := ((n : ℝ) + 1) + h_loc_8132 + d * (n + 2 + h_loc_8132) with hBc
  have h_le_7215 : 0 ≤ Int_101 := by positivity
  set c : ℝ := (d : ℝ) * (3 + d + Int_101) with hc
  have hc0 : 0 ≤ c := by positivity
  by_cases hP : Real.exp (-((1 + (d : ℝ)) * field_tuple_height α)) ≤
      |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, abc_error_term ((q : ℝ) * σ (α i))
  · refine le_trans (Real.exp_le_exp.mpr ?_) hP
    have : 0 ≤ (n : ℝ) * c * field_tuple_height α := by positivity
    linarith
  push_neg at hP
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hP
    have : Real.exp (-((1 + (d : ℝ)) * field_tuple_height α)) ≤ 1 := by
      have : 0 ≤ (1 + (d : ℝ)) * field_tuple_height α := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith)
    linarith
  obtain ⟨coefficient_linear_map_3, h_arg_3247, height_bound_prod⟩ := hF F n α σ q
  have height_bound_scaled_monomial := h_loc_11661 F n α σ q hq
  rw [hd] at height_bound_scaled_monomial
  set x := integer_approximation_vector σ α q with h_arg_1444
  have hx0 : x 0 = q := by simp [h_arg_1444, integer_approximation_vector]
  have h_loc_7303 : x ≠ 0 := fun h => hq (by rw [← hx0, h]; rfl)
  have h_le_8368 : 1 ≤ integer_vector_height x := hB.2 _ x h_loc_7303
  have h_loc_6467 : |(q : ℝ)| ≤ integer_vector_height x := by
    have := le_ciSup (Set.finite_range fun i => |((x i : ℤ) : ℝ)|).bddAbove 0
    simpa [integer_vector_height, hx0] using this
  set E : ℝ := 2 * Real.exp ((d : ℝ) * formHeight_1 α) with hE
  have number_field_polynomial_4 : 1 ≤ E := by
    have : 1 ≤ Real.exp ((d : ℝ) * formHeight_1 α) := Real.one_le_exp (by positivity)
    linarith
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h_le_1207 : Real.log E ≤ (1 + d) * field_tuple_height α := by
    rw [hE, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have : (d : ℝ) * formHeight_1 α ≤ d * field_tuple_height α := mul_le_mul_of_nonneg_left (by linarith) has_matrix_derivative_at_ratio
    linarith
  have h_le_1489 : 0 ≤ Real.log E := Real.log_nonneg number_field_polynomial_4
  set e2 : ℝ := 1 / (((2 * t + 1 : ℕ) : ℝ) + 1) with intertwine_transformed_operator
  have h_loc_21604 : e2 = (1 / ((t : ℝ) + 1)) / 2 := by rw [intertwine_transformed_operator]; push_cast; field_simp; ring
  have h_le_8048 : 0 ≤ e2 := by positivity
  have h_ne_zero_828 : |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, abc_error_term ((q : ℝ) * σ (α i)) ≤ E ^ (-e2) := by
    refine hP.le.trans ?_
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.mpr
    have : Real.log E * e2 ≤ Real.log E := by
      have : e2 ≤ 1 := by rw [h_loc_21604]; linarith
      exact mul_le_of_le_one_right h_le_1489 this
    have h3 : Real.log E * (-e2) = -(Real.log E * e2) := by ring
    rw [h3]; linarith
  have h_loc_20860 : ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (augmented_matrix α (id i) j) *
      (x j : ℂ)‖ ≤ integer_vector_height x ^ (-e2) := by
    rw [height_bound_prod]
    have hsplit : |(q : ℝ)| * ∏ i, abc_error_term ((q : ℝ) * σ (α i)) =
        |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, abc_error_term ((q : ℝ) * σ (α i))) := by
      rw [← mul_assoc, ← Real.rpow_add h_mem_1226]; simp
    rw [hsplit]
    have h_loc_16964 : (E * |(q : ℝ)|) ^ (-e2) = E ^ (-e2) * |(q : ℝ)| ^ (-e2) :=
      Real.mul_rpow (by linarith) (by linarith)
    calc |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, abc_error_term ((q : ℝ) * σ (α i)))
        ≤ |(q : ℝ)| ^ (-e2) * E ^ (-e2) := by
          apply mul_le_mul _ h_ne_zero_828 (by positivity) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le tangent_size_one_of_height_axioms (by rw [h_loc_21604]; linarith)
      _ = (E * |(q : ℝ)|) ^ (-e2) := by rw [h_loc_16964]; ring
      _ ≤ integer_vector_height x ^ (-e2) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) height_bound_scaled_monomial (by linarith)
  have h_loc_3603 : Real.log |(q : ℝ)| ≤ Int_101 * field_tuple_height α := by
    have h_loc_10478 : Real.log |(q : ℝ)| ≤ Real.log (integer_vector_height x) := Real.log_le_log h_mem_1226 h_loc_6467
    have h_loc_6632 : h_loc_8132 * linear_forms_height_1 (augmented_matrix α) ≤ h_loc_8132 * field_tuple_height α := mul_le_mul_of_nonneg_left h_arg_3247 h_ne_zero_368
    by_cases h_loc_15676 : h_loc_8132 * linear_forms_height_1 (augmented_matrix α) < Real.log (integer_vector_height x)
    · obtain ⟨y, hy0, hyx, h_arg_11796⟩ :=
        hQ (n + 1) (n + 1) d (2 * t + 1) (by omega) F hd (Complex.ofRealHom.comp σ) (augmented_matrix α) id
          coefficient_linear_map_3 x h_loc_7303 h_loc_20860 h_loc_15676
      have hrel := hR F n α σ hind q hq y hy0 hyx
      rw [hd] at hrel
      have hy1 : 1 ≤ integer_vector_height y := hB.2 _ y hy0
      have hln : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have h_loc_13873 : Real.log (((n : ℝ) + 1) * integer_vector_height y) = Real.log ((n : ℝ) + 1) + Real.log (integer_vector_height y) :=
        Real.log_mul (by positivity) (by linarith)
      rw [h_loc_13873] at hrel
      have h_loc_11419 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * field_tuple_height α := le_mul_of_one_le_right (by positivity) h_le_3732
      have hyh : Real.log (integer_vector_height y) ≤ h_loc_8132 * field_tuple_height α := h_arg_11796.trans h_loc_6632
      have hinner : formHeight_1 α + (Real.log ((n : ℝ) + 1) + Real.log (integer_vector_height y)) ≤
          (n + 2 + h_loc_8132) * field_tuple_height α := by linarith
      have := mul_le_mul_of_nonneg_left hinner has_matrix_derivative_at_ratio
      rw [hBc]; linarith
    · push_neg at h_loc_15676
      have hdi_100 : 0 ≤ (d : ℝ) * (n + 2 + h_loc_8132) := by positivity
      have h_loc_7348 : h_loc_8132 ≤ Int_101 := by rw [hBc]; linarith
      have : h_loc_8132 * field_tuple_height α ≤ Int_101 * field_tuple_height α := mul_le_mul_of_nonneg_right h_loc_7348 (by linarith)
      linarith
  have hfac : ∀ i, Real.exp (-(c * field_tuple_height α)) ≤ abc_error_term ((q : ℝ) * σ (α i)) := by
    intro i
    have hl := h_loc_11844 F n α σ hind q hq i
    rw [hd] at hl
    refine le_trans (Real.exp_le_exp.mpr ?_) hl
    have h_le_8449 : Real.log (2 * integer_vector_height x) ≤ Real.log 2 + Real.log E + Real.log |(q : ℝ)| := by
      rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by positivity) (by linarith)
    have combine_arithmetic_bounds : formHeight_1 α + Real.log (2 * integer_vector_height x) ≤ (3 + d + Int_101) * field_tuple_height α := by linarith
    have := mul_le_mul_of_nonneg_left combine_arithmetic_bounds has_matrix_derivative_at_ratio
    rw [hc]; linarith
  have h_loc_11512 : Real.exp (-((n : ℝ) * c * field_tuple_height α)) ≤ ∏ i, abc_error_term ((q : ℝ) * σ (α i)) := by
    calc Real.exp (-((n : ℝ) * c * field_tuple_height α)) = ∏ _i : Fin n, Real.exp (-(c * field_tuple_height α)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, Real.exp_eq_exp]
          ring
      _ ≤ ∏ i, abc_error_term ((q : ℝ) * σ (α i)) := by
          gcongr with i
          exact hfac i
  have h_le_4222 : Real.exp (-(((1 + (d : ℝ)) + n * c) * field_tuple_height α)) ≤ Real.exp (-((n : ℝ) * c * field_tuple_height α)) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ (1 + (d : ℝ)) * field_tuple_height α := by positivity
    linarith
  calc Real.exp (-(((1 + (d : ℝ)) + n * d * (3 + d + Int_101)) * field_tuple_height α))
      = Real.exp (-(((1 + (d : ℝ)) + n * c) * field_tuple_height α)) := by rw [hc, Real.exp_eq_exp]; ring
    _ ≤ ∏ i, abc_error_term ((q : ℝ) * σ (α i)) := h_le_4222.trans h_loc_11512
    _ ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, abc_error_term ((q : ℝ) * σ (α i)) :=
        le_mul_of_one_le_left h_ne_zero_42 h_le_2393

end w_arith.Roth_1.Subspace_1
