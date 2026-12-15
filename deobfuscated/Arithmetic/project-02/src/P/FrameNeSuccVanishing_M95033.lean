import P.CoefficientBoundOfAlgebraicIndependenc_M87277
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Height

open Module

namespace FinsuppSupport

theorem weighted_lower_bound_sub_le (d a : ℕ → ℝ) {k J : ℕ} (h_loc_12468 : k ≤ J) (h1 : ∀ j < k, d j - d (j + 1) ≤ a j)
    (h2 : ∀ j, d j - d (j + 1) ≤ 0) : d 0 - d J ≤ ∑ j ∈ Finset.range k, a j := by
  have e := Finset.sum_range_sub' d J
  rw [← Finset.sum_range_add_sum_Ico _ h_loc_12468] at e
  have hA : ∑ j ∈ Finset.range k, (d j - d (j + 1)) ≤ ∑ j ∈ Finset.range k, a j :=
    Finset.sum_le_sum fun j hj => h1 j (Finset.mem_range.1 hj)
  have hB : ∑ j ∈ Finset.Ico k J, (d j - d (j + 1)) ≤ 0 := Finset.sum_nonpos fun j _ => h2 j
  linarith

theorem sum_range_add_const (n : ℝ) (k : ℕ) : ∑ j ∈ Finset.range k, (n + j) = k * n + k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem transform_submodule_eq {la mem_level_three_of_related h g : ℝ}
    (H : ∀ m : ℕ, 1 ≤ m → la + ((m : ℝ) + 1) * m / 2 * mem_level_three_of_related ≤ h * (g * m * ((2 * g - 2) * m - 1))) :
    mem_level_three_of_related ≤ 4 * g * (g - 1) * h := by
  by_contra hlt
  rw [not_le] at hlt
  have hδ : 0 < mem_level_three_of_related / 2 - 2 * g * (g - 1) * h := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((|mem_level_three_of_related / 2 + h * g| + |la|) / (mem_level_three_of_related / 2 - 2 * g * (g - 1) * h) + 1)
  have hq : 0 ≤ (|mem_level_three_of_related / 2 + h * g| + |la|) / (mem_level_three_of_related / 2 - 2 * g * (g - 1) * h) := by positivity
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have h_loc_17929 : |mem_level_three_of_related / 2 + h * g| + |la| < m * (mem_level_three_of_related / 2 - 2 * g * (g - 1) * h) := by
    have := (div_lt_iff₀ hδ).1 (by linarith : (|mem_level_three_of_related / 2 + h * g| + |la|) / (mem_level_three_of_related / 2 - 2 * g * (g - 1) * h) < m)
    linarith
  have key := H m (by exact_mod_cast hm1)
  have h1 : -(m * (mem_level_three_of_related / 2 + h * g)) ≤ m * |mem_level_three_of_related / 2 + h * g| := by
    nlinarith [neg_le_abs (mem_level_three_of_related / 2 + h * g)]
  have h2 : |la| ≤ m * |la| := by nlinarith [abs_nonneg la]
  have h3 : m * (|mem_level_three_of_related / 2 + h * g| + |la|) < m * (m * (mem_level_three_of_related / 2 - 2 * g * (g - 1) * h)) :=
    mul_lt_mul_of_pos_left h_loc_17929 (by linarith)
  nlinarith [neg_le_abs la]

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {t : Ω}

theorem degree_sub_single (X : Frame Ω F) (hK : polynomial_shift_condition) (n j : ℤ) (x : Place_1 Ω F) :
    (n • X.K + -Finsupp.single x j).finrank_adjoin_le_card_of_galois_labels = n * (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) - j := by
  rw [CartierDivisor.support_partial_degree_add, CartierDivisor.neg_label_value, CartierDivisor.integral_relation_over_fraction_field, hK Ω F X]
  simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum_single_index]
  ring

theorem frame_ne_succ_vanishing (intermediate_field_matrix_2 : Bou_101) (X : Frame Ω F) (x : Place_1 Ω F) (n : ℤ) (j : ℕ)
    (hj : 2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) ≤ n * (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) - j) :
    X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ X.R n (-Finsupp.single x (j : ℤ)) := by
  intro heq
  have h := intermediate_field_matrix_2.finsupp_condition Ω F (n • X.K + -Finsupp.single x (j : ℤ)) x
    (by rw [degree_sub_single X intermediate_field_matrix_2.algebraic_extension_condition_2]; exact hj)
  have e : n • X.K + -Finsupp.single x (j : ℤ) - Finsupp.single x 1 =
      n • X.K + -Finsupp.single x ((j : ℤ) + 1) := by
    rw [Finsupp.single_add]; abel
  rw [e] at h
  change galois_double_theta_translate Ω _ = galois_double_theta_translate Ω _ at heq
  rw [heq] at h
  omega

theorem coefficient_bound_single (intermediate_field_matrix_2 : Bou_101) (h_arg_13256 : subspace_and_line_norm_bounds) (hB : TrivialPolynomialReduction L t) (C : witt_homogeneous_certificate L F t) {n : ℤ}
    (valuation_test_element : is_bounded_subspace (C.ν n) (C.X.R n 0)) (x : Place_1 Ω F) (J : ℕ)
    (blo_104 : n * (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) < J) : coefficient_bound_of_algebraic_independence C n (Finsupp.single x (J : ℤ)) = 0 := by
  have h0 : C.X.R n (-Finsupp.single x (J : ℤ)) = ⊥ := by
    show galois_double_theta_translate Ω (n • C.X.K + -Finsupp.single x (J : ℤ)) = ⊥
    exact intermediate_field_matrix_2.field_algebra_compatibility Ω F _ (by rw [degree_sub_single C.X intermediate_field_matrix_2.algebraic_extension_condition_2]; linarith)
  unfold coefficient_bound_of_algebraic_independence
  rw [h0]
  exact (h_arg_13256 L Ω t hB F (C.ν n) (C.X.R n 0) 0 valuation_test_element).1

end FinsuppSupport

open FinsuppSupport in
theorem finite_support_submodule_bound : valuation_lattice_condition := by
  intro intermediate_field_matrix_2 model_at_level h_arg_8647 h_arg_13256 hSU L Ω F _ _ _ _ _ _ t hB hg C x h hx hh
  apply transform_submodule_eq (la := C.la)
  intro m hm
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = m + 1 := ⟨_, rfl⟩
  have hn2 : (2 : ℤ) ≤ n := by omega
  have valuation_test_element := (model_at_level L Ω F t hB hg C n hn2).1
  have h_loc_8596 := (h_arg_8647 L Ω F t hB hg C).2.2 n hn2
  have hg1 : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = 2 * ((prime_matrix_condition_of_siegel_geometry Ω F : ℤ) - 1) * m - 1 :=
    ⟨_, Int.toNat_of_nonneg (by nlinarith)⟩
  have exists_square_parameter_configuration : ∀ j : ℕ, C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ C.X.R n (-Finsupp.single x (j : ℤ)) →
      coefficient_bound_of_algebraic_independence C n (Finsupp.single x (j : ℤ)) - coefficient_bound_of_algebraic_independence C n (Finsupp.single x ((j : ℤ) + 1)) ≤ ((n : ℝ) + j) * h :=
    fun j hj => hSU L Ω F t hB hg C x h hx n hn2 j hj
  have h_loc_19363 := weighted_lower_bound_sub_le (fun j : ℕ => coefficient_bound_of_algebraic_independence C n (Finsupp.single x (j : ℤ))) (fun j => ((n : ℝ) + j) * h)
    (k := k) (J := k + 2 * prime_matrix_condition_of_siegel_geometry Ω F) (by omega)
    (fun j hj => by
      have hj' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hj
      simpa using exists_square_parameter_configuration j (frame_ne_succ_vanishing intermediate_field_matrix_2 C.X x n j (by rw [hn]; nlinarith)))
    (fun j => by
      by_cases he : C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) = C.X.R n (-Finsupp.single x (j : ℤ))
      · simp only [coefficient_bound_of_algebraic_independence, Nat.cast_add, Nat.cast_one, he, sub_self, le_refl]
      · have hnj : (0 : ℝ) ≤ (n : ℝ) + j := by
          have : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
          positivity
        simpa using (exists_square_parameter_configuration j he).trans (mul_nonpos_of_nonneg_of_nonpos hnj hh))
  have h_le_8549 := coefficient_bound_single intermediate_field_matrix_2 h_arg_13256 hB C valuation_test_element x (k + 2 * prime_matrix_condition_of_siegel_geometry Ω F) (by push_cast; rw [hn]; nlinarith)
  simp only [Nat.cast_zero, Finsupp.single_zero] at h_loc_19363
  rw [h_le_8549, ← Finset.sum_mul, sum_range_add_const] at h_loc_19363
  have house_zero_2 : coefficient_bound_of_algebraic_independence C n 0 = weighted_subspace_height (C.ν n) (C.X.R n 0) := by simp [coefficient_bound_of_algebraic_independence]
  rw [house_zero_2, h_loc_8596] at h_loc_19363
  have hnR : (n : ℝ) = m + 1 := by rw [hn]; push_cast; ring
  have h_loc_23798 : (k : ℝ) = 2 * ((prime_matrix_condition_of_siegel_geometry Ω F : ℝ) - 1) * m - 1 := by exact_mod_cast hk
  rw [hnR, h_loc_23798] at h_loc_19363
  nlinarith [h_loc_19363]

end w_arith.IntermediateFieldIndependence_2.Height
