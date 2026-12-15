import P.CoordinateSumEqPeriodSum_M55893
import P.PolynomialCostLeIterate_M99654

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {M : ℕ}

private theorem five_le_of_matrix_bound (hM : matrix_dimension_bound_1 g ≤ M) : 5 ≤ M := by
  have h₁ : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
  have h₂ := Nat.factorial_pos (g + 2)
  unfold matrix_dimension_bound_1 at hM
  nlinarith

private theorem exp_decay_mul_square_lt_one (hM : matrix_dimension_bound_1 g ≤ M) : Real.exp (-((g + 2) * M)) * (6 * M ^ 2) < 1 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast five_le_of_matrix_bound hM
  have h₁ := Real.pow_div_factorial_le_exp (2 * M : ℝ) (by positivity) 3
  have h₂ : Real.exp (2 * M) ≤ Real.exp ((g + 2) * M) :=
    Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
  norm_num [Nat.factorial] at h₁
  nlinarith [mul_pos (show (0 : ℝ) < M ^ 2 by positivity) (show (0 : ℝ) < 2 * M - 9 by linarith)]

private theorem exp_decay_lt_half (hM : matrix_dimension_bound_1 g ≤ M) : Real.exp (-((g + 2) * M)) < 1 / 2 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast five_le_of_matrix_bound hM
  have := exp_decay_mul_square_lt_one hM
  nlinarith [Real.exp_pos (-((g + 2 : ℝ) * M)), mul_self_nonneg (M - 5 : ℝ),
    mul_pos (Real.exp_pos (-((g + 2 : ℝ) * M))) (show (0 : ℝ) < 6 * M ^ 2 - 2 by nlinarith)]

private theorem plane_coordinates_one_eq_theta (h : Ω.IsSymm) (a : V (Fin g)) : (plane_curve_coordinates Ω a fun _ => 1) = EvenAutomorphicFunctionConditions Ω a :=
  (glued_residue_eq_plane_coordinates a none).symm.trans (glued_value_none h a)

private theorem Med_100.analytic_weight_rigidity (h : Med_100 Ω) (hM : matrix_dimension_bound_1 g ≤ M) {p : (Fin g → ℝ) → ℂ} (hp : analytic_weight_condition_2 p)
    {c : ℂ} (k : ∀ b : FiniteRelationWitnesses (Fin g) M, plane_curve_coordinates Ω (field_range_le_of_ratios_generate b) p = c * plane_curve_coordinates Ω (field_range_le_of_ratios_generate b) fun _ => 1) {m : Fin g → ℤ}
    (hm : ∀ i, |m i| ≤ 2) : ‖p (fun i => m i / M) - c‖ ≤ Real.exp (-((g + 2) * M)) * (1 + ‖c‖) := by
  have core_condition_22 := five_le_of_matrix_bound hM
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by omega]
  obtain ⟨u, -, hu⟩ := coordinate_sum_eq_period_sum (N := M) (by omega) (0 : V (Fin g)) m
  have one : analytic_weight_condition_2 fun _ : Fin g → ℝ => 1 := analytic_weight_option none
  have e₁ := hu Ω _ p h.exists_field_extension_of_integral hp
  have e₂ := hu Ω _ _ h.exists_field_extension_of_integral one
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at e₁ e₂
  have wed_100 (i) : |(m i : ℝ) / M| ≤ 2 / M := by
    rw [abs_div, abs_of_pos m0]
    gcongr
    exact_mod_cast hm i
  have b₁ := h.period_sum_error_le hM wed_100 hp 0
  have b₂ := h.period_sum_error_le hM wed_100 one 0
  have e : period_matrix_sum M Ω 0 (fun i => m i / M) p = c * period_matrix_sum M Ω 0 (fun i => m i / M) fun _ => 1 := by
    rw [← e₁, ← e₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [k, mul_left_comm]
  have period_function_space : 0 < ‖theta_phase_1 Ω 0 fun i => m i / M‖ := norm_pos_iff.2 (ex_ne_zero_2 _)
  rw [e] at b₁
  generalize period_matrix_sum M Ω 0 (fun i => m i / M) (fun _ => 1) = S at b₁ b₂
  generalize (theta_phase_1 Ω 0 fun i => m i / M) = G at b₁ b₂ period_function_space
  refine le_of_mul_le_mul_right ?_ period_function_space
  calc _ = ‖c * (S - 1 * G) - (c * S - p (fun i => m i / M) * G)‖ := by
        rw [← norm_mul]
        congr 1
        ring
    _ ≤ ‖c‖ * (Real.exp (-((g + 2) * M)) * ‖G‖) + Real.exp (-((g + 2) * M)) * ‖G‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ b₁)
        rw [norm_mul]
        gcongr
    _ = _ := by ring

private theorem Med_100.quadratic_form_scaling (h : Med_100 Ω) (hM : matrix_dimension_bound_1 g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) (d : ∀ i j, ‖D i j‖ ≤ 1) {c : ℂ} (k : ∀ b : FiniteRelationWitnesses (Fin g) M,
      plane_curve_coordinates Ω (field_range_le_of_ratios_generate b) (fun x => complex_of_rooted_direction_system x ⬝ᵥ D *ᵥ complex_of_rooted_direction_system x) = c * plane_curve_coordinates Ω (field_range_le_of_ratios_generate b) fun _ => 1) (i j : Fin g) : ‖D i j‖ < 1 := by
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by have := five_le_of_matrix_bound hM; omega]
  have hδ := exp_decay_lt_half hM
  have prime_measure_eq_3 := exp_decay_mul_square_lt_one hM
  have δ0 := Real.exp_pos (-((g + 2 : ℝ) * M))
  have key := fun m => h.analytic_weight_rigidity hM (valuation_quadratic_form d) k (m := m)
  generalize Real.exp (-((g + 2 : ℝ) * M)) = δ at hδ prime_measure_eq_3 δ0 key
  have c0 : ‖c‖ ≤ δ * (1 + ‖c‖) := by simpa [complex_of_rooted_direction_system, dotProduct] using key 0 (by simp)
  have c1 : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c]
  have bound (m : Fin g → ℤ) (hm : ∀ i, |m i| ≤ 2) :
      ‖(fun i => (m i : ℂ)) ⬝ᵥ D *ᵥ fun i => (m i : ℂ)‖ ≤ 4 * δ * M ^ 2 := by
    have e : complex_of_rooted_direction_system (fun i => (m i : ℝ) / M) = (M : ℂ)⁻¹ • fun i => (m i : ℂ) := by
      funext i
      simp [complex_of_rooted_direction_system, div_eq_inv_mul]
    have := (norm_le_norm_sub_add _ c).trans (add_le_add (key m hm) c0)
    rw [e, mulVec_smul, dotProduct_smul, smul_dotProduct, norm_smul, norm_smul, norm_inv, norm_natCast,
      inv_mul_le_iff₀ m0, inv_mul_le_iff₀ m0] at this
    refine this.trans ?_
    nlinarith [mul_nonneg (mul_pos δ0 (pow_pos m0 2)).le (sub_nonneg.2 c1)]
  have cast (l : Fin g) : (fun i => ((Pi.single l 1 : Fin g → ℤ) i : ℂ)) = Pi.single l 1 := by
    funext i
    simp [Pi.single_apply]
  have small (l i : Fin g) : |(Pi.single l 1 : Fin g → ℤ) i| ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  have diag (l : Fin g) : ‖D l l‖ ≤ 4 * δ * M ^ 2 := by
    simpa [cast] using bound (Pi.single l 1) fun i => (small l i).trans one_le_two
  have off : ‖D i i + D j j + 2 * D i j‖ ≤ 4 * δ * M ^ 2 := by
    have := bound (Pi.single i 1 + Pi.single j 1) fun l =>
      (abs_add_le _ _).trans ((add_le_add (small i l) (small j l)).trans_eq one_add_one_eq_two)
    have e : (fun l => ((Pi.single i 1 + Pi.single j 1 : Fin g → ℤ) l : ℂ)) = Pi.single i 1 + Pi.single j 1 := by
      rw [← cast, ← cast]
      funext l
      simp
    rw [e] at this
    convert this using 2
    simp [mulVec_add, hD.apply i j]
    ring
  have two : ‖2 * D i j‖ ≤ ‖D i i + D j j + 2 * D i j‖ + ‖D i i‖ + ‖D j j‖ := by
    refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _))
    congr 1
    ring
  rw [norm_mul, Complex.norm_ofNat] at two
  linarith [diag i, diag j]

theorem Med_100.exists_theta_norm_ge_half_1 (h : Med_100 Ω) (hM : matrix_dimension_bound_1 g ≤ M) :
    ∃ b : FiniteRelationWitnesses (Fin g) M, 1 / 2 ≤ ‖EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b)‖ := by
  by_contra! n
  have core_condition_22 := five_le_of_matrix_bound hM
  obtain ⟨u, u1, hu⟩ := coordinate_sum_eq_period_sum (N := M) (by omega) (0 : V (Fin g)) 0
  have one : analytic_weight_condition_2 fun _ : Fin g → ℝ => 1 := analytic_weight_option none
  have e := hu Ω _ _ h.exists_field_extension_of_integral one
  have b := h.period_sum_error_le hM (v := fun _ => 0) (fun _ => by rw [abs_zero]; positivity) one 0
  have G : theta_phase_1 Ω 0 (fun _ => 0) = 1 := by simp [theta_phase_1, complex_of_rooted_direction_system, dotProduct, ex_zero_3]
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, zero_div, plane_coordinates_one_eq_theta h.symm] at e
  rw [← e, G, mul_one, norm_one, mul_one] at b
  have s : ‖∑ b, u b * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b)‖ ≤ (∑ b, ‖u b‖) * (1 / 2) := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_mul]
    gcongr
    exact (n b).le
  have t := norm_sub_norm_le 1 (∑ b, u b * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b))
  rw [norm_one, norm_sub_rev] at t
  linarith [exp_decay_lt_half hM]

theorem Med_100.symmetric_matrix_rigidity (h : Med_100 Ω) (hM : matrix_dimension_bound_1 g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ} (k : ∀ b : FiniteRelationWitnesses (Fin g) M,
      plane_curve_coordinates Ω (field_range_le_of_ratios_generate b) (fun x => complex_of_rooted_direction_system x ⬝ᵥ D *ᵥ complex_of_rooted_direction_system x) = c * plane_curve_coordinates Ω (field_range_le_of_ratios_generate b) fun _ => 1) : D = 0 := by
  by_contra n
  obtain ⟨i₀, j₀, n⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra! z
    exact n (Matrix.ext z)
  have : Nonempty (Fin g × Fin g) := ⟨(i₀, j₀)⟩
  obtain ⟨⟨i, j⟩, homogeneous_relation_matrix⟩ := Finite.exists_max fun p : Fin g × Fin g => ‖D p.1 p.2‖
  have tendsto_inv_pow_at_top_zero : 0 < ‖D i j‖ := (norm_pos_iff.2 n).trans_le (homogeneous_relation_matrix (i₀, j₀))
  have nm (s t) : ‖((D i j)⁻¹ • D) s t‖ = ‖D i j‖⁻¹ * ‖D s t‖ := by simp
  have := h.quadratic_form_scaling hM (hD.smul (D i j)⁻¹) (c := (D i j)⁻¹ * c)
    (fun s t => by rw [nm, inv_mul_le_one₀ tendsto_inv_pow_at_top_zero]; exact homogeneous_relation_matrix (s, t)) (fun b => by
      rw [mul_assoc, ← k]
      simp only [plane_curve_coordinates_eq_tsum, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc, tsum_mul_left]) i j
  rw [nm, inv_mul_cancel₀ tendsto_inv_pow_at_top_zero.ne'] at this
  exact this.false

theorem Med_100.period_variation_of_differentiability (h : Med_100 Ω) (hM : matrix_dimension_bound_1 g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ}
    (k : ∀ b : FiniteRelationWitnesses (Fin g) M, HasDerivAt (fun t : ℂ => EvenAutomorphicFunctionConditions (Ω + t • D) (field_range_le_of_ratios_generate b)) (c * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b)) 0) : D = 0 := by
  have h_loc_21154 : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  refine h.symmetric_matrix_rigidity hM hD (c := (Real.pi * I)⁻¹ * c) fun b => ?_
  have d := has_deriv_at_theta_series h.exi_130.2 D (field_range_le_of_ratios_generate b)
  simp only [fun t : ℂ => glued_value_none (h.symm.add (hD.smul t)) (field_range_le_of_ratios_generate b)] at d
  have e (l : Fin g → ℤ) : (complex_of_rooted_direction_system fun i => (l i : ℝ) + (field_range_le_of_ratios_generate b).1 i) = exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l := by
    funext i
    simp [complex_of_rooted_direction_system, exists_uniform_model_threshold]
  rw [plane_coordinates_one_eq_theta h.symm, mul_assoc, ← d.unique (k b), inv_mul_cancel_left₀ h_loc_21154, plane_curve_coordinates_eq_tsum]
  simp only [e]

end NumberFieldEmbeddings_1
