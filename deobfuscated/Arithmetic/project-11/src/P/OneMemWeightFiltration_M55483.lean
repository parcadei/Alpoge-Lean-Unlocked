import P.ExistsChartForParameterFiber_M53904

open MvPolynomial
namespace w_arith.witt_lift_polynomial_condition
open Ari_102.Pri_101.PolynomialElimination_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem mem_weighted_exponent_of_le {P : Pol_101 K (exponent_vector 2 (m + 1))} {v : Fin 3} {e : ℕ} {g g' : ℝ}
    (hP : P ∈ weighted_exponent_subspace p K m v e g) (hg : g' ≤ g) : P ∈ weighted_exponent_subspace p K m v e g' :=
  mem_iff_derivative_eval_bounds.2 fun I => (mem_restrictSupport_iff _).2 fun _ ha =>
    (sub_le_sub_right hg _).trans ((mem_restrictSupport_iff _).1 (mem_iff_derivative_eval_bounds.1 hP I) ha)

private theorem weighted_exponent_mem_of_nonpos (P : Pol_101 K (exponent_vector 2 (m + 1))) {v : Fin 3} {e : ℕ} {g : ℝ}
    (hg : g ≤ 0) : P ∈ weighted_exponent_subspace p K m v e g :=
  mem_iff_derivative_eval_bounds.2 fun I => (mem_restrictSupport_iff _).2 fun _ _ =>
    (sub_nonpos.2 (hg.trans (mul_nonneg (by positivity)
      (degree_nonneg_of_effective (fun _ => zero_le_one) I)))).trans (by positivity)

private theorem one_mem_weight_filtration_2 {ω : Fin 2 → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 : Pol_101 K (exponent_vector 2 (m + 1))) ∈ weight_filtration_1 p _ K ω γ := by
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [support_one, Finset.mem_singleton] at ha
  subst ha
  simpa [finrank_adjoin_le_card_of_galois_labels] using hγ

private theorem modular_polynomial_list_bound {l : ℕ} (hl : l < 3) (k : ℕ) :
    translated_modular_norm.polynomial_list_bound 4 l k (degree_parameter l) := by
  intro p _ K _ _ _ r _ _
  refine ⟨1, 0, one_ne_zero, isHomogeneous_one _ _, Nat.zero_le _, ?_⟩
  rw [map_one]
  refine Submodule.subset_span ⟨1, mem_joint_weight_filtration_iff.2 ⟨fun i => one_mem_weight_filtration_2 (by positivity),
    fun v e he _ => weighted_exponent_mem_of_nonpos _ ?_⟩, 1, one_mem_weight_filtration_2 (by simp), (mul_one 1).symm⟩
  have hl' : (l : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hl
  have lie_bracket_eq_zero_of_ne : (1 : ℝ) ≤ e := by exact_mod_cast he
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  push_cast
  nlinarith

theorem polynomial_specialization_theorem_1 : reduction_polynomial_generation_condition := by
  intro log_terms_le_fractional_powers aux elim l
  by_cases hl : l < 3
  · exact modular_polynomial_list_bound hl _
  obtain ⟨h, rfl⟩ : ∃ h, l = h + 3 := ⟨l - 3, by omega⟩
  have h_loc_13610 : pow_four_half_size_sub_one (h + 3) = 2 ^ h := by simp [pow_four_half_size_sub_one]
  intro p _ K _ _ _ r hr hκ
  unfold degree_parameter at hκ
  rw [h_loc_13610] at hκ ⊢
  generalize ht : 2 * (2 ^ h + 1) ^ 2 = t
  have ten_101 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have h_le_4709 : 5 ≤ t := by rw [← ht]; nlinarith
  have h_loc_2028 := log_terms_le_fractional_powers h t h_le_4709
  have eval_weighted_homogeneous_smul_1 : (0 : ℝ) < 4 * t / Real.log 2 := by
    have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    exact div_pos (by positivity) (Real.log_pos one_lt_two)
  obtain ⟨P, hP0, hPN, hPdeg, h_loc_2047⟩ := aux p K (2 ^ h) _ _ _ _ eval_weighted_homogeneous_smul_1 ten_101 (by omega) h_loc_2028
  have hN : 8 * t * (h + 3) + 17 * t = growth_index_2 (h + 3) := by
    rw [growth_index_2, h_loc_13610, ← ht]; ring
  rw [hN] at hPN
  obtain ⟨f, δ, eq_zero_of_rat_mul_integral, hf, hδ, h_loc_13933⟩ := elim p K 2 (2 ^ h) (growth_index_2 (h + 3)) P _
    (Nat.succ_le_of_lt (by unfold growth_index_2; positivity)) hκ hP0 hPN le_rfl
  refine ⟨f, δ, eq_zero_of_rat_mul_integral, hf, hδ, Submodule.span_mono ?_
    (exists_filtered_derivative_representation hPN (homogeneous_transform_mem (fun _ => Nat.succ_pos _) hf) h_loc_13933)⟩
  rintro _ ⟨I, h_arg_14283, A, hA, rfl⟩
  refine ⟨_, mem_joint_weight_filtration_iff.2 ⟨fun j => ?_, fun v e he torsion_points_modular_matrix_property => ?_⟩, A, hA, rfl⟩
  ·
    have h_loc_11879 := derivative_mem_weight_filtration_2 I (hPdeg j)
    have hI0 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {j}) I :=
      degree_nonneg_of_effective (fun l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num) I
    refine mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h_loc_11879 a ha).trans ?_
    have hsub : ((8 * t * (h + 3) + 17 * t : ℕ) : ℝ) - ((4 * t * (h + 3) : ℕ) : ℝ) - (t : ℝ) =
        ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * (((h + 3 : ℕ) : ℝ) + ((4 : ℕ) : ℝ)) := by
      subst ht; push_cast; ring
    linarith
  · have hp : ¬ p ∣ e := Nat.not_dvd_of_pos_of_lt he (torsion_points_modular_matrix_property.trans_lt hr)
    refine mem_weighted_exponent_of_le (filtered_coefficient_weight_bound (h_loc_2047 v e hp) I) ?_
    have hD : ((4 * t * (h + 3) : ℕ) : ℝ) =
        ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * ((h + 3 : ℕ) : ℝ) := by
      subst ht; push_cast; ring
    have h_loc_20097 : ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) = 8 * (((2 ^ h : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast; ring
    have hx : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast ten_101
    have hI0 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := degree_nonneg_of_effective (fun _ => zero_le_one) I
    have h_le_8212 : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ 4 * ((2 ^ h : ℕ) : ℝ) + 3 := by
      push_cast at h_arg_14283 ⊢
      linarith
    have lie_bracket_eq_zero_of_ne : (1 : ℝ) ≤ e := by exact_mod_cast he
    rw [hD, h_loc_20097, Nat.cast_ofNat]
    set x : ℝ := ((2 ^ h : ℕ) : ℝ)
    have h_le_3117 : ((e : ℝ) + x + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ ((e : ℝ) * (x + 2)) * (4 * (x + 1)) :=
      mul_le_mul (by nlinarith) (by linarith) hI0 (by positivity)
    have h_mem_588 : 0 ≤ (e : ℝ) * ((x + 1) * (7 * x + 6)) := by positivity
    linarith

end w_arith.witt_lift_polynomial_condition
