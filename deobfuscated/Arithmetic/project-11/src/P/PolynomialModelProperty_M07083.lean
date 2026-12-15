import P.EvalInitialPair_M02479
import P.PairingParameterEstimate_M71398
import P.IntLogEqLogAbs_M79108

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1 Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial Liouville

theorem polynomial_model_property : polynomial_reduction_condition_3 := by
  intro n d k K h e t₀ J₀ Q κ _ hG hN hC F hF h_loc_14120 x y hx hy hxy hxH h_loc_3987 hm hT
  by_contra hcon
  push_neg at hcon
  have hG' := hG
  obtain ⟨_, hh, polynomial_height_condition_holds_8, _, _, hhk, h_arg_4445, hdk, hκ, _, _⟩ := hG'
  have val_151 : 1 ≤ k := by omega
  have h_loc_12653 : d ≤ k := by omega
  have h_loc_23798 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
  have h_loc_2307 : ((K : ℝ) + e) ≤ k := by exact_mod_cast h_arg_4445
  have h_loc_5471 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast polynomial_height_condition_holds_8
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact h_loc_14120 (by simp [exists_partial_specialization_lift])
  have coefficient_norm_4 : 1 ≤ CompatibleTorsionAction F := PolynomialSubstitution_21.one_le_torsion_complexity hF0
  have h_le_2136 : 0 ≤ Real.log (CompatibleTorsionAction F) := Real.log_nonneg coefficient_norm_4
  obtain ⟨H, h_loc_20960⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← h_loc_20960] at hT hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have h_loc_17913 : H ≤ x := h_loc_20960 ▸ min_le_left _ _
  have h_mem_1209 : H ≤ y := h_loc_20960 ▸ min_le_right _ _
  have hle_101 : 1 ≤ H := h_loc_20960 ▸ le_min hx1 hy1
  have h_ne_zero_173 : 0 < H := by linarith
  have h_loc_13203 : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h_loc_20960, h2]
      nlinarith
    · rw [h_loc_20960, h2]
      exact h1
  have h_loc_2145 : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast h_loc_3987
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h_loc_20960, h2]
      exact h1
    · rw [h_loc_20960, h2]
      nlinarith
  obtain ⟨pairing_degree_bound_1, h_arg_4035⟩ : ∃ pairing_degree_bound_1 : ℝ, pairing_degree_bound_1 = Real.log H := ⟨_, rfl⟩
  rw [← h_arg_4035] at hT hcon
  unfold auxiliary_degree_bound at hT
  push_cast at hT
  have hA1 : (1 : ℝ) ≤ 1 + Real.log (CompatibleTorsionAction F) := by linarith
  have h_le_7483 : ((k : ℝ) + 1) ^ 2 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (J₀ : ℝ) + Q + 1 := by
      have h1 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      linarith
    exact le_mul_of_one_le_left (sq_nonneg _) this
  have h_le_3681 : (J₀ : ℝ) + Q + 1 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_right (by positivity) this
  have analytic_geometry : (0 : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by positivity
  have hCA : ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 ≤ pairing_degree_bound_1 := by
    have := mul_le_mul_of_nonneg_left hA1 analytic_geometry
    linarith
  have hJ₀ : (J₀ : ℝ) ≤ pairing_degree_bound_1 := by
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hQl : (Q : ℝ) * Real.log (CompatibleTorsionAction F) ≤ pairing_degree_bound_1 := by
    have h1 : (Q : ℝ) * Real.log (CompatibleTorsionAction F) ≤ ((J₀ : ℝ) + Q + 1) * (1 + Real.log (CompatibleTorsionAction F)) := by
      have h0 : (0 : ℝ) ≤ ((J₀ : ℝ) + 1) * (1 + Real.log (CompatibleTorsionAction F)) :=
        mul_nonneg (by positivity) (by linarith)
      have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have e : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (CompatibleTorsionAction F)) =
          Q * Real.log (CompatibleTorsionAction F) + (((J₀ : ℝ) + 1) * (1 + Real.log (CompatibleTorsionAction F)) + Q) := by ring
      rw [e]
      linarith
    have h2 : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (CompatibleTorsionAction F)) ≤
        ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 * (1 + Real.log (CompatibleTorsionAction F)) :=
      mul_le_mul_of_nonneg_right h_le_3681 (by linarith)
    linarith
  have h_le_3510 : (k : ℝ) * (1 + Real.log (CompatibleTorsionAction F)) ≤ pairing_degree_bound_1 := by
    have h1 : (k : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log (CompatibleTorsionAction F))
    linarith
  have h_le_515 : (k : ℝ) * k ≤ pairing_degree_bound_1 := by linarith
  have h_le_2902 : 1 ≤ pairing_degree_bound_1 := by
    have : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have h_lt_409 : 0 < pairing_degree_bound_1 := by linarith
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * pairing_degree_bound_1 := le_mul_of_one_le_right (by linarith) h_le_2902
  have h_le_7399 : 0 ≤ (d : ℝ) * pairing_degree_bound_1 := mul_nonneg has_matrix_derivative_at_ratio h_lt_409.le
  have h_le_598 : 0 ≤ κ * pairing_degree_bound_1 := mul_nonneg hκ h_lt_409.le
  have h_diff_61 : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have h_le_6259 : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → derivation_finset_prod v ≤ Real.log ((d : ℝ) + 2) +
      pairing_degree_bound_1 := by
    intro v hv1 h_mem_40
    have height_cons_one_le_sum : (0 : ℝ) < v := by linarith
    have h_ne_zero_1148 : v ≠ 0 := by exact_mod_cast height_cons_one_le_sum.ne'
    have has_deriv_at_linear_mul_difference : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [PolynomialSubstitution_21.Liouville.int_log_eq_log_abs h_ne_zero_1148, abs_of_pos height_cons_one_le_sum, h_arg_4035, ← Real.log_mul has_deriv_at_linear_mul_difference
        h_ne_zero_173.ne']
    exact Real.log_le_log height_cons_one_le_sum h_mem_40
  have h_loc_16378 : ∀ v : ℤ, H ≤ (v : ℝ) → pairing_degree_bound_1 ≤ derivation_finset_prod v := by
    intro v wed_100
    have height_cons_one_le_sum : (0 : ℝ) < v := by linarith
    have h_ne_zero_1148 : v ≠ 0 := by exact_mod_cast height_cons_one_le_sum.ne'
    rw [PolynomialSubstitution_21.Liouville.int_log_eq_log_abs h_ne_zero_1148, abs_of_pos height_cons_one_le_sum, h_arg_4035]
    exact Real.log_le_log h_ne_zero_173 wed_100
  have h_le_2154 := h_le_6259 x hx1 h_loc_13203
  have h_loc_8379 := h_le_6259 y hy1 h_loc_2145
  have h_loc_20574 := h_loc_16378 x h_loc_17913
  have h_loc_19888 := h_loc_16378 y h_mem_1209
  have h_loc_14113 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ pairing_degree_bound_1 := by
    have h1 : Real.log ((d : ℝ) + 2) ≤ k := by linarith
    have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h3 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ k * Real.log ((d : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right h_loc_2307 h2
    have h4 : (k : ℝ) * Real.log ((d : ℝ) + 2) ≤ k * k := mul_le_mul_of_nonneg_left h1 matrix_comparison_of_local_data.le
    linarith
  have hlm : derivation_finset_prod (exists_partial_specialization_lift F x y) = Real.log |(exists_partial_specialization_lift F x y : ℝ)| :=
      PolynomialSubstitution_21.Liouville.int_log_eq_log_abs hm
  have h_le_3802 : 0 ≤ derivation_finset_prod (exists_partial_specialization_lift F x y) := Real.log_nonneg (le_max_left _ _)
  rw [← hlm] at hcon
  obtain ⟨J, h_loc_12285⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * pairing_degree_bound_1 := ⟨_, rfl⟩
  have h_loc_16021 : 0 < J := by
    rw [h_loc_12285]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this h_lt_409
  have differential_compatibility_5 : J / 4 = ((d : ℝ) + 2) * pairing_degree_bound_1 := by rw [h_loc_12285]; ring
  have h_le_8776 : pairing_degree_bound_1 ≤ J := by rw [h_loc_12285]; linarith
  obtain ⟨lam, h_lt_94⟩ : ∃ lam : ℝ, lam = pairing_degree_bound_1 / J := ⟨_, rfl⟩
  obtain ⟨s, module_condition_of_valuation_and_aut⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [module_condition_of_valuation_and_aut]; positivity
  have h_le_6593 : 0 ≤ lam := by
    rw [h_lt_94]
    exact div_nonneg h_lt_409.le h_loc_16021.le
  obtain ⟨τ, h_diff_5⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => derivation_finset_prod (graph_coordinates F x y l) / J := ⟨_, rfl⟩
  have h_le_7537 : ∀ l, τ l * J = derivation_finset_prod (graph_coordinates F x y l) := fun l => by rw [h_diff_5, div_mul_cancel₀ _ h_loc_16021.ne']
  have h_le_4907 : ∀ l, 0 ≤ τ l := fun l => by
    rw [h_diff_5]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) h_loc_16021.le
  have h_loc_8439 : graph_coordinates F x y 0 = x := rfl
  have coordinate_height_bound_one : graph_coordinates F x y 1 = y := rfl
  have hz2 : graph_coordinates F x y 2 = exists_partial_specialization_lift F x y := rfl
  have hzJ : ∀ l, derivation_finset_prod (graph_coordinates F x y l) ≤ J / 4 := by
    intro l
    rw [differential_compatibility_5]
    fin_cases l
    · show derivation_finset_prod x ≤ _
      linarith
    · show derivation_finset_prod y ≤ _
      linarith
    · show derivation_finset_prod (exists_partial_specialization_lift F x y) ≤ _
      linarith
  have height_ratio_le : ∀ a c : ℝ, a ≤ c * pairing_degree_bound_1 → a / J ≤ c * lam := fun a c h => by
    rw [h_lt_94, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h h_loc_16021.le
  have exists_bounded_automorphy_factor_1 : Real.log ((d : ℝ) + 2) ≤ s * pairing_degree_bound_1 := by
    rw [module_condition_of_valuation_and_aut, one_div, inv_mul_eq_div, le_div_iff₀ (show (0 : ℝ) < (K : ℝ) + e by linarith)]
    linarith
  obtain ⟨D, hD0, h_loc_19869, h_loc_9999⟩ := hN F hF h_loc_14120
  have first_period_eq : x * y * D ≠ 0 := mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hD0
  have h_loc_3483 : derivation_finset_prod (x * y * D) ≤ k * J := by
    have h1 := PolynomialSubstitution_21.Liouville.product_size_le_add (x * y) D
    have h2 := PolynomialSubstitution_21.Liouville.product_size_le_add x y
    have h_loc_23448 : (1 : ℝ) ≤ k := by exact_mod_cast val_151
    have h3 : J ≤ (k : ℝ) * J := le_mul_of_one_le_left h_loc_16021.le h_loc_23448
    linarith
  have h_loc_487 : ∀ l, τ l = derivation_finset_prod (graph_coordinates F x y l) / J := fun l => by rw [h_diff_5]
  obtain ⟨p, hp, h_loc_18412, hkp, h_mem_816⟩ := hC J (graph_coordinates F x y) (lift_binary_equation F) initial_or_shifted_pair (initial_degree_pair K (3 * h)) τ
    (initial_tail_weight (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))) (x * y * D)
    (by linarith)
    (fun l => ⟨(h_le_7537 l).ge, le_of_mul_le_mul_right (by rw [h_le_7537 l]; linarith [hzJ l]) h_loc_16021⟩)
    (fun i => ⟨lift_binary_equation_height hF.1 h_loc_12653 val_151 coefficient_norm_4 (hQl.trans h_le_8776) i, eval_graph_lift_zero F x y
        i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · obtain ⟨h_ne_zero_669, h_arg_2550⟩ := pairing_parameter_estimate_1 hG h_lt_409 h_loc_19888 h_loc_12285 h_lt_94 module_condition_of_valuation_and_aut
        refine ⟨fun f => ⟨initial_or_shifted_pair_negligible_height val_151 h_loc_16021.le 0 f, ?_, ?_, ?_⟩, ?_, h_ne_zero_669, ?_⟩
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · rw [eval_initial_pair]
          fin_cases f
          · exact hy
          · exact one_pos
        · rw [eval_initial_pair]
          fin_cases f
          · exact hzJ 1
          · show derivation_finset_prod 1 ≤ J / 4
            rw [PolynomialSubstitution_21.Liouville.integer_derivation_eq_zero (by norm_num)]
            positivity
        · intro f f' hff
          rw [eval_initial_pair, eval_initial_pair]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact isCoprime_one_right |
              exact isCoprime_one_left
        · rw [Fin.sum_univ_two, eval_initial_pair, eval_initial_pair]
          show _ ≤ ((K : ℕ) : ℝ) * (derivation_finset_prod y / J) + ((0 : ℕ) : ℝ) * (derivation_finset_prod 1 / J)
          rw [Nat.cast_zero, zero_mul, add_zero]
          exact h_arg_2550
      · obtain ⟨h_loc_14981, h_arg_4662⟩ := pairing_degree_estimate hG h_lt_409 h_loc_20574 h_loc_19888 h_loc_12285 h_lt_94 module_condition_of_valuation_and_aut
        refine ⟨fun f => ⟨initial_or_shifted_pair_negligible_height val_151 h_loc_16021.le (0 + 1) f, ?_, ?_, ?_⟩, ?_, h_loc_14981, ?_⟩
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · rw [eval_shifted_pair]
          fin_cases f
          · exact hx
          · exact hy
        · rw [eval_shifted_pair]
          fin_cases f
          · exact hzJ 0
          · exact hzJ 1
        · intro f f' hff
          rw [eval_shifted_pair, eval_shifted_pair]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact hxy | exact hxy.symm
        · rw [Fin.sum_univ_two, eval_shifted_pair, eval_shifted_pair]
          exact h_arg_4662
      · omega)
    first_period_eq h_loc_3483
  have h_le_367 : τ 0 ≤ (1 + s) * lam := by
    rw [h_loc_487 0]
    exact height_ratio_le _ _ (by rw [h_loc_8439]; linarith)
  have h_loc_18371 : τ 1 ≤ (1 + s) * lam := by
    rw [h_loc_487 1]
    exact height_ratio_le _ _ (by rw [coordinate_height_bound_one]; linarith)
  have h_le_6863 : τ 2 ≤ ((d : ℝ) * (1 + s) - κ) * lam := by
    rw [h_loc_487 2]
    refine height_ratio_le _ _ ?_
    rw [hz2]
    have := mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio hs0) h_lt_409.le
    linarith
  obtain ⟨P, hP, h_ne_107⟩ := h_loc_9999 x y hx hy hxy hm p hp hkp h_loc_18412 lam s τ h_le_6593 hs0 (h_le_4907 0) h_le_367 (h_le_4907 1)
      h_loc_18371 (h_le_4907 2) h_le_6863
  exact h_ne_107 (h_mem_816 P hP)

end ExplicitBounds_1.PolynomialGrowthBounds
