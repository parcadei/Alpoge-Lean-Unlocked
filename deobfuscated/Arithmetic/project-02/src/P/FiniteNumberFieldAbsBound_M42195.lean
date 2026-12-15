import P.IsDedekindOrder_M64888
import P.ValuationSubmoduleCondition_M79141
import P.NumberFieldCountingEstimate_M79033

noncomputable section

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.valued_extension_condition Module NumberField DynamicalSetting_1
open scoped Classical

theorem finite_number_field_abs_bound : ideal_norm_of_absolute_value_extension := by
  intro ValuationDegreeRules
  have h_loc_4938 := ValuationDegreeRules.plain
  have lattice_period_condition_holds := ValuationDegreeRules.rel
  have h_loc_13394 := ValuationDegreeRules.finite_place_sum_bound
  obtain ⟨c₀, scaled_matrix_product_expansion, h_loc_12862⟩ := ideal_norm_of_absolute_value_extension.number_field_finite_set_condition_3
  refine ⟨fun d => 2 + |c₀ d|, by fun_prop, fun d => ?_⟩
  obtain ⟨CA, h_loc_4856, hCA⟩ := h_loc_12862 d
  refine ⟨2 + |CA|, by rw [h_loc_4856], by positivity, ?_⟩
  intro F _ _ _ hd ι _ S t κ hS
  obtain ⟨P⟩ := h_loc_13394 F
  have h_diff_61 : 0 ≤ algebraic_dependence_over_tower F := (h_loc_4938 F).2.2.2.1
  set k : FinitePlace F → ℕ := fun l => ⌊κ l / Real.log (P.p l)⌋₊ + 1 with hk
  set Q : ℕ := ∏ l ∈ S, P.p l ^ k l with hQ
  have h_ne_zero_368 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (P.prime l).ne_zero
  have hQF : (Q : F) ≠ 0 := Nat.cast_ne_zero.2 h_ne_zero_368
  have h_lt_421 : ∀ l : FinitePlace F, 0 < l (Q : F) := fun l => FinitePlace.pos_iff.2 hQF
  have hQl : ∀ l ∈ S, l (Q : F) < Real.exp (-κ l) := by
    intro l hl
    have hsplit : l (Q : F) =
        l ((P.p l : F) ^ k l) * ∏ l' ∈ S.erase l, l ((P.p l' : F) ^ k l') := by
      rw [hQ, Nat.cast_prod, map_prod, ← Finset.mul_prod_erase S _ hl]
      push_cast
      rfl
    rw [hsplit]
    have h_mem_588 : ∏ l' ∈ S.erase l, l ((P.p l' : F) ^ k l') ≤ 1 := by
      refine Finset.prod_le_one₀ (fun _ _ => by positivity) (fun l' _ => ?_)
      rw [map_pow]
      exact pow_le_one₀ (by positivity) (finite_abs_bound.nat_cast_le_one_of_nonarchimedean_2 l _)
    calc _ ≤ l ((P.p l : F) ^ k l) * 1 := mul_le_mul_of_nonneg_left h_mem_588 (by positivity)
      _ = _ := mul_one _
      _ < _ := (finite_abs_bound.prime_power_exp_bounds P l (κ l) (hS l hl).1).1
  have hT : ∀ i, ∀ l ∈ S, l ((Q : F) * t l i) ≤ 1 := by
    intro i l hl
    rw [map_mul]
    calc l (Q : F) * l (t l i) ≤ Real.exp (-κ l) * Real.exp (κ l) :=
          mul_le_mul (hQl l hl).le ((hS l hl).2 i) (by positivity) (by positivity)
      _ = 1 := by rw [← Real.exp_add]; simp
  choose z' h_loc_14061 h_arg_7600 h_arg_1183 using fun i =>
    hCA F hd S (fun l => (Q : F) * t l i) (Q ^ 2) (pow_ne_zero 2 h_ne_zero_368) (hT i)
  refine ⟨fun i => z' i / Q, ?_, ?_⟩
  · intro l hl i
    have he : z' i / Q - t l i = (z' i - Q * t l i) / Q := by field_simp
    rw [he, map_div₀, div_lt_iff₀ (h_lt_421 l)]
    have h1 := h_arg_7600 i l hl
    push_cast at h1
    rw [map_pow] at h1
    calc l (z' i - Q * t l i) ≤ l (Q : F) ^ 2 := h1
      _ = l (Q : F) * l (Q : F) := sq _
      _ < Real.exp (-κ l) * l (Q : F) := mul_lt_mul_of_pos_right (hQl l hl) (h_lt_421 l)
  · set n : ℝ := (finrank ℚ F : ℝ) with hn
    have hnpos : 0 < n := by rw [hn]; exact_mod_cast Module.finrank_pos
    set a : Option ι → F := fun o => o.elim 1 (fun i => z' i / Q) with ha
    set w : Option ι → F := fun o => o.elim (Q : F) z' with hw
    have haw : a = (Q : F)⁻¹ • w := by
      funext o
      cases o with
      | none => simp [a, w, hQF]
      | some i => simp [a, w, div_eq_inv_mul]
    have hw0 : w ≠ 0 := fun h => hQF (by simpa [w] using congrFun h none)
    have height_linear_forms_le : (fun o => up (a o)) = fun o : Option ι => o.elim 1 (fun i => up (z' i / Q)) := by
      funext o
      cases o <;> simp [a, up]
    have hrel := lattice_period_condition_holds F (Option ι) a
    rw [height_linear_forms_le] at hrel
    have h_loc_19600 : ht (fun i => up (z' i / (Q : F))) = Height.logHeight w / n := by
      have h_loc_20566 : Height.logHeight a = Height.logHeight w := by
        rw [haw, Height.logHeight_eq_log_mulHeight, Height.mulHeight_smul_eq_mulHeight _
          (inv_ne_zero hQF), ← Height.logHeight_eq_log_mulHeight]
      rw [ht, ← h_loc_20566, hrel, ← hn, mul_div_cancel_left₀ _ hnpos.ne']
    set B : ℝ := (Q : ℝ) ^ 2 * Real.exp (|CA| * (algebraic_dependence_over_tower F + 1)) with hB
    have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h_ne_zero_368
    have number_field_polynomial_4 : 1 ≤ Real.exp (|CA| * (algebraic_dependence_over_tower F + 1)) := Real.one_le_exp (by positivity)
    have h_lt_849 : 0 < B := by positivity
    have hwB : Height.logHeight w ≤ n * Real.log B := by
      refine finite_abs_bound.num_100 w hw0 B h_lt_849 (fun l o => ?_) (fun v o => ?_)
      · cases o with
        | none => exact finite_abs_bound.nat_cast_le_one_of_nonarchimedean_2 l Q
        | some i => exact h_loc_14061 i l
      · cases o with
        | none =>
          show v (Q : F) ≤ B
          rw [finite_abs_bound.infinite_place_nat_cast_6]
          nlinarith
        | some i =>
          show v (z' i) ≤ B
          refine (h_arg_1183 i v).trans ?_
          push_cast
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_right (le_abs_self CA) (by linarith))) (by nlinarith [h_loc_3705])
    have h_loc_2990 : Real.log Q ≤ ∑ l ∈ S, (κ l + sum_sq_norm_inner_matrix_mul_vec_eq l) := by
      rw [hQ, Nat.cast_prod, Real.log_prod (fun l _ => by simp [(P.prime l).ne_zero])]
      refine Finset.sum_le_sum fun l hl => ?_
      push_cast
      rw [Real.log_pow]
      exact (finite_abs_bound.prime_power_exp_bounds P l (κ l) (hS l hl).1).2
    have hsum : 0 ≤ ∑ l ∈ S, (κ l + sum_sq_norm_inner_matrix_mul_vec_eq l) := by
      refine Finset.sum_nonneg fun l hl => ?_
      have hp1 : (1 : ℝ) < P.p l := by exact_mod_cast (P.prime l).one_lt
      linarith [(hS l hl).1, P.le l, Real.log_pos hp1]
    have h_le_7457 : Real.log B = 2 * Real.log Q + |CA| * (algebraic_dependence_over_tower F + 1) := by
      rw [hB, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
      push_cast
      ring
    rw [h_loc_19600, div_le_iff₀ hnpos]
    have hfin : Real.log B ≤ (2 + |CA|) * (∑ l ∈ S, (κ l + sum_sq_norm_inner_matrix_mul_vec_eq l) + algebraic_dependence_over_tower F + 1) := by
      rw [h_le_7457]
      nlinarith [abs_nonneg CA, mul_nonneg (abs_nonneg CA) hsum]
    calc Height.logHeight w ≤ n * Real.log B := hwB
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hfin hnpos.le

end w_arith.EffectiveForm_1
