import P.NumberFieldCoordinateConditions_M09847
import P.LocalizedIndicatorWeightSubEq_M02111

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

namespace height_comparison_of_coordinate_bounds

theorem bound_of_disjoint_prime_supports (v : AbsoluteValue base_field ℝ) (wed_100 : IsNonarchimedean v) {ι : Type} (s : Finset ι) (f : ι → base_field)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, v (f i) ≤ t) : v (∑ i ∈ s, f i) ≤ t := by
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (wed_100 _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem monomial_circuit_mul {s : ℕ} (b u : Fin s → base_field) (c : base_field) (π : Fin s × Fin s) :
    arithmetic_function_family_of_intertwining b (fun i => c * u i) π = c * arithmetic_function_family_of_intertwining b u π := by
  unfold arithmetic_function_family_of_intertwining; ring

theorem trace_bound_mul_left {K : Type} [Field K] [Algebra base_field K] (X : Frame base_field K) {s : ℕ} (b u : Fin s → base_field) (c : base_field)
    (η : K) : exi_114 X b (fun i => c * u i) η = c * exi_114 X b u η := by
  unfold exi_114; rw [Finset.mul_sum]; congr 1; funext i; ring

theorem divided_difference_bound {s : ℕ} (v : AbsoluteValue base_field ℝ) (b : Fin s → base_field) (hb : Function.Injective b) (w : Fin s → base_field)
    (p : base_field) (hr : ∀ i j l, j ≠ i → l ≠ i → v (b i - b j) = v (b i - b l) →
      v (p * (arithmetic_function_family_of_intertwining b w (i, j) - arithmetic_function_family_of_intertwining b w (i, l))) < 1) :
    ∀ i j l, v (b i - b j) = v (b i - b l) →
      v (arithmetic_function_family_of_intertwining b (fun t => p * w t) (i, j) - arithmetic_function_family_of_intertwining b (fun t => p * w t) (i, l)) < 1 := by
  intro i j l h
  rw [monomial_circuit_mul, monomial_circuit_mul, ← mul_sub]
  by_cases hj : j = i
  · have hl : l = i := by
      by_contra hl
      have h0 : v (b i - b l) = 0 := by rw [← h, hj, sub_self, map_zero]
      exact hl (hb (sub_eq_zero.1 (v.eq_zero.1 h0))).symm
    rw [hj, hl, sub_self, mul_zero, map_zero]; exact one_pos
  · by_cases hl : l = i
    · have h0 : v (b i - b j) = 0 := by rw [h, hl, sub_self, map_zero]
      exact absurd (hb (sub_eq_zero.1 (v.eq_zero.1 h0))).symm hj
    · exact hr i j l hj hl h

end height_comparison_of_coordinate_bounds

theorem absolute_value_normalization : height_comparison_of_coordinate_bounds := by
  intro V hPL h_inj_100 intermediate_field_matrix_2 hCF F K _ _ _ _ _ _ n C P X s r N g ν n₀ n₁ b u h_arg_11872 G q v β l hP hM hn₀ hn₁ hA wed_100 hq hlq h_mem_2016 hG
  have h_ne_zero_795 : ∀ x, v x = (β x : ℝ) := fun x => congrFun wed_100 x
  have hna : IsNonarchimedean v := hA.1
  have height_linear_forms_le : up q ≠ 0 := (_root_.map_ne_zero _).2 hq
  have h_lt_138 : β (up q) < 1 := by
    have := (hA.valuation_comparison_of_uniformizer q).2 hlq
    rw [h_ne_zero_795] at this; exact_mod_cast this
  have hp0 : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (P.prime l).ne_zero
  have uniformizer_ne_zero_1 : P.π l ≠ 0 := fun h => by
    have := P.localized_indicator_weight_sub_eq l; rw [h, map_zero] at this; exact lt_irrefl _ this
  have hB : 0 < v (up (P.π l / P.p l)) := v.pos ((_root_.map_ne_zero _).2 (div_ne_zero uniformizer_ne_zero_1 hp0))
  have hvp : 0 < v (up ((P.p l : ℕ) : F)) := v.pos ((_root_.map_ne_zero _).2 hp0)
  have polynomial_support_condition_holds_4 := hM.fin v hna (P.p l) (P.prime l) (hA.lt_one_of_frame_bound (P.lt l))
  have h_loc_24474 := (hPL v s r b u).2.2 hna (P.p l) (P.prime l).ne_zero polynomial_support_condition_holds_4
  have hsub : ∀ φ ∈ homogeneous_relations_of_aeval_kernel v X n₀ n₁ G (up q) ν,
      φ ∈ X.R 2 0 ∧ ∀ i, {ρ | 0 < ρ ∧ 1 ≤ integral_and_residue_independent (hom_100 β) X b 2 φ (b i) ρ}.Finite := by
    intro φ hφ
    exact intermediate_field_matrix_2 K X s b hP.branch β g ν n₀ n₁ G (up q) hn₀ hn₁ h_lt_138 hG φ (by rw [← wed_100]; exact hφ)
  refine ⟨height_linear_forms_le, fun w hw => ?_, fun η' complex_coordinates a => ?_⟩
  · rw [wed_100]; exact hG.mab_100 w hw
  · rw [Real.exp_log hB]
    have h_loc_13417 := (hsub _ complex_coordinates).1
    obtain ⟨m, c, q', hq', rfl⟩ := hCF F K n C X g ν n₀ n₁ G q v l hP.rat hA h_mem_2016 η' complex_coordinates
    obtain ⟨ξ, hξ⟩ := (V.field_algebra_condition_14 base_field K X s b hP.branch).1 (u a)
    rw [← hξ _ h_loc_13417, map_sum]
    refine height_comparison_of_coordinate_bounds.bound_of_disjoint_prime_supports v hna _ _ hB.le (fun i _ => ?_)
    obtain ⟨h_le_389, hgs⟩ := hsub _ (hq' i).1.1
    rw [map_smul, smul_eq_mul, map_mul, hξ _ h_le_389]
    obtain ⟨d, hd⟩ := h_inj_100 F K n C X s N b (u a) hP (fun γ i j h => hM.modular_action_equivariance γ i j h a) (q' i) h_le_389 (hq' i).1.2
    have hlt := V.finite_valuation_condition_7 base_field K X s b hP.branch β (q' i) h_le_389 (fun t => ((P.p l : ℕ) : base_field) * u a t) hgs
      (fun π => by
        rw [height_comparison_of_coordinate_bounds.monomial_circuit_mul]
        have := h_loc_24474.2 a π
        rw [h_ne_zero_795] at this; exact_mod_cast this)
      (fun i' j l' h => by
        have := height_comparison_of_coordinate_bounds.divided_difference_bound v b hP.points.inj (u a) _ (polynomial_support_condition_holds_4.ratio a) i' j l'
          (by rw [h_ne_zero_795, h_ne_zero_795]; exact_mod_cast h)
        rw [h_ne_zero_795] at this; exact_mod_cast this)
    rw [height_comparison_of_coordinate_bounds.trace_bound_mul_left, ← hd] at hlt
    have hv' : v (((P.p l : ℕ) : base_field) * up d) < 1 := by rw [h_ne_zero_795]; exact_mod_cast hlt
    have e1 : ((P.p l : ℕ) : base_field) * up d = up (((P.p l : ℕ) : F) * d) := by
      unfold up; rw [map_mul, map_natCast]
    have exists_normalized_moment_derivative : v (up d) ≤ v (up (P.π l / P.p l)) := by
      have e2 : v (up (P.π l / P.p l)) = v (up (P.π l)) / v (up ((P.p l : ℕ) : F)) := by
        unfold up; rw [map_div₀, map_div₀]
      rw [e2, le_div_iff₀ hvp, mul_comm]
      calc v (up ((P.p l : ℕ) : F)) * v (up d) = v (up (((P.p l : ℕ) : F) * d)) := by
            unfold up; rw [map_mul, map_mul]
        _ ≤ v (up (P.π l)) := (hA.valuation_le_iff_inv_mul_mem_comap _ _).2 (P.top l _ ((hA.valuation_comparison_of_uniformizer _).1 (by rw [← e1]; exact hv')))
    rw [← hd]
    calc v (c i) * v (up d) ≤ 1 * v (up (P.π l / P.p l)) := mul_le_mul (hq' i).2 exists_normalized_moment_derivative (v.nonneg _) zero_le_one
      _ = _ := one_mul _

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
