import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

namespace valuation_polynomial_condition_3

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (hC : Bou_101) (P : Place_1 k F)
include hC

theorem place_val_zero : P.val (0 : F) = 0 :=
  P.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (c := 0) (Or.inl (by simp))

theorem local_coeff_zero (z : F) (j : ℤ) : P.exists_nonzero_coeff_expansion z j 0 = 0 := by
  have hr : ∀ m, P.exists_extension_of_bounded_punctured z 0 m = 0 := by
    intro m
    induction m with
    | zero => simp [Place_1.exists_extension_of_bounded_punctured]
    | succ m ih => simp [Place_1.exists_extension_of_bounded_punctured, ih, place_val_zero hC P]
  unfold Place_1.exists_nonzero_coeff_expansion
  split_ifs
  · rfl
  · rw [hr, place_val_zero hC P]

theorem order_ge_of_coeffs_vanish {z g : F} {m : ℤ} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (h : ∀ i < m, P.exists_nonzero_coeff_expansion z i g = 0) : P.finrank_le_sum_local_contributions m g := by
  by_cases hg : g = 0
  · exact Or.inl hg
  refine Or.inr ?_
  by_contra hlt
  push Not at hlt
  exact (hC.field_algebra_condition_21 k F P z g hz hg).2 (h _ hlt)

theorem expansion_coeff_eq_zero_of_lt {z g : F} {m i : ℤ} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (hg : P.finrank_le_sum_local_contributions m g) (hi : i < m) : P.exists_nonzero_coeff_expansion z i g = 0 := by
  by_cases h0 : g = 0
  · rw [h0]; exact local_coeff_zero hC P z i
  · exact (hC.field_algebra_condition_21 k F P z g hz h0).1 i (lt_of_lt_of_le hi ((P.filtration_iff_le_valuation h0).1 hg))

end valuation_polynomial_condition_3

open valuation_polynomial_condition_3 in
theorem finite_valuation_polynomial_bound_3 : polynomial_valuation_condition_28 := by
  intro hC k F _ _ _ _ X P z hz
  have hilbert_function_bounds : ∀ (d : Derivation ℤ k k) a, CompatibleReductionLift d a →
      (∀ e ≤ (1 : ℤ), P.finrank_le_sum_local_contributions e (a z) → ∀ n f, P.finrank_le_sum_local_contributions n f → P.finrank_le_sum_local_contributions (n + e - 1) (a f)) ∧
      (P.finrank_le_sum_local_contributions 0 (a z) → ∀ f, P.finrank_le_sum_local_contributions 0 f → P.finrank_le_sum_local_contributions 0 (a f)) ∧
      (a z ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le (a z) = 0 → ∀ f, P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 → a f ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (a f) = P.valuation_pow_degree_le_of_total_degree_le f - 1) := by
    intro d a hl
    have h_le_1681 := hC.field_finset_condition k F P z a d hz hl
    have hi : ∀ e ≤ (1 : ℤ), P.finrank_le_sum_local_contributions e (a z) → ∀ n f, P.finrank_le_sum_local_contributions n f → P.finrank_le_sum_local_contributions (n + e - 1) (a f) := by
      intro e he hae n f hf
      apply order_ge_of_coeffs_vanish hC P hz
      intro i hi
      rw [h_le_1681.2 f i, expansion_coeff_eq_zero_of_lt hC P hz hf (show i < n by omega), map_zero, zero_add]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Icc] at hj
      by_cases h_loc_21498 : a z = 0
      · rw [h_loc_21498, local_coeff_zero hC P, zero_mul, zero_mul]
      · have hj' : e ≤ j := ((P.filtration_iff_le_valuation h_loc_21498).1 hae).trans hj.1
        rw [expansion_coeff_eq_zero_of_lt hC P hz hf (show i - j + 1 < n by omega), mul_zero]
    refine ⟨hi, ?_, ?_⟩
    · intro h0 f hf
      have := h_le_1681.1.2 ((hC.field_algebra_condition_4 k F P _).2 h0)
      exact (hC.field_algebra_condition_4 k F P _).1 (this f ((hC.field_algebra_condition_4 k F P f).2 hf))
    · intro h_loc_21498 h_loc_11950 f hf
      have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => hf (by rw [h, P.valuation_eq_exp_neg_order])
      have : CharZero k := IsCurveFunctionField.field_identity_eq (k := k) (F := F)
      have hc : P.exists_nonzero_coeff_expansion z (P.valuation_pow_degree_le_of_total_degree_le f - 1) (a f) ≠ 0 := by
        rw [h_le_1681.2 f (P.valuation_pow_degree_le_of_total_degree_le f - 1), expansion_coeff_eq_zero_of_lt hC P hz ((P.filtration_iff_le_valuation eq_zero_of_rat_mul_integral).2 le_rfl) (by omega), map_zero, zero_add,
          h_loc_11950, show P.valuation_pow_degree_le_of_total_degree_le f - 1 + 1 - P.valuation_pow_degree_le_of_total_degree_le f = 0 by ring, Finset.Icc_self, Finset.sum_singleton,
          show P.valuation_pow_degree_le_of_total_degree_le f - 1 - 0 + 1 = P.valuation_pow_degree_le_of_total_degree_le f by ring]
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
        · have := (hC.field_algebra_condition_21 k F P z (a z) hz h_loc_21498).2
          rwa [h_loc_11950] at this
        · exact_mod_cast hf
        · exact (hC.field_algebra_condition_21 k F P z f hz eq_zero_of_rat_mul_integral).2
      have eva_108 : a f ≠ 0 := fun h => hc (by rw [h, local_coeff_zero hC P])
      refine ⟨eva_108, le_antisymm ?_ ?_⟩
      · by_contra hlt
        push Not at hlt
        exact hc (expansion_coeff_eq_zero_of_lt hC P hz ((P.filtration_iff_le_valuation eva_108).2 le_rfl) hlt)
      · have h1 := hi 0 (by norm_num) (Or.inr (by rw [h_loc_11950])) (P.valuation_pow_degree_le_of_total_degree_le f) f ((P.filtration_iff_le_valuation eq_zero_of_rat_mul_integral).2 le_rfl)
        have := (P.filtration_iff_le_valuation eva_108).1 h1
        omega
  refine ⟨hilbert_function_bounds, fun f hf => ?_⟩
  set δ : Derivation k F F := (X.D z)⁻¹ • X.D with h_arg_13908
  have hDz := X.deriv_ne_zero_of_order_one_1 hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 P hz
  have h_loc_873 : δ z = 1 := by
    rw [h_arg_13908, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hDz]
  obtain ⟨h1, h2, h3⟩ := hilbert_function_bounds 0 _ (restrict_scalars_lifts_zero δ)
  have hR : ∀ g, (δ.restrictScalars ℤ) g = δ g := fun _ => rfl
  simp only [hR] at h1 h2 h3
  have h_loc_8439 : P.finrank_le_sum_local_contributions 0 (δ z) := by rw [h_loc_873]; exact Or.inr (by rw [P.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6])
  have hreg : ∀ (j : ℕ) g, P.finrank_le_sum_local_contributions 0 g → P.finrank_le_sum_local_contributions 0 (δ^[j] g) := by
    intro j
    induction j with
    | zero => intro g hg; simpa using hg
    | succ j ih =>
      intro g hg
      rw [Function.iterate_succ_apply']
      exact h2 h_loc_8439 _ (ih g hg)
  have h_loc_3218 : ∀ (m : ℤ) g, P.finrank_le_sum_local_contributions m g → P.finrank_le_sum_local_contributions (m - 1) (δ g) := fun m g hg => by
    simpa using h1 0 (by norm_num) h_loc_8439 m g hg
  have h_loc_22401 : ∀ g, P.valuation_pow_degree_le_of_total_degree_le g ≠ 0 → δ g ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (δ g) = P.valuation_pow_degree_le_of_total_degree_le g - 1 :=
    h3 (by rw [h_loc_873]; exact one_ne_zero) (by rw [h_loc_873, P.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6])
  refine ⟨fun j => hreg j f hf, fun n => ⟨fun hn j hj => ?_, ?_⟩⟩
  · have exists_strip_exp_power : ∀ j : ℕ, P.finrank_le_sum_local_contributions ((n : ℤ) - j) (δ^[j] f) := by
      intro j
      induction j with
      | zero => simpa using hn
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have := h_loc_3218 _ _ ih
        push_cast
        rwa [sub_sub] at this
    apply P.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
    rw [map_zero, sub_zero]
    exact P.place_order_antitone (by omega) (exists_strip_exp_power j)
  · induction n generalizing f with
    | zero => intro _; simpa using hf
    | succ n ih =>
      intro h
      have hn : P.finrank_le_sum_local_contributions n f := ih f hf (fun j hj => h j (by omega))
      by_cases eq_zero_of_rat_mul_integral : f = 0
      · exact Or.inl eq_zero_of_rat_mul_integral
      rw [P.filtration_iff_le_valuation eq_zero_of_rat_mul_integral] at hn ⊢
      by_contra hlt
      push Not at hlt
      have heq : P.valuation_pow_degree_le_of_total_degree_le f = n := by push_cast at hlt; omega
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have wed_100 : P.val f = 0 := by simpa using h 0 (by omega)
        have := P.sub_residue_mem_next hC.field_extension_condition_31      hf
        rw [wed_100, map_zero, sub_zero, P.filtration_iff_le_valuation eq_zero_of_rat_mul_integral] at this
        omega
      · obtain ⟨eva_108, h_loc_11950⟩ := h_loc_22401 f (by omega)
        have h_le_1979 := ih (δ f) (h2 h_loc_8439 f hf) (fun j hj => by
          rw [← Function.iterate_succ_apply]; exact h (j + 1) (by omega))
        have := (P.filtration_iff_le_valuation eva_108).1 h_le_1979
        omega

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
