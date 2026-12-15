import P.TowerMonotone_M45007
import P.ValuationMonomialLtComparison_M48334
import P.EffectiveFormBoundMono_M69394

noncomputable section
namespace w_arith.FieldPointFunctor
open NumberField Height MvPolynomial Module w_arith.V w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.EffectiveForm_1 (Exceptional_1)
open AbcStatement_1 (tower_1)

private theorem le_tower (h x : ℕ) : x ≤ tower_1 h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (Nat.lt_two_pow_self).le

private theorem recursive_log_height_estimate (E : ℕ → ℕ) (hQ : polynomial_log_height_bound E) {g n B : ℕ} (hn : n ≤ g) (h_le_7478 : g + 2 ≤ B)
    (h_loc_9518 : E ((g + 2) ^ 2) ≤ B) (F : Type) [Field F] [NumberField F] (hT₀ : 0 ≤ recursive_complexity_bound (E ((g + 2) ^ 2)) F)
    (hB : 2 * Real.log (n + 1) + 2 * recursive_complexity_bound (E ((g + 2) ^ 2)) F ≤ recursive_complexity_bound B F) (x : Fin n → F) :
    Exceptional_1 B x ∨ logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), AffineRatioCover.log_residue_norm w) +
      finrank ℚ F * recursive_complexity_bound B F := by
  by_cases hz : ∃ k, fueter_polya_assertion.valuation_monomial_lt_comparison x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, fueter_polya_assertion.one_add_sum_var_ne_zero id, fueter_polya_assertion.bounded_one_add_sum_vars (by omega) id, ?_⟩
      simpa [fueter_polya_assertion.valuation_monomial_lt_comparison] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, fueter_polya_assertion.degree_coeff_bound_variable (by omega) i, by simpa [fueter_polya_assertion.valuation_monomial_lt_comparison] using hk⟩
  push Not at hz
  have hQ' := hQ ((g + 2) ^ 2) (Fin n) Empty (Option (Fin n)) (fun e => e.elim)
    (fun k => k.elim (1 + ∑ i, X (Sum.inl i)) fun i => X (Sum.inl i)) (fun _ => 1)
    (by simp; nlinarith) (fun e => e.elim)
    (fun k => by
      cases k with
      | none => exact ⟨fueter_polya_assertion.bounded_one_add_sum_vars (by nlinarith) _, fueter_polya_assertion.bounded_of_variable_or_constant _⟩
      | some i => exact ⟨fueter_polya_assertion.degree_coeff_bound_variable (by nlinarith) _, fueter_polya_assertion.bounded_of_variable_or_constant _⟩)
    F (Sum.elim x fun e => e.elim) (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim)
    (fueter_polya_assertion.valuation_monomial_lt_comparison x) fueter_polya_assertion.augmented_coordinate_entry
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun k => by cases k <;> simp [fueter_polya_assertion.valuation_monomial_lt_comparison])
    (fun s k => by
      cases k with
      | none => simp [fueter_polya_assertion.augmented_coordinate_entry, Fintype.sum_sum_type, pderiv_X, Pi.single_apply, Finset.filter_eq']
      | some i => simp [fueter_polya_assertion.augmented_coordinate_entry, pderiv_X, Pi.single_apply])
  rcases hQ' with hE | szp_100
  · left
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hE
    exact ⟨H, h_ne_zero_173, fueter_polya_assertion.effective_form_bound_mono h_loc_24104 (by omega), h_loc_17913⟩
  right
  obtain ⟨a, b, ha, hb, hei_109⟩ := fueter_polya_assertion.exists_finite_derivation_family x hz
  have height_linear_forms_le := szp_100 a b ha hb
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at height_linear_forms_le
  set Y := logHeight (Fin.cons 1 x : Fin (n + 1) → F)
  set N := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), AffineRatioCover.log_residue_norm w
  set d := finrank ℚ F
  set T₀ := recursive_complexity_bound (E ((g + 2) ^ 2)) F
  set T := recursive_complexity_bound B F
  have hY : 0 ≤ Y := logHeight_nonneg _
  have hN : 0 ≤ N := finsum_nonneg fun w => finsum_nonneg fun _ => fueter_polya_assertion.log_residue_norm_nonneg w
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * Y := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => fueter_polya_assertion.log_height_coord_le_cons x i
  have hc := fueter_polya_assertion.log_height_cons_one_le_1 x
  set α : ℝ := 1 / ((((g + 2) ^ 2 : ℕ) : ℝ) + 1) with h_loc_7181
  have hα0 : 0 ≤ α := one_div_nonneg.2 (by positivity)
  have h_le_4205 : α * n ≤ 1 / (g + 2) := by
    have hng : (n : ℝ) * (g + 2) ≤ (((g + 2) ^ 2 : ℕ) : ℝ) + 1 := by
      have : n * (g + 2) ≤ (g + 2) ^ 2 + 1 := by nlinarith
      exact_mod_cast this
    rw [h_loc_7181, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h_le_481 : α * ∑ i, logHeight₁ (x i) ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_le_4205 hY)
  have hle_124 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set K : ℝ := d * Real.log (n + 1) + d * T₀ with h_loc_10744
  have hK0 : 0 ≤ K := by positivity
  have h_le_5877 : Y - 1 / (g + 2) * Y ≤ N + K := by
    have := hc
    linarith
  have h_le_5311 : Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + K) := by
    have local_valuation_transfer_of_variable_family : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [local_valuation_transfer_of_variable_family]
    exact mul_le_mul_of_nonneg_left h_le_5877 (by positivity)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ d * T := by
    have hg1 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ = d * (2 * Real.log (n + 1) + 2 * T₀) := by rw [h_loc_10744]; ring
      _ ≤ d * T := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg d)
  nlinarith

theorem number_field_valuation_of_dimension_bound : uniform_growth_of_height_and_specialization := by
  intro hS h_mem_2440 hF g n hn F _ _ x
  beta_reduce
  have h_loc_2432 := fueter_polya_assertion.tower_growth_bound g
  have h_le_7478 : g + 2 ≤ tower_1 3 (10 ^ 26 * (g + 1) ^ 30) := by
    refine le_trans ?_ (le_tower 3 _)
    calc g + 2 ≤ 1 * (g + 1) ^ 30 + 1 * (g + 1) ^ 30 := by
          have := Nat.le_self_pow (by norm_num : 30 ≠ 0) (g + 1); omega
      _ ≤ 10 ^ 26 * (g + 1) ^ 30 := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
  have hT₀ : 0 ≤ recursive_complexity_bound (tower_1 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) F := by
    obtain ⟨-, h⟩ := hS F
    obtain ⟨h1, h2, -⟩ := h (tower_1 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1)
    rw [h2]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact recursive_log_height_estimate (fun g => tower_1 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1) (h_mem_2440 hS _ hF) hn h_le_7478
    (by omega) F hT₀ (fueter_polya_assertion.tower_complexity_bound hS hn F) x

end w_arith.FieldPointFunctor
