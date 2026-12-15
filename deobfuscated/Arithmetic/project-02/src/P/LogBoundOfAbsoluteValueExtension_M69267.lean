import P.IsDedekindOrder_M64888
import P.ModularFamilyDiscriminantBound_M13551

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem.PrimeDegreeBounds

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial EffectiveForm_1
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

theorem log_bound_of_absolute_value_extension (hP : AbsoluteValueExtensionLaws) : ideal_contraction_condition := by
  refine ⟨fun p => 4 * (p : ℝ) ^ 2 + 1, by fun_prop, fun N₀ => ⟨4 * N₀ ^ 2 + 1, rfl, ?_⟩⟩
  intro E _ _ _ s hs b hb
  set H := ht fun i => up (b i) with hH
  have H0 : 0 ≤ H :=
    (hP.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have h_mem_1670 : ∀ i : Fin s, Height.logHeight₁ (b i) ≤ finrank ℚ E * H :=
    fun i => hP.part.2 E (Fin s) b i
  have hc : ∀ p : Fin s × Fin s,
      Height.logHeight₁ (b p.1 - b p.2) ≤ finrank ℚ E * (Real.log 2 + 2 * H) := by
    intro p
    have h1 := Height.logHeight₁_sub_le (b p.1) (b p.2)
    rw [NumberField.totalWeight_eq_finrank] at h1
    have := h_mem_1670 p.1
    have := h_mem_1670 p.2
    nlinarith
  let d : InfinitePlace E → Fin s × Fin s → ℝ := fun v p => v (b p.1 - b p.2)
  have d0 : ∀ v p, 0 ≤ d v p := fun v p => show 0 ≤ v.1 _ from v.1.nonneg _
  have finrank_rat_cast_pos : ∀ v (p : Fin s × Fin s), p.2 ≠ p.1 → 0 < d v p := fun v p h =>
    InfinitePlace.pos_iff.2 (sub_ne_zero.2 fun e => h (hb e).symm)
  let f : InfinitePlace E → Fin s × Fin s → ℝ := fun v p =>
    if p.2 = p.1 then 1 else min 1 (d v p)
  have pair_eq_code_of_equality : ∀ v p, 0 < f v p := by
    intro v p
    simp only [f]
    split_ifs with h
    · exact one_pos
    · exact lt_min one_pos (finrank_rat_cast_pos v p h)
  have f1 : ∀ v p, f v p ≤ 1 := by
    intro v p
    simp only [f]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have h_loc_1454 : ∀ v p, -Real.log (f v p) = Real.posLog (v ((b p.1 - b p.2)⁻¹)) := by
    intro v p
    simp only [f]
    split_ifs with h
    · rw [h, sub_self, inv_zero, map_zero]
      simp
    · rw [map_inv₀]
      exact exists_uniform_place_bound_3.neg_log_min (finrank_rat_cast_pos v p h)
  let r : InfinitePlace E → ℝ := fun v => ∏ p, f v p
  let R : InfinitePlace E → ℝ := fun v => 1 + ∑ p, d v p
  have tendsto_inv_pow_at_top_zero : ∀ v, 0 < r v := fun v => Finset.prod_pos fun p _ => pair_eq_code_of_equality v p
  have r1 : ∀ v, r v ≤ 1 := fun v =>
    Finset.prod_le_one₀ (fun p _ => (pair_eq_code_of_equality v p).le) fun p _ => f1 v p
  have maximal_valuation_difference : ∀ v, 1 ≤ R v := fun v =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => d0 v p)
  refine ⟨r, R, fun v => ⟨(r1 v).trans (maximal_valuation_difference v), tendsto_inv_pow_at_top_zero v, fun i j hij => ⟨?_, ?_⟩⟩, ?_⟩
  · calc r v ≤ f v (i, j) :=
          exists_uniform_place_bound_3.prod_le_factor _ (fun p => (pair_eq_code_of_equality v p).le) (f1 v) (i, j)
      _ ≤ v (b i - b j) := by
          show (if j = i then (1 : ℝ) else min 1 (v (b i - b j))) ≤ _
          simp only [hij, ↓reduceIte]
          exact min_le_right _ _
  · exact (Finset.single_le_sum (fun p _ => d0 v p) (Finset.mem_univ (i, j))).trans
      (le_add_of_nonneg_left zero_le_one)
  · have key : ∀ v : InfinitePlace E, Real.log (R v / r v) ≤
        Real.log 2 + Real.log ((s : ℝ) * s) +
          ∑ p : Fin s × Fin s,
            (Real.posLog (v (b p.1 - b p.2)) + Real.posLog (v ((b p.1 - b p.2)⁻¹))) := by
      intro v
      have hR : Real.log (R v) ≤
          Real.log 2 + Real.log ((s : ℝ) * s) +
            ∑ p : Fin s × Fin s, Real.posLog (v (b p.1 - b p.2)) := by
        rw [← Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith [maximal_valuation_difference v])]; exact maximal_valuation_difference v)]
        show Real.posLog (1 + ∑ p, d v p) ≤ _
        have h1 := Real.posLog_add (x := 1) (y := ∑ p, d v p)
        have h2 := Real.posLog_sum Finset.univ (d v)
        simp only [Real.posLog_one, add_zero, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin] at h1 h2
        push_cast at h2
        linarith
      have hr : Real.log (r v) = -∑ p : Fin s × Fin s, Real.posLog (v ((b p.1 - b p.2)⁻¹)) := by
        rw [Real.log_prod fun p _ => (pair_eq_code_of_equality v p).ne', ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← h_loc_1454 v p, neg_neg]
      rw [Real.log_div (by linarith [maximal_valuation_difference v]) (tendsto_inv_pow_at_top_zero v).ne', hr, Finset.sum_add_distrib]
      linarith
    have h_loc_2456 : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    set g : InfinitePlace E → Fin s × Fin s → ℝ := fun v p =>
      Real.posLog (v (b p.1 - b p.2)) + Real.posLog (v ((b p.1 - b p.2)⁻¹)) with hg
    set a0 : ℝ := Real.log 2 + Real.log ((s : ℝ) * s) with ha0
    have e1 : ∑ v : InfinitePlace E, (v.mult : ℝ) * (a0 + ∑ p, g v p) =
        finrank ℚ E * a0 + ∑ p, ∑ v : InfinitePlace E, (v.mult : ℝ) * g v p := by
      rw [Finset.sum_comm, ← h_loc_2456, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [mul_add, Finset.mul_sum]
    have e2 : ∑ p : Fin s × Fin s, ∑ v : InfinitePlace E, (v.mult : ℝ) * g v p ≤
        ∑ p : Fin s × Fin s, 2 * (finrank ℚ E * (Real.log 2 + 2 * H)) :=
      Finset.sum_le_sum fun p _ =>
        (exists_uniform_place_bound_3.sum_pos_log_le_twice_height (b p.1 - b p.2)).trans (by linarith [hc p])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul] at e2
    push_cast at e2
    have step : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (R v / r v) ≤
        ∑ v : InfinitePlace E, (v.mult : ℝ) * (a0 + ∑ p, g v p) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (key v) (Nat.cast_nonneg _)
    have hs' : (s : ℝ) ≤ N₀ := by exact_mod_cast hs
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have hss : (s : ℝ) * s ≤ (N₀ : ℝ) ^ 2 := by nlinarith
    have h_loc_23497 : Real.log ((s : ℝ) * s) ≤ (s : ℝ) * s := Real.log_le_self (by positivity)
    have exc_100 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
      linarith
    have h_le_6659 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have exists_weighted_homogeneous_monic_relation : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
    have combine_arithmetic_bounds : a0 + (s : ℝ) * s * (2 * (Real.log 2 + 2 * H)) ≤ (4 * N₀ ^ 2 + 1) * (H + 1) := by
      rw [ha0]
      have : (s : ℝ) * s * H ≤ (N₀ : ℝ) ^ 2 * H := mul_le_mul_of_nonneg_right hss H0
      have : (s : ℝ) * s * Real.log 2 ≤ (N₀ : ℝ) ^ 2 * 1 :=
        mul_le_mul hss exc_100 h_le_6659 (by positivity)
      nlinarith
    calc ∑ v, (v.mult : ℝ) * Real.log (R v / r v)
        ≤ finrank ℚ E * a0 + (s : ℝ) * s * (2 * (finrank ℚ E * (Real.log 2 + 2 * H))) := by
          linarith
      _ = finrank ℚ E * (a0 + (s : ℝ) * s * (2 * (Real.log 2 + 2 * H))) := by ring
      _ ≤ finrank ℚ E * ((4 * N₀ ^ 2 + 1) * (H + 1)) := mul_le_mul_of_nonneg_left combine_arithmetic_bounds exists_weighted_homogeneous_monic_relation
      _ = _ := by ring

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem.PrimeDegreeBounds
