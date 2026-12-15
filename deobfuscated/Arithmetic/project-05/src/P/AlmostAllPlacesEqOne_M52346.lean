module
public import P.FieldValuedPoint_M53298

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open NumberField Height w_arith.V

private theorem almost_all_places_eq_one {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra eva_108
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi eva_108))

theorem finite_place_coordinate_estimate_1 {F B κ η : Type} [Field F] [NumberField F] [Finite B] [Finite η]
    (y : η → F) (i₀ : η) (hy : y i₀ ≠ 0) (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) (h_ne_28 : ∀ v, j (a v) ≠ 0) (h_loc_6251 : ∀ w, j (b w) ≠ 0)
    (hunit : ∀ (w : FinitePlace F) t, w (u (b w) t) = 1) (local_bracket_compatibility : InfinitePlace F → ℝ)
    (h_arg_5600 : ∀ v, 1 ≤ local_bracket_compatibility v) (h_le_8262 : ∀ (v : InfinitePlace F) i, v (y i) ≤ local_bracket_compatibility v * v (j (a v)))
    (padic_matrix_set_transform : FinitePlace F → ℝ) (h_arg_13421 : ∀ w, 1 ≤ padic_matrix_set_transform w) (hlo_134 : (Function.mulSupport padic_matrix_set_transform).Finite)
    (h_le_5319 : ∀ (w : FinitePlace F) i, w (y i) ≤ padic_matrix_set_transform w * w (j (b w))) :
    logHeight y ≤
      adelic_height j u a b + ∑ v, (v.mult : ℝ) * Real.log (local_bracket_compatibility v) + ∑ᶠ w, Real.log (padic_matrix_set_transform w) := by
  classical
  have := Fintype.ofFinite η
  have : Nonempty η := ⟨i₀⟩
  obtain ⟨T1, pol_110⟩ := almost_all_places_eq_one y
  obtain ⟨adjoint_translation_formula, polynomial_relation_iff⟩ := almost_all_places_eq_one j
  set T := T1 ∪ adjoint_translation_formula ∪ hlo_134.toFinset with hT
  have h_le_8034 : ∀ w ∉ T, w ∉ T1 := fun w hw h => hw (by simp [hT, h])
  have h_loc_21978 : ∀ w ∉ T, w ∉ adjoint_translation_formula := fun w hw h => hw (by simp [hT, h])
  have h_loc_15197 : ∀ w ∉ T, padic_matrix_set_transform w = 1 := fun w hw => by
    by_contra h
    exact hw (by simp [hT, h])
  have hy0 : y ≠ 0 := fun h0 => hy (congrFun h0 i₀)
  have h_loc_15839 : ∀ v : InfinitePlace F, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le ((InfinitePlace.pos_iff (w := v)).2 hy)
      (le_ciSup (f := fun i => v (y i)) (Finite.bddAbove_range _) i₀)
  have h_loc_1073 : ∀ w : FinitePlace F, 0 < ⨆ i, w (y i) := fun w =>
    lt_of_lt_of_le ((FinitePlace.pos_iff (w := w)).2 hy)
      (le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀)
  have hinf : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) ≤
      v.mult * Real.log (v (j (a v))) + v.mult * Real.log (local_bracket_compatibility v) := fun v => by
    have hj := (InfinitePlace.pos_iff (w := v)).2 (h_ne_28 v)
    have hK : 0 < local_bracket_compatibility v := lt_of_lt_of_le zero_lt_one (h_arg_5600 v)
    rw [← mul_add, ← Real.log_mul hj.ne' hK.ne']
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (h_loc_15839 v) ?_) (Nat.cast_nonneg _)
    rw [mul_comm]
    exact ciSup_le (h_le_8262 v)
  have hfin : ∀ w : FinitePlace F,
      Real.log (⨆ i, w (y i)) ≤ Real.log (w (j (b w))) + Real.log (padic_matrix_set_transform w) := fun w => by
    have hj := (FinitePlace.pos_iff (w := w)).2 (h_loc_6251 w)
    have hK : 0 < padic_matrix_set_transform w := lt_of_lt_of_le zero_lt_one (h_arg_13421 w)
    rw [← Real.log_mul hj.ne' hK.ne']
    refine Real.log_le_log (h_loc_1073 w) ?_
    rw [mul_comm]
    exact ciSup_le (h_le_5319 w)
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw => by
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [pol_110 w (h_le_8034 w hw) i hi]
    · rw [← pol_110 w (h_le_8034 w hw) i₀ hy]
      exact le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀
  have h_loc_1914 : ∀ w ∉ T, w (j (b w)) = 1 := fun w hw => polynomial_relation_iff w (h_loc_21978 w hw) _ (h_loc_6251 w)
  have hH : logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
    rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
      finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
        by_contra h_mem_1890
        exact hw (hout w h_mem_1890))]
    have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
      Finset.prod_pos fun v _ => pow_pos (h_loc_15839 v) _
    have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => h_loc_1073 w
    rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (h_loc_15839 v) _).ne'),
      Real.log_prod (fun w _ => (h_loc_1073 w).ne')]
    simp only [Real.log_pow]
  have hS : adelic_height j u a b = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) +
      ∑ w ∈ T, Real.log (w (j (b w))) := by
    have hz : ∀ w : FinitePlace F, (if ∃ t, w (u (b w) t) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) = 0 := fun w => by simp [hunit w]
    simp only [adelic_height, hz, sub_zero]
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_mem_1890
      exact hw (by simp only [h_loc_1914 w h_mem_1890, Real.log_one]))]
  have hK : ∑ᶠ w, Real.log (padic_matrix_set_transform w) = ∑ w ∈ T, Real.log (padic_matrix_set_transform w) :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_mem_1890
      exact hw (by simp only [h_loc_15197 w h_mem_1890, Real.log_one]))
  have hA := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
  have hB := Finset.sum_le_sum fun w (_ : w ∈ T) => hfin w
  rw [Finset.sum_add_distrib] at hA hB
  rw [hH, hS, hK]
  linarith

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
