module
public import P.HomogeneousRelationOrGradientHeightBou_M28860
public import P.LogHeightEqSumOfUnitsOutside_M19130

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open Finset NumberField Height Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses w_arith.V.ValuationIntegralityCriterion NumberFieldPolynomials_2 System
  NumberFieldMatrices AbsoluteValueBounds

private theorem exists_local_frame_expansion (S : System) (lead : S.B → S.σ) (hl : S.valid_leading_assignment lead)
    (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (h : S.CubicSplittingHeightData x v) (hN : S.leading_coordinate_condition_1 lead x) :
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.evaluate_indexed_coordinates lead x v (a w) ≠ 0) ∧ (∀ w, S.evaluate_indexed_coordinates lead x v (b w) ≠ 0) ∧
      logHeight (S.min_115 v) ≤ adelic_height (S.evaluate_indexed_coordinates lead x v) (S.triple_frame_value lead x) a b +
        ∑ s, fib_104 S.β x (S.β (.inl s)) +
        Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) * finrank ℚ F := by
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  choose a ha hab using fun w : InfinitePlace F => exists_frame_at_infinite_place S h hl hN w
  choose b hb hbu h_ne_zero_1195 using fun w : FinitePlace F => exists_frame_at_finite_place S h hl hN w
  refine ⟨a, b, fun w => (ha w).1, fun w => (hb w).1, ?_⟩
  obtain ⟨T1, pol_110⟩ := exists_finite_exceptional_places x
  obtain ⟨adjoint_translation_formula, polynomial_relation_iff⟩ := exists_finite_exceptional_places (S.min_115 v)
  obtain ⟨AdjointGeneratingTriple, combined_bound_eq⟩ := exists_finite_exceptional_places (fun k : S.Frame => S.evaluate_indexed_coordinates lead x v k)
  set T := T1 ∪ adjoint_translation_formula ∪ AdjointGeneratingTriple with hT
  have h_le_8034 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have h_loc_21978 : ∀ w ∉ T, w ∉ adjoint_translation_formula := fun w hw h2 => hw (by simp [hT, h2])
  have h_loc_15197 : ∀ w ∉ T, w ∉ AdjointGeneratingTriple := fun w hw h3 => hw (by simp [hT, h3])
  have local_valuation_transfer_of_variable_family : S.min_115 v ⟨Sum.inl, rfl⟩ = 1 := by
    change (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [h.2.2.1, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.min_115 v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.min_115 v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM'
  set lift_paired_indices : InfinitePlace F → ℝ := fun w => Real.log (w (S.evaluate_indexed_coordinates lead x v (a w))) with h_lt_451
  set h_finite_1 : FinitePlace F → ℝ := fun w => Real.log (w (S.evaluate_indexed_coordinates lead x v (b w))) with h_lt_806
  have hH : logHeight (S.min_115 v) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    log_height_eq_sum_of_units_outside (S.min_115 v) ⟨Sum.inl, rfl⟩ local_valuation_transfer_of_variable_family T fun w hw i hi => polynomial_relation_iff w (h_loc_21978 w hw) i hi
  have hB : ∀ s, fib_104 S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    log_height_eq_sum_of_units_outside (fun l : {l // S.β l = S.β (.inl s)} => x l)
      ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T fun w hw l hl' => pol_110 w (h_le_8034 w hw) l hl'
  have hF : adelic_height (S.evaluate_indexed_coordinates lead x v) (S.triple_frame_value lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * lift_paired_indices w + ∑ w ∈ T, h_finite_1 w := by
    rw [adelic_height]
    congr 1
    refine (finsum_congr (g := h_finite_1) fun w => ?_).trans ?_
    · have hn : ¬ ∃ i, w (S.triple_frame_value lead x (b w) i) ≠ 1 := fun ⟨i, hi⟩ => hi (hbu w i)
      simp only [hn, ↓reduceIte, sub_zero, h_lt_806]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_mem_1890
    apply hw
    dsimp only
    rw [combined_bound_eq w (h_loc_15197 w h_mem_1890) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ lift_paired_indices w + ∑ s, M s w + c0 := by
    intro w
    have h_loc_7132 : 0 < w (S.evaluate_indexed_coordinates lead x v (a w)) := w.1.pos (ha w).1
    have h_loc_21970 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have h_loc_2631 : 0 < ⨆ J, w (S.min_115 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [local_valuation_transfer_of_variable_family, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by
      positivity
    have height_bound_prod : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => h_loc_21970 s
    have hle : (⨆ J, w (S.min_115 v J)) ≤
        (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.evaluate_indexed_coordinates lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
    have exh_100 := Real.log_le_log h_loc_2631 hle
    rw [Real.log_mul hK.ne' (mul_pos height_bound_prod h_loc_7132).ne', Real.log_mul height_bound_prod.ne' h_loc_7132.ne',
      Real.log_prod (fun s _ => (h_loc_21970 s).ne'), ← mul_pow, Real.log_pow] at exh_100
    simp only [hP, h_lt_451, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ h_finite_1 w + ∑ s, M' s w := by
    intro w
    have h_loc_7132 : 0 < w (S.evaluate_indexed_coordinates lead x v (b w)) := w.1.pos (hb w).1
    have h_loc_21970 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have h_loc_2631 : 0 < ⨆ J, w (S.min_115 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [local_valuation_transfer_of_variable_family, map_one]))
    have height_bound_prod : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => h_loc_21970 s
    have hle : (⨆ J, w (S.min_115 v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.evaluate_indexed_coordinates lead x v (b w)) :=
      Real.iSup_le (h_ne_zero_1195 w) (by positivity)
    have exh_100 := Real.log_le_log h_loc_2631 hle
    rw [Real.log_mul height_bound_prod.ne' h_loc_7132.ne', Real.log_prod (fun s _ => (h_loc_21970 s).ne')] at exh_100
    simp only [hP', h_lt_806, hM']
    linarith
  have h_loc_2456 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * lift_paired_indices w +
        ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F,
            ((w.mult : ℝ) * lift_paired_indices w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul,
          h_loc_2456, mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, h_finite_1 w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (h_finite_1 w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have spe_100 : ∑ s, fib_104 S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, spe_100]
  linarith

private theorem card_mul_log_le_siegel_bound {a : ℕ} {G G' : ℕ → ℕ} (hS : SiegelGeneratorStep a G G')
    (σ ν : Type) [Fintype σ] [Fintype ν] :
    Fintype.card σ * Real.log (((Fintype.card σ : ℝ) + 1) * 3) ≤
      G' (Fintype.card (σ ⊕ ν)) := by
  set n := Fintype.card σ
  set m := Fintype.card (σ ⊕ ν)
  have hnm : n ≤ m := by simp [n, m, Fintype.card_sum]
  have he : 3 ≤ (a + 10) ^ 2 :=
    (by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have local_valuation_transfer_of_variable_family : ∀ b, b ≤ G b := fun b =>
    ((show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hS.1.2 b)
  have hG : G m ≤ G' m := by
    have h_loc_102 : G^[9] m = G^[8] (G m) := Function.iterate_succ_apply G 8 m
    exact (Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 8 (G m)).trans (h_loc_102 ▸ hS.2 m)
  have ten_101 : n * ((n + 1) * 3) ≤ power_growth_bound a m := by
    have hn' : n * ((n + 1) * 3) ≤ m * ((m + 1) * 3) := Nat.mul_le_mul hnm (by omega)
    have h4 : m * ((m + 1) * 3) ≤ (m + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      nlinarith
    have h5 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have abv_100 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
    exact hn'.trans (h4.trans (h5.trans abv_100))
  have exh_100 : Real.log (((n : ℝ) + 1) * 3) ≤ ((n : ℝ) + 1) * 3 := Real.log_le_self (by positivity)
  calc (n : ℝ) * Real.log (((n : ℝ) + 1) * 3) ≤ n * (((n : ℝ) + 1) * 3) :=
        mul_le_mul_of_nonneg_left exh_100 (Nat.cast_nonneg _)
    _ ≤ G' m := by exact_mod_cast (ten_101.trans (hS.1.2 m)).trans hG

theorem integral_matrix_field_witness : IntegralMatrixWitness number_field_polynomial_condition_1 := by
  intro a G G' hS S lead hl F _ _ x v h hN
  obtain ⟨a, b, ha, hb, hle⟩ := exists_local_frame_expansion S lead hl F x v h hN
  refine ⟨a, b, ha, hb, hle.trans ?_⟩
  gcongr
  exact card_mul_log_le_siegel_bound hS S.σ S.ν

end w_arith.V.CoprimeSumHypotheses
