module
public import P.FinitePlaceSumLe_M57851

@[expose] public section

noncomputable section
namespace w_arith.V.ValuationIntegralityCriterion.NumberFieldMatrices
open Finset NumberField Height Module

theorem exists_finite_exceptional_places {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (f : ι → F) :
    ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra eva_108
  apply hw
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_biUnion hi eva_108

theorem log_height_eq_sum_of_units_outside {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (y : ι → F) (i0 : ι)
    (hy : y i0 = 1) (T : Finset (FinitePlace F)) (hT : ∀ w ∉ T, ∀ i, y i ≠ 0 → w (y i) = 1) :
    logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
  have hy0 : y ≠ 0 := fun h0 => by
    have := congrFun h0 i0
    rw [hy, Pi.zero_apply] at this
    exact one_ne_zero this
  have hinf : ∀ v : InfinitePlace F, 1 ≤ ⨆ i, v (y i) := fun v =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hfin : ∀ w : FinitePlace F, 1 ≤ ⨆ i, w (y i) := fun w =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw =>
    le_antisymm (Real.iSup_le (fun i => by
      by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [hT w hw i hi]) zero_le_one) (hfin w)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
    finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
      by_contra h_mem_1890
      exact hw (hout w h_mem_1890))]
  have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _
  have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => lt_of_lt_of_le zero_lt_one (hfin w)
  rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _).ne'),
    Real.log_prod (fun w _ => (lt_of_lt_of_le zero_lt_one (hfin w)).ne')]
  simp only [Real.log_pow]

end w_arith.V.ValuationIntegralityCriterion.NumberFieldMatrices

namespace w_arith.V.ValuationIntegralityCriterion
open Finset NumberField Height Module System NumberFieldPolynomials_2 NumberFieldMatrices AbsoluteValueBounds

theorem exists_number_field_model : minor_relation_height_le_adelic_add_fiber_heights := by
  intro S lead hl
  refine ⟨Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3), ?_⟩
  intro F _ _ x v h hN
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => exists_frame_at_infinite_place S h hl hN w
  have hfin := fun w : FinitePlace F => exists_frame_at_finite_place S h hl hN w
  choose a ha hab using hinf
  choose b hb hbu h_ne_zero_1195 using hfin
  refine ⟨a, b, ha, hb, ?_⟩
  obtain ⟨T1, pol_110⟩ := exists_finite_exceptional_places x
  obtain ⟨adjoint_translation_formula, polynomial_relation_iff⟩ := exists_finite_exceptional_places (S.min_115 v)
  obtain ⟨AdjointGeneratingTriple, combined_bound_eq⟩ := exists_finite_exceptional_places (fun k : S.Frame => S.evaluate_indexed_coordinates lead x v k)
  set T := T1 ∪ adjoint_translation_formula ∪ AdjointGeneratingTriple with hT
  have h_le_8034 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have h_loc_21978 : ∀ w ∉ T, w ∉ adjoint_translation_formula := fun w hw h2 => hw (by simp [hT, h2])
  have h_loc_15197 : ∀ w ∉ T, w ∉ AdjointGeneratingTriple := fun w hw h3 => hw (by simp [hT, h3])
  have local_valuation_transfer_of_variable_family : S.min_115 v ⟨Sum.inl, rfl⟩ = 1 := by
    have wed_100 := h.2.2.1
    show (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [wed_100, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.min_115 v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.min_115 v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set lift_paired_indices : InfinitePlace F → ℝ := fun w => Real.log (w (S.evaluate_indexed_coordinates lead x v (a w))) with h_lt_451
  set h_finite_1 : FinitePlace F → ℝ := fun w => Real.log (w (S.evaluate_indexed_coordinates lead x v (b w))) with h_lt_806
  have hH : logHeight (S.min_115 v) = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    log_height_eq_sum_of_units_outside (S.min_115 v) ⟨Sum.inl, rfl⟩ local_valuation_transfer_of_variable_family T fun w hw i hi => polynomial_relation_iff w (h_loc_21978 w hw) i hi
  have hB : ∀ s, fib_104 S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    log_height_eq_sum_of_units_outside (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => pol_110 w (h_le_8034 w hw) l hl'
  have hF : adelic_height (S.evaluate_indexed_coordinates lead x v) (S.triple_frame_value lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * lift_paired_indices w + ∑ w ∈ T, h_finite_1 w := by
    rw [adelic_height]
    congr 1
    refine (finsum_congr (g := h_finite_1) fun w => ?_).trans ?_
    · have hn : ¬ ∃ i, w (S.triple_frame_value lead x (b w) i) ≠ 1 := fun ⟨i, hi⟩ => hi (hbu w i)
      rw [if_neg hn, sub_zero, h_lt_806]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_mem_1890
    apply hw
    simp only [h_lt_806]
    rw [combined_bound_eq w (h_loc_15197 w h_mem_1890) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ lift_paired_indices w + ∑ s, M s w + c0 := by
    intro w
    have h_loc_7132 : 0 < w (S.evaluate_indexed_coordinates lead x v (a w)) := w.1.pos (ha w).1
    have h_lt_1269 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have h_lt_117 : 0 < ⨆ J, w (S.min_115 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [local_valuation_transfer_of_variable_family, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have height_bound_prod : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => h_lt_1269 s
    have hle : (⨆ J, w (S.min_115 v J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.evaluate_indexed_coordinates lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
    have exh_100 := Real.log_le_log h_lt_117 hle
    rw [Real.log_mul hK.ne' (mul_pos height_bound_prod h_loc_7132).ne', Real.log_mul height_bound_prod.ne' h_loc_7132.ne',
      Real.log_prod (fun s _ => (h_lt_1269 s).ne'), ← mul_pow, Real.log_pow] at exh_100
    simp only [hP, h_lt_451, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ h_finite_1 w + ∑ s, M' s w := by
    intro w
    have h_loc_7132 : 0 < w (S.evaluate_indexed_coordinates lead x v (b w)) := w.1.pos (hb w).1
    have h_lt_1269 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have h_lt_117 : 0 < ⨆ J, w (S.min_115 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [local_valuation_transfer_of_variable_family, map_one]))
    have height_bound_prod : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => h_lt_1269 s
    have hle : (⨆ J, w (S.min_115 v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.evaluate_indexed_coordinates lead x v (b w)) :=
      Real.iSup_le (h_ne_zero_1195 w) (by positivity)
    have exh_100 := Real.log_le_log h_lt_117 hle
    rw [Real.log_mul height_bound_prod.ne' h_loc_7132.ne', Real.log_prod (fun s _ => (h_lt_1269 s).ne')] at exh_100
    simp only [hP', h_lt_806, hM']
    linarith
  have h_loc_2456 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * lift_paired_indices w +
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F, ((w.mult : ℝ) * lift_paired_indices w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul, h_loc_2456,
          mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, h_finite_1 w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (h_finite_1 w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have spe_100 : ∑ s, fib_104 S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, spe_100]
  linarith

end w_arith.V.ValuationIntegralityCriterion
