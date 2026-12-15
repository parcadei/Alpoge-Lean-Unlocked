module
public import P.GeneratedCotangentOfHomogeneousSystem_M31510
public import P.FieldValuedPoint_M53298
import P.FiniteSupportPosLog_M44843

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.ArithmeticExtensions_2
open NumberField Height w_arith.V IsDedekindDomain

private theorem almost_all_places_eq_one {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra eva_108
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi eva_108))

open Classical in
theorem place_family_estimate {F B κ η : Type} [Field F] [NumberField F] [Finite B] [Finite κ]
    [Finite η] (y : η → F) (i₀ : η) (hy : y i₀ ≠ 0) (j : B → F) (u : B → κ → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) (h_ne_28 : ∀ v, j (a v) ≠ 0)
    (h_loc_6251 : ∀ w, j (b w) ≠ 0) (hu0 : ∀ (w : FinitePlace F) t, u (b w) t ≠ 0)
    (local_bracket_compatibility : InfinitePlace F → ℝ) (h_arg_5600 : ∀ v, 1 ≤ local_bracket_compatibility v)
    (h_le_8262 : ∀ (v : InfinitePlace F) i, v (y i) ≤ local_bracket_compatibility v * v (j (a v)))
    (padic_matrix_set_transform : FinitePlace F → ℝ) (h_arg_13421 : ∀ w, 1 ≤ padic_matrix_set_transform w) (hlo_134 : (Function.mulSupport padic_matrix_set_transform).Finite)
    (h_le_5319 : ∀ (w : FinitePlace F) i, w (y i) ≤ padic_matrix_set_transform w * w (j (b w))) :
    logHeight y ≤
      adelic_height j u a b + ∑ v, (v.mult : ℝ) * Real.log (local_bracket_compatibility v) + ∑ᶠ w, Real.log (padic_matrix_set_transform w) +
        ∑ᶠ w : FinitePlace F,
          if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  have := Fintype.ofFinite η
  have : Nonempty η := ⟨i₀⟩
  obtain ⟨T1, pol_110⟩ := almost_all_places_eq_one y
  obtain ⟨adjoint_translation_formula, polynomial_relation_iff⟩ := almost_all_places_eq_one j
  obtain ⟨AdjointGeneratingTriple, combined_bound_eq⟩ := almost_all_places_eq_one fun p : B × κ => u p.1 p.2
  set T := T1 ∪ adjoint_translation_formula ∪ AdjointGeneratingTriple ∪ hlo_134.toFinset with hT
  have h_le_8034 : ∀ w ∉ T, w ∉ T1 := fun w hw h => hw (by simp [hT, h])
  have h_loc_21978 : ∀ w ∉ T, w ∉ adjoint_translation_formula := fun w hw h => hw (by simp [hT, h])
  have h_loc_15197 : ∀ w ∉ T, w ∉ AdjointGeneratingTriple := fun w hw h => hw (by simp [hT, h])
  have h_loc_9193 : ∀ w ∉ T, padic_matrix_set_transform w = 1 := fun w hw => by
    by_contra h
    exact hw (by simp [hT, h])
  set c : FinitePlace F → ℝ := fun w =>
    if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with hc
  have h_loc_19376 : ∀ w ∉ T, c w = 0 := fun w hw => by
    simp only [hc]
    rw [if_neg]
    push_neg
    exact fun t => combined_bound_eq w (h_loc_15197 w hw) (b w, t) (hu0 w t)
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
      Real.log (⨆ i, w (y i)) ≤ (Real.log (w (j (b w))) - c w) + Real.log (padic_matrix_set_transform w) + c w :=
    fun w => by
    have hj := (FinitePlace.pos_iff (w := w)).2 (h_loc_6251 w)
    have hK : 0 < padic_matrix_set_transform w := lt_of_lt_of_le zero_lt_one (h_arg_13421 w)
    have : Real.log (⨆ i, w (y i)) ≤ Real.log (w (j (b w))) + Real.log (padic_matrix_set_transform w) := by
      rw [← Real.log_mul hj.ne' hK.ne']
      refine Real.log_le_log (h_loc_1073 w) ?_
      rw [mul_comm]
      exact ciSup_le (h_le_5319 w)
    linarith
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
      ∑ w ∈ T, (Real.log (w (j (b w))) - c w) := by
    unfold adelic_height
    congr 1
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_mem_1890
      refine hw ?_
      have := h_loc_19376 w h_mem_1890
      simp only [hc] at this
      simp only [h_loc_1914 w h_mem_1890, Real.log_one, this, sub_zero])]
  have hK : ∑ᶠ w, Real.log (padic_matrix_set_transform w) = ∑ w ∈ T, Real.log (padic_matrix_set_transform w) :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_mem_1890
      exact hw (by simp only [h_loc_9193 w h_mem_1890, Real.log_one]))
  have hC : ∑ᶠ w, c w = ∑ w ∈ T, c w :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h_mem_1890
      exact hw (h_loc_19376 w h_mem_1890))
  have hA := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
  have hB := Finset.sum_le_sum fun w (_ : w ∈ T) => hfin w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hB
  rw [Finset.sum_add_distrib] at hA
  rw [hH, hS, hK, hC]
  linarith

private theorem finite_place_lt_iff_valuation_lt {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a c : F) :
    FinitePlace.mk v a < FinitePlace.mk v c ↔ v.valuation F a < v.valuation F c := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal := HeightOneSpectrum.one_lt_absNorm_nnreal v
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
    FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hN).lt_iff_lt

variable {k : Type} [Field k] {r : ℕ} {h_arg_4678 : Type} {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k}

open Classical in
theorem coordinate_height_eq_finsum (ω : HomogeneousCoefficientSystem ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) :
    ω.filtered_finite_place_log_norm_sum z = ∑ᶠ w : FinitePlace F,
      if ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j) then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  let E : FinitePlace F ≃ HeightOneSpectrum (𝓞 F) :=
    ⟨FinitePlace.maximalIdeal, FinitePlace.mk, FinitePlace.mk_maximalIdeal,
      FinitePlace.maximalIdeal_mk⟩
  unfold HomogeneousCoefficientSystem.filtered_finite_place_log_norm_sum
  rw [← finsum_comp_equiv E]
  refine finsum_congr fun w => ?_
  have hw : FinitePlace.mk (E w) = w := FinitePlace.mk_maximalIdeal w
  have hc : (∀ o, ω.Λ o = ∅ → ∃ j, (E w).valuation F (z o) < (E w).valuation F (z j)) ↔
      ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j) := by
    refine forall_congr' fun o => imp_congr_right fun _ => exists_congr fun j => ?_
    rw [← finite_place_lt_iff_valuation_lt, hw]
  rw [finsum_eq_if]
  simp only [hc]
  rfl

open Classical in
theorem finite_place_comparison_of_empty_support (ω : HomogeneousCoefficientSystem ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_ne_208 : z o = 1) (ho : ω.Λ o = ∅)
    (P : FinitePlace F → Prop) (hP : ∀ w, P w → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j)) :
    ∑ᶠ w : FinitePlace F, (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ω.filtered_finite_place_log_norm_sum z := by
  have h_le_5243 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_nonneg <| by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  have h_loc_15676 : {w : FinitePlace F | ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j)} ⊆
      ⋃ l, {w : FinitePlace F | 1 < w (z l)} := fun w hw => by
    obtain ⟨l, hl⟩ := hw o ho
    rw [h_ne_208, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have h_loc_16649 : (⋃ l, {w : FinitePlace F | 1 < w (z l)}).Finite := by
    refine Set.finite_iUnion fun l => ?_
    by_cases hl : z l = 0
    · refine Set.finite_empty.subset fun w hw => ?_
      have hlt : (1 : ℝ) < w (z l) := hw
      rw [hl, map_zero] at hlt
      exact absurd hlt (by norm_num)
    · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
  have h_loc_23305 : (Function.support fun w : FinitePlace F =>
      if ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j) then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    h_loc_16649.subset fun w hw => h_loc_15676 (by
      by_contra h
      exact hw (if_neg h))
  have h_loc_10967 : (Function.support fun w : FinitePlace F =>
      if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    h_loc_16649.subset fun w hw => h_loc_15676 (by
      by_contra h
      refine hw (if_neg fun h_loc_2631 => h (hP w h_loc_2631)))
  rw [coordinate_height_eq_finsum]
  refine finsum_le_finsum h_loc_10967 h_loc_23305 fun w => ?_
  by_cases h_loc_2631 : P w
  · rw [if_pos h_loc_2631, if_pos (hP w h_loc_2631)]
  · rw [if_neg h_loc_2631]
    split_ifs
    · exact h_le_5243 w
    · exact le_rfl

end Corollaries_1.LogCotangent_1.ArithmeticExtensions_2
