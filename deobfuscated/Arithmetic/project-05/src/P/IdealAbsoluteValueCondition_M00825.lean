import P.WeightedNormMulLe_M91932

noncomputable section
namespace w_arith.witt_homogeneous_certificate.derivation_place_condition
open Finset NumberField Height Module NumberFieldPolynomials_2 V V.ValuationIntegralityCriterion V.ValuationIntegralityCriterion.NumberFieldMatrices

theorem ideal_absolute_value_condition_2 : number_field_absolute_value_property_1 := by
  intro h_arg_5854 h_finite_8 S Λ lead hl
  refine ⟨Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3), ?_⟩
  intro F _ _ x v hΛ h hN
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => h_arg_5854 S Λ lead hl F x v h hN hΛ w
  have hfin := fun w : FinitePlace F => h_finite_8 S Λ lead hl F x v h hN hΛ w
  choose a ha hab using hinf
  choose b hb hbu h_ne_zero_1195 using hfin
  refine ⟨a, b, ha, hb, ?_⟩
  set m : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} → F :=
    fun p => jacobian_minor Λ x v p.1.1 p.1.2 with hm
  have h_le_3312 : system_height_weight S Λ x v = logHeight m := rfl
  obtain ⟨T1, pol_110⟩ := exists_finite_exceptional_places x
  obtain ⟨adjoint_translation_formula, polynomial_relation_iff⟩ := exists_finite_exceptional_places m
  obtain ⟨AdjointGeneratingTriple, combined_bound_eq⟩ := exists_finite_exceptional_places (fun k : S.Frame => S.evaluate_indexed_coordinates lead x v k)
  set T := T1 ∪ adjoint_translation_formula ∪ AdjointGeneratingTriple with hT
  have h_le_8034 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have h_loc_21978 : ∀ w ∉ T, w ∉ adjoint_translation_formula := fun w hw h2 => hw (by simp [hT, h2])
  have h_loc_15197 : ∀ w ∉ T, w ∉ AdjointGeneratingTriple := fun w hw h3 => hw (by simp [hT, h3])
  have local_valuation_transfer_of_variable_family : m ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ = 1 := by
    have wed_100 := h.2.2.1
    have dif_105 : (Matrix.of fun s t => v s (Sum.inl t)).det = 1 := by
      convert Matrix.det_one (n := S.σ) (R := F)
      ext s t
      simp [wed_100, Matrix.one_apply]
    show jacobian_minor Λ x v Sum.inl Sum.inl = 1
    rw [jacobian_minor, dif_105, one_mul]
    refine Finset.prod_eq_one fun t _ => ?_
    split_ifs with ht
    · exact div_self (hΛ _ ht)
    · rfl
  have hnone : ∀ w ∉ T, ¬ ∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l') := by
    rintro w hw ⟨l, h_loc_9020, l', -, hlt⟩
    rw [pol_110 w (h_le_8034 w hw) l (hΛ l h_loc_9020)] at hlt
    by_cases h0 : x l' = 0
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le_one)
    · rw [pol_110 w (h_le_8034 w hw) l' h0] at hlt
      exact lt_irrefl _ hlt
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (m J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (m J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set lift_paired_indices : InfinitePlace F → ℝ := fun w => Real.log (w (S.evaluate_indexed_coordinates lead x v (a w))) with h_lt_451
  set h_finite_1 : FinitePlace F → ℝ := fun w => Real.log (w (S.evaluate_indexed_coordinates lead x v (b w))) with h_lt_806
  set ind : FinitePlace F → ℝ := fun w => @ite _ (∃ t, w (S.triple_frame_value lead x (b w) t) ≠ 1) (Classical.propDecidable _)
    (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hind
  set lie_102 : FinitePlace F → ℝ := fun w => @ite _ (∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l'))
    (Classical.propDecidable _) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with h_loc_20465
  have hH : logHeight m = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    log_height_eq_sum_of_units_outside m ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ local_valuation_transfer_of_variable_family T fun w hw i hi => polynomial_relation_iff w (h_loc_21978 w hw) i hi
  have hB : ∀ s, fib_104 S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    log_height_eq_sum_of_units_outside (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => pol_110 w (h_le_8034 w hw) l hl'
  have hF : adelic_height (S.evaluate_indexed_coordinates lead x v) (S.triple_frame_value lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * lift_paired_indices w + ∑ w ∈ T, (h_finite_1 w - ind w) := by
    rw [adelic_height]
    congr 1
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_mem_1890
    apply hw
    have hu : ¬ ∃ t, w (S.triple_frame_value lead x (b w) t) ≠ 1 := fun hu => hnone w h_mem_1890 (hbu w hu)
    simp only [hu, ↓reduceIte, sub_zero]
    rw [combined_bound_eq w (h_loc_15197 w h_mem_1890) (b w) (hb w).1, Real.log_one]
  have hC : affine_ratio_height S.β Λ x = ∑ w ∈ T, lie_102 w := by
    rw [affine_ratio_height]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_mem_1890
    apply hw
    simp only [hnone w h_mem_1890, ↓reduceIte]
  have hvb : ∀ w : InfinitePlace F, P w ≤ lift_paired_indices w + ∑ s, M s w + c0 := by
    intro w
    have h_loc_7132 : 0 < w (S.evaluate_indexed_coordinates lead x v (a w)) := w.1.pos (ha w).1
    have h_lt_1269 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have h_lt_117 : 0 < ⨆ J, w (m J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ (by rw [local_valuation_transfer_of_variable_family, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have height_bound_prod : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => h_lt_1269 s
    have hle : (⨆ J, w (m J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.evaluate_indexed_coordinates lead x v (a w))) :=
      Real.iSup_le (fun J => hab w J.1.1 J.1.2 J.2.1 J.2.2) (by positivity)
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
    have h_lt_117 : 0 < ⨆ J, w (m J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ (by rw [local_valuation_transfer_of_variable_family, map_one]))
    have height_bound_prod : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => h_lt_1269 s
    have hle : (⨆ J, w (m J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.evaluate_indexed_coordinates lead x v (b w)) :=
      Real.iSup_le (fun J => h_ne_zero_1195 w J.1.1 J.1.2 J.2.1 J.2.2) (by positivity)
    have exh_100 := Real.log_le_log h_lt_117 hle
    rw [Real.log_mul height_bound_prod.ne' h_loc_7132.ne', Real.log_prod (fun s _ => (h_lt_1269 s).ne')] at exh_100
    simp only [hP', h_lt_806, hM']
    linarith
  have hic : ∀ w, ind w ≤ lie_102 w := by
    intro w
    simp only [hind, h_loc_20465]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hbu w h1) h2
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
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
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (h_finite_1 w - ind w) + ∑ s, ∑ w ∈ T, M' s w + ∑ w ∈ T, lie_102 w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, ((h_finite_1 w - ind w) + ∑ s, M' s w + lie_102 w) :=
        Finset.sum_le_sum fun w _ => by linarith [hwb w, hic w]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  have spe_100 : ∑ s, fib_104 S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [h_le_3312, hH, hF, spe_100, hC]
  linarith

end w_arith.witt_homogeneous_certificate.derivation_place_condition
