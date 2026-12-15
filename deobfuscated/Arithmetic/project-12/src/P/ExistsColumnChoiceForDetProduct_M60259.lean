import P.ValuationOperatorBounds_M03121

noncomputable section

namespace w_arith.LevelSeven_1.Field

open Classical MvPolynomial w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1.ExplicitInequalities_1 IntermediateField NumberField Height Module
open IsDedekindDomain ValueGroupArithmetic

namespace uniform_polynomial_criterion_holds

variable {F : Type} [Field F] [NumberField F]

lemma valuation_le_iff_inv_mul_mem_comap (w : FinitePlace F) (a b : F) :
    w a ≤ w b ↔ w.maximalIdeal.valuation F a ≤ w.maximalIdeal.valuation F b := by
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).le_iff_le

lemma norm_lt_one_iff_mem_of_fraction (w : FinitePlace F) (a b : F) :
    w a < w b ↔ w.maximalIdeal.valuation F a < w.maximalIdeal.valuation F b := by
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).lt_iff_lt

lemma place_mul_norm_pow_le_one (w : FinitePlace F) (q : F)
    (h : w.maximalIdeal.valuation F q ≤ WithZero.exp (-7 : ℤ)) :
    w q * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ 7 ≤ 1 := by
  have hm := (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).monotone h
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero] at hm
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding']
  change _ ≤ _ ^ (-7 : ℤ) at hm
  have hN : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).trans' one_pos
  have hc := NNReal.coe_le_coe.2 hm
  push_cast at hc
  calc _ ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-7 : ℤ) *
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ 7 :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 1 := by rw [zpow_neg, zpow_ofNat, inv_mul_cancel₀ (by positivity)]


lemma finite_exceptional_valuations_3 (s : Fin 4 → F) (hs : ∀ i, s i ≠ 0) :
    {w : FinitePlace F | ∃ i, w (s i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (hs i)).subset ?_
  rintro w ⟨i, hi⟩
  exact Set.mem_iUnion.2 ⟨i, Function.mem_mulSupport.2 hi⟩

def valuative_polynomial_bound_2 (s : Fin 4 → F) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
    WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)

def exists_column_choice_for_det_product (s : Fin 4 → F) (w : FinitePlace F) (i : Fin 4) : ℝ := Real.log (⨆ k, w (s k / s i))

lemma determinant_valuation_bound_1 (s : Fin 4 → F) (hs : ∀ i, s i ≠ 0) (w : FinitePlace F) (i : Fin 4) :
    1 ≤ ⨆ k, w (s k / s i) :=
  le_ciSup_of_le (Set.finite_range _).bddAbove i (by rw [div_self (hs i), map_one])

lemma column_weight_nonneg (s : Fin 4 → F) (hs : ∀ i, s i ≠ 0) (w : FinitePlace F) (i : Fin 4) :
    0 ≤ exists_column_choice_for_det_product s w i :=
  Real.log_nonneg (determinant_valuation_bound_1 s hs w i)

lemma sum_log_sup_le_log_height (y : Fin 4 → F) (i₀ : Fin 4) (h1 : y i₀ = 1)
    (S : Finset (FinitePlace F)) (hS : ∀ w ∉ S, ⨆ k, w (y k) = 1) :
    ∑ w ∈ S, Real.log (⨆ k, w (y k)) ≤ logHeight y := by
  have hy : y ≠ 0 := fun h => one_ne_zero (h1.symm.trans (congrFun h i₀))
  have hinf : ∀ v : InfinitePlace F, 1 ≤ ⨆ k, v (y k) := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (by rw [h1, map_one])
  have hfin : ∀ w : FinitePlace F, 1 ≤ ⨆ k, w (y k) := fun w =>
    le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (by rw [h1, map_one])
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy,
    finprod_eq_prod_of_mulSupport_subset (s := S) _
      (fun w hw => by_contra fun h => hw (hS w h))]
  have hA : 1 ≤ ∏ v : InfinitePlace F, (⨆ k, v (y k)) ^ v.mult :=
    Finset.one_le_prod₀ fun v _ => one_le_pow₀ (hinf v)
  have hB : 0 < ∏ w ∈ S, ⨆ k, w (y k) := Finset.prod_pos fun w _ => zero_lt_one.trans_le (hfin w)
  rw [Real.log_mul (zero_lt_one.trans_le hA).ne' hB.ne',
    Real.log_prod (fun w _ => (zero_lt_one.trans_le (hfin w)).ne')]
  have := Real.log_nonneg hA
  linarith

lemma sum_local_height_le_log_height (s : Fin 4 → F) (hs : ∀ i, s i ≠ 0) (i : Fin 4) (S : Finset (FinitePlace F))
    (hS : ∀ w, (∃ i, w (s i) ≠ 1) → w ∈ S) :
    ∑ w ∈ S, exists_column_choice_for_det_product s w i ≤ logHeight s := by
  have h := sum_log_sup_le_log_height (fun k => s k / s i) i (div_self (hs i)) S (by
    intro w hw
    have hk : ∀ k, w (s k) = 1 := fun k => by
      by_contra h
      exact hw (hS w ⟨k, h⟩)
    simp [map_div₀, hk])
  have heq : logHeight (fun k => s k / s i) = logHeight s := by
    rw [show (fun k => s k / s i) = (s i)⁻¹ • s by funext k; simp [div_eq_inv_mul],
      logHeight_smul_eq_logHeight _ (inv_ne_zero (hs i))]
  unfold exists_column_choice_for_det_product
  linarith

lemma reduction_of_canonical_height_hypotheses (s : Fin 4 → F) (hs : ∀ i, s i ≠ 0) (w : FinitePlace F) (i : Fin 4)
    (hi : w (s i) ≠ w (s 0)) (hW : ¬ valuative_polynomial_bound_2 s w.maximalIdeal) :
    7 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ∑ i, exists_column_choice_for_det_product s w i := by
  obtain ⟨j, hj⟩ := Finite.exists_max (fun k => w (s k))
  obtain ⟨a, ha⟩ : ∃ a, w (s a) < w (s j) := by
    by_contra! H
    exact hi ((le_antisymm (hj i) (H i)).trans (le_antisymm (hj 0) (H 0)).symm)
  have hpj : 0 < w (s j) := FinitePlace.pos_iff.2 (hs j)
  have hlt : w.maximalIdeal.valuation F (s a / s j) < 1 := by
    have : w (s a / s j) < w 1 := by
      rw [map_div₀, map_one, div_lt_one hpj]
      exact ha
    rwa [norm_lt_one_iff_mem_of_fraction, Valuation.map_one] at this
  have hle : w.maximalIdeal.valuation F (s a / s j) ≤ WithZero.exp (-7 : ℤ) := by
    by_contra! h7
    exact hW ⟨a, j, fun k => (valuation_le_iff_inv_mul_mem_comap w _ _).1 (hj k), hlt, h7⟩
  have h7 := place_mul_norm_pow_le_one w _ hle
  have hpos : 0 < w (s a / s j) := FinitePlace.pos_iff.2 (div_ne_zero (hs a) (hs j))
  have hN : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).trans' one_pos
  have h1 : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ 7 ≤ w (s j / s a) := by
    rw [show s j / s a = (s a / s j)⁻¹ by rw [inv_div], map_inv₀, ← one_div, le_div_iff₀ hpos]
    linarith [mul_comm (w (s a / s j)) ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ 7)]
  have h2 : w (s j / s a) ≤ ⨆ k, w (s k / s a) :=
    le_ciSup (Set.finite_range (fun k => w (s k / s a))).bddAbove j
  have h3 : 7 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ exists_column_choice_for_det_product s w a := by
    unfold exists_column_choice_for_det_product
    calc 7 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
        = Real.log ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ 7) := by
          rw [Real.log_pow]; norm_num
      _ ≤ _ := Real.log_le_log (by positivity) (h1.trans h2)
  exact h3.trans (Finset.single_le_sum (fun k _ => column_weight_nonneg s hs w k) (Finset.mem_univ a))

lemma addition_formula_derivatives (s : Fin 4 → F) (hs : ∀ i, s i ≠ 0) (P : FinitePlace F → Prop)
    (hP : ∀ w, P w → ∃ i, w (s i) ≠ w (s 0)) :
    (∑ᶠ (w : FinitePlace F) (_ : P w), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      four_term_height s + 4 / 7 * logHeight s := by
  set S := (finite_exceptional_valuations_3 s hs).toFinset with h_loc_17124
  have hS : ∀ w, (∃ i, w (s i) ≠ 1) → w ∈ S := fun w hw => (Set.Finite.mem_toFinset _).2 hw
  have h_loc_14536 : ∀ w, P w → w ∈ S := by
    intro w hw
    obtain ⟨i, hi⟩ := hP w hw
    apply hS
    by_contra! H
    exact hi ((H i).trans (H 0).symm)
  have h_loc_8291 : ∀ w : FinitePlace F, valuative_polynomial_bound_2 s w.maximalIdeal → w ∈ S := by
    rintro w ⟨i, j, -, hlt, -⟩
    apply hS
    by_contra! H
    have := (norm_lt_one_iff_mem_of_fraction w (s i / s j) 1).2 (by rwa [Valuation.map_one])
    rw [map_div₀, H i, H j, map_one] at this
    norm_num at this
  have hN : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm _).le)
  have e1 : (∑ᶠ (w : FinitePlace F) (_ : P w), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
      ∑ w ∈ S.filter P, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    finsum_cond_eq_sum_of_cond_iff _ fun {w} _ => by
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h_loc_14536 w h, h⟩, fun h => h.2⟩
  have e2 : four_term_height s = ∑ w ∈ S.filter (fun w => valuative_polynomial_bound_2 s w.maximalIdeal),
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    change count_1 (valuative_polynomial_bound_2 s) = _
    unfold count_1
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum]
    simp only [FinitePlace.equivHeightOneSpectrum_apply]
    exact finsum_cond_eq_sum_of_cond_iff _ fun {w} _ => by
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h_loc_8291 w h, h⟩, fun h => h.2⟩
  rw [e1, e2, ← Finset.sum_filter_add_sum_filter_not (S.filter P)
    (fun w => valuative_polynomial_bound_2 s w.maximalIdeal)]
  have ist_101 : ∑ w ∈ (S.filter P).filter (fun w => valuative_polynomial_bound_2 s w.maximalIdeal),
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ w ∈ S.filter (fun w => valuative_polynomial_bound_2 s w.maximalIdeal),
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ => hN w
    intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1.1, hw.2⟩
  have ite_101 : 7 * ∑ w ∈ (S.filter P).filter (fun w => ¬ valuative_polynomial_bound_2 s w.maximalIdeal),
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ 4 * logHeight s := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ w ∈ (S.filter P).filter (fun w => ¬ valuative_polynomial_bound_2 s w.maximalIdeal), ∑ i, exists_column_choice_for_det_product s w i :=
          Finset.sum_le_sum fun w hw => by
            simp only [Finset.mem_filter] at hw
            obtain ⟨i, hi⟩ := hP w hw.1.2
            exact reduction_of_canonical_height_hypotheses s hs w i hi hw.2
      _ ≤ ∑ w ∈ S, ∑ i, exists_column_choice_for_det_product s w i :=
          Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            fun w _ _ => Finset.sum_nonneg fun i _ => column_weight_nonneg s hs w i
      _ = ∑ i, ∑ w ∈ S, exists_column_choice_for_det_product s w i := Finset.sum_comm
      _ ≤ ∑ _i : Fin 4, logHeight s := Finset.sum_le_sum fun i _ => sum_local_height_le_log_height s hs i S hS
      _ = 4 * logHeight s := by simp
  linarith

def exists_invertible_matrix_of_embeddings : Fin 4 × Fin 3 → F := fun p =>
  (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, -1, -1]] : Fin 4 → Fin 3 → F) p.1 p.2

lemma log_height_embedding_matrix : logHeight (exists_invertible_matrix_of_embeddings (F := F)) = 0 := by
  have eva_108 : (exists_invertible_matrix_of_embeddings (F := F)) ≠ 0 := fun h => by
    have := congrFun h (0, 0)
    simp [exists_invertible_matrix_of_embeddings] at this
  have h1 : ∀ f : AbsoluteValue F ℝ, ⨆ p, f (exists_invertible_matrix_of_embeddings p) = 1 := by
    intro f
    apply le_antisymm
    · apply ciSup_le
      intro p
      rcases p with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [exists_invertible_matrix_of_embeddings]
    · exact le_ciSup_of_le (Set.finite_range _).bddAbove (0, 0) (by simp [exists_invertible_matrix_of_embeddings])
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq eva_108]
  simp only [FinitePlace.coe_apply, InfinitePlace.coe_apply, h1]
  simp

lemma log_height_le_affine_height_add (s : Fin 4 → F) (hs : system_label_condition s) :
    logHeight s ≤ logHeight (Fin.cons 1 ![s 1 / s 0, s 2 / s 0] : Fin (2 + 1) → F) +
      finrank ℚ F * Real.log 3 := by
  have h0 : s 0 ≠ 0 := hs.2.1 0
  have hsum := hs.1
  simp only [Fin.sum_univ_four] at hsum
  have key : (fun j => ∑ i, exists_invertible_matrix_of_embeddings (j, i) *
      (Fin.cons 1 ![s 1 / s 0, s 2 / s 0] : Fin (2 + 1) → F) i) = (s 0)⁻¹ • s := by
    funext j
    fin_cases j <;> simp [exists_invertible_matrix_of_embeddings, Fin.sum_univ_three] <;> field_simp <;> linear_combination -hsum
  have h := logHeight_linearMap_apply_le (exists_invertible_matrix_of_embeddings (F := F))
    (Fin.cons 1 ![s 1 / s 0, s 2 / s 0] : Fin (2 + 1) → F)
  rw [key, logHeight_smul_eq_logHeight _ (inv_ne_zero h0), log_height_embedding_matrix,
    totalWeight_eq_finrank] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat, add_zero] at h
  linarith

end uniform_polynomial_criterion_holds

theorem uniform_polynomial_criterion_holds : uniform_polynomial_criterion := by
  intro e C hT F _ _ s hs
  have h0 : s 0 ≠ 0 := hs.2.1 0
  have hsum := hs.1
  simp only [Fin.sum_univ_four] at hsum
  rcases hT 3 2 (by norm_num) F ![s 1 / s 0, s 2 / s 0] with hH | hB
  · exact Or.inl hH
  right
  have hA := uniform_polynomial_criterion_holds.log_height_le_affine_height_add s hs
  have hK := uniform_polynomial_criterion_holds.addition_formula_derivatives s hs.2.1
    (fun w : FinitePlace F => w (1 + ∑ i, ![s 1 / s 0, s 2 / s 0] i) ≠ 1 ∨
      ∃ i, w (![s 1 / s 0, s 2 / s 0] i) ≠ 1) (by
    rintro w (h | ⟨i, h⟩)
    · refine ⟨3, fun h3 => h ?_⟩
      have : 1 + ∑ i, ![s 1 / s 0, s 2 / s 0] i = -(s 3 / s 0) := by
        simp [Fin.sum_univ_two]
        field_simp
        linear_combination hsum
      rw [this, FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply, map_div₀, h3,
        div_self (FinitePlace.pos_iff.2 h0).ne']
    · fin_cases i
      · refine ⟨1, fun h1 => h ?_⟩
        simp [map_div₀, h1, div_self (FinitePlace.pos_iff.2 h0).ne']
      · refine ⟨2, fun h1 => h ?_⟩
        simp [map_div₀, h1, div_self (FinitePlace.pos_iff.2 h0).ne'])
  have hW : 0 ≤ four_term_height s := finsum_nonneg fun v => finsum_nonneg fun _ =>
    Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)
  have hdisc : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hD : 0 ≤ (C 3 (finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (by positivity) (by linarith [Real.log_nonneg hdisc])
  have h_loc_12444 : Real.log 3 < 2 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
    linarith
  have hd : (0 : ℝ) ≤ finrank ℚ F := by positivity
  have hl := mul_le_mul_of_nonneg_left h_loc_12444.le hd
  rw [show (1 + 1 / ((3 : ℕ) + 1 : ℝ)) = 5 / 4 by norm_num] at hB
  linarith

end w_arith.LevelSeven_1.Field
