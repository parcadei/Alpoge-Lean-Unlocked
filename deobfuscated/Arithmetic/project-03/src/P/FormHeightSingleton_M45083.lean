module
public import P.SelectedPolynomialValues_M28522
public import P.NumberFieldPolynomialEstimate_M97467
public import P.RealCastFinrankRatPos_M08399
public import P.PolynomialHeightConditionHolds_M98213
public import P.HeightIndependenceConditionHolds_M55831

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField Height

variable {K : Type} [Field K] [NumberField K]

private theorem relative_height_eq_mul_height_1 {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    relativeLogHeight_1 x = mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

private theorem affine_height_eq_log_height_div_degree {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    affineHeight_1 x = logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [affineHeight_1, relative_height_eq_mul_height_1 hx, logHeight_eq_log_mulHeight]

private theorem form_height_singleton_1 (a : K) :
    formHeight_1 ![a] = logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have eva_108 : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  change affineHeight_1 ![1, a] = _
  rw [affine_height_eq_log_height_div_degree eva_108, logHeight₁_eq_logHeight, logHeight_swap]

private theorem sum_finite_pos_log_le_height_2 (x : K) :
    ∑ᶠ v : FinitePlace K, Real.posLog (v x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  linarith

private theorem affine_height_zero {n : ℕ} : affineHeight_1 (0 : Fin n → K) = 0 := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm_1 w (0 : Fin n → K) = 0 := fun w => by
    unfold infiniteNorm_1
    simp [Real.iSup_const_zero]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have h0 : relativeLogHeight_1 (0 : Fin n → K) = 0 := by
    unfold relativeLogHeight_1
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hI w]; exact zero_pow InfinitePlace.mult_ne_zero),
      zero_mul]
  rw [affineHeight_1, h0, Real.log_zero, zero_div]

private theorem affine_height_le_normalized_log_height {n : ℕ} (x : Fin n → K) :
    affineHeight_1 x ≤ logHeight x / (Module.finrank ℚ K : ℝ) := by
  by_cases hx : x = 0
  · rw [hx, affine_height_zero]
    exact div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  · exact (affine_height_eq_log_height_div_degree hx).le

private theorem log_height_single_le {m : ℕ} (l : Fin m) (a : K) :
    logHeight (Pi.mulSingle l a : Fin m → K) ≤ logHeight₁ a := by
  have h : (Pi.mulSingle l a : Fin m → K) = ![a, 1] ∘ fun j => if j = l then 0 else 1 := by
    funext j
    by_cases hj : j = l
    · subst hj
      simp
    · simp [Pi.mulSingle_apply, hj]
  rw [h, logHeight₁_eq_logHeight]
  exact logHeight_comp_le _ _

private theorem log_height_product_le_sum {m : ℕ} (s : Finset (Fin m)) (f : Fin m → Fin m → K) :
    logHeight (∏ l ∈ s, f l) ≤ ∑ l ∈ s, logHeight (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (logHeight_mul_le _ _).trans (by linarith)

private theorem abc_polynomial_bound_nonneg {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) : 0 ≤ abc_polynomial_bound e α P := by
  unfold abc_polynomial_bound
  have h1 := form_height_nonneg_1 (K := K) α
  have h2 : 0 ≤ ∑ i, formHeight_1 (fun j : Fin (e + 1) => (P i).coeff j) :=
    Finset.sum_nonneg fun i _ => form_height_nonneg_1 _
  linarith

private theorem form_height_le_polynomial_term {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) (k : ℕ) :
    formHeight_1 α ≤ polynomial_height_term e α P k := by
  unfold polynomial_height_term abc_polynomial_bound
  have h1 : 0 ≤ ∑ i, formHeight_1 (fun j : Fin (e + 1) => (P i).coeff j) :=
    Finset.sum_nonneg fun i _ => form_height_nonneg_1 _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h2 : 0 ≤ (e : ℝ) * Real.log ((k : ℝ) + 1) := mul_nonneg he (Real.log_nonneg (by linarith))
  have h3 : 0 ≤ Real.log ((e : ℝ) + 1) := Real.log_nonneg (by linarith)
  linarith

private theorem polynomial_height_term_nonneg {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) (k : ℕ) :
    0 ≤ polynomial_height_term e α P k :=
  (form_height_nonneg_1 α).trans (form_height_le_polynomial_term α P k)

private theorem polynomial_height_term_le {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) (k : ℕ) :
    polynomial_height_term e α P k ≤
      (1 + e) * (1 + abc_polynomial_bound e α P + Real.log |(discr K : ℝ)|) + e * Real.log ((k : ℝ) + 1) := by
  have h0 := abc_polynomial_bound_nonneg (e := e) α P
  have hdisc := log_abs_number_field_discr_nonneg_1 (K := K)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have he : Real.log ((e : ℝ) + 1) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (e : ℝ) + 1 by positivity)
    linarith
  have hm : 0 ≤ (e : ℝ) * (abc_polynomial_bound e α P + Real.log |(discr K : ℝ)|) := mul_nonneg he0 (by linarith)
  unfold polynomial_height_term
  nlinarith

private theorem eval_height_le_polynomial_term {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (hP : ∀ i, (P i).natDegree ≤ e) (k : ℕ) (i : Fin n) :
    formHeight_1 ![(P i).eval (k : K)] ≤ polynomial_height_term e α P k := by
  have h := number_field_polynomial_estimate_47 K e (P i) (hP i) (k : ℤ)
  simp only [Int.cast_natCast] at h
  rw [Nat.abs_cast] at h
  have hc : formHeight_1 (fun j : Fin (e + 1) => (P i).coeff j) ≤ abc_polynomial_bound e α P := by
    unfold abc_polynomial_bound
    have h1 := form_height_nonneg_1 (K := K) α
    have h2 : formHeight_1 (fun j : Fin (e + 1) => (P i).coeff j) ≤
        ∑ i', formHeight_1 (fun j : Fin (e + 1) => (P i').coeff j) :=
      Finset.single_le_sum (f := fun i' => formHeight_1 (fun j : Fin (e + 1) => (P i').coeff j))
        (fun i' _ => form_height_nonneg_1 _) (Finset.mem_univ i)
    linarith
  unfold polynomial_height_term
  linarith

private theorem height_base_vector_le {extension_set_of_finset : ℕ → ℕ} (hL : nontorsion_height_lower_bound_spec extension_set_of_finset) {n : ℕ} (hn : 2 ≤ n)
    {α : Fin n → K} (hα : abc_tuple_condition α) :
    1 ≤ (extension_set_of_finset (Module.finrank ℚ K) : ℝ) * affineHeight_1 α := by
  have eva_108 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have h1 := hL K _ rfl (α ⟨0, by omega⟩ / α ⟨1, by omega⟩) (div_ne_zero (hα.1 _) (hα.1 _))
    (hα.2 _ _ eva_108)
  have h2 := (log_height_estimate K).2.2.2.1 n α ⟨0, by omega⟩ ⟨1, by omega⟩ (hα.1 _)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

private theorem height_exp_poly_values_le {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (hP : ∀ i, (P i).natDegree ≤ e) (hα0 : α ≠ 0) (k m : ℕ) (ι : Fin m → Fin n) :
    affineHeight_1 (selected_polynomial_values α P ι k) ≤ k * affineHeight_1 α + m * polynomial_height_term e α P k := by
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hy : selected_polynomial_values α P ι k = (fun l => (P (ι l)).eval (k : K)) * (α ∘ ι) ^ k := by
    funext l
    simp [selected_polynomial_values]
  have h1 : logHeight (selected_polynomial_values α P ι k) ≤
      logHeight (fun l => (P (ι l)).eval (k : K)) + k * logHeight α := by
    rw [hy]
    refine (logHeight_mul_le _ _).trans ?_
    rw [logHeight_pow]
    have := logHeight_comp_le ι α
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have h3 : ∀ l, logHeight₁ ((P (ι l)).eval (k : K)) ≤
      (Module.finrank ℚ K : ℝ) * polynomial_height_term e α P k := fun l => by
    have h := eval_height_le_polynomial_term α P hP k (ι l)
    rw [form_height_singleton_1, div_le_iff₀ hD] at h
    linarith
  have h2 : logHeight (fun l => (P (ι l)).eval (k : K)) ≤
      m * ((Module.finrank ℚ K : ℝ) * polynomial_height_term e α P k) := by
    calc logHeight (fun l => (P (ι l)).eval (k : K))
        = logHeight (∏ l, Pi.mulSingle l ((P (ι l)).eval (k : K))) := by
          rw [Finset.univ_prod_mulSingle]
      _ ≤ ∑ l, logHeight (Pi.mulSingle l ((P (ι l)).eval (k : K)) : Fin m → K) :=
          log_height_product_le_sum _ _
      _ ≤ ∑ l, logHeight₁ ((P (ι l)).eval (k : K)) :=
          Finset.sum_le_sum fun l _ => log_height_single_le l _
      _ ≤ ∑ _l : Fin m, (Module.finrank ℚ K : ℝ) * polynomial_height_term e α P k :=
          Finset.sum_le_sum fun l _ => h3 l
      _ = m * ((Module.finrank ℚ K : ℝ) * polynomial_height_term e α P k) := by simp
  have h5 := affine_height_le_normalized_log_height (selected_polynomial_values α P ι k)
  have abv_100 : logHeight (selected_polynomial_values α P ι k) / (Module.finrank ℚ K : ℝ) ≤
      k * (logHeight α / (Module.finrank ℚ K : ℝ)) + m * polynomial_height_term e α P k := by
    rw [div_le_iff₀ hD]
    have e1 : ((k : ℝ) * (logHeight α / (Module.finrank ℚ K : ℝ)) + m * polynomial_height_term e α P k) *
        (Module.finrank ℚ K : ℝ) =
        k * logHeight α + m * ((Module.finrank ℚ K : ℝ) * polynomial_height_term e α P k) := by
      rw [add_mul, mul_assoc (k : ℝ), div_mul_cancel₀ _ hD.ne']
      ring
    rw [e1]
    linarith
  rw [affine_height_eq_log_height_div_degree hα0]
  linarith

private theorem exp_poly_values_nonvanishing_bound {extension_set_of_finset : ℕ → ℕ} (hL : nontorsion_height_lower_bound_spec extension_set_of_finset) {n e : ℕ} {α : Fin n → K}
    {P : Fin n → Polynomial K} (hα : abc_tuple_condition α) (hP : ∀ i, (P i).natDegree ≤ e)
    {k m : ℕ} {ι : Fin m → Fin n} (hι : Function.Injective ι)
    (hz : ∀ l, (P (ι l)).eval (k : K) ≠ 0) (hm : 2 ≤ m) :
    (k : ℝ) ≤ extension_set_of_finset (Module.finrank ℚ K) * (affineHeight_1 (selected_polynomial_values α P ι k) + 2 * polynomial_height_term e α P k) := by
  have hH := log_height_estimate K
  obtain ⟨l₀, l₁, hl⟩ : ∃ l₀ l₁ : Fin m, l₀ ≠ l₁ := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have eva_108 : ι l₀ ≠ ι l₁ := fun h => hl (hι h)
  have ha₀ := hα.1 (ι l₀)
  have ha₁ := hα.1 (ι l₁)
  have hz₀ := hz l₀
  have hz₁ := hz l₁
  have hγ := hL K _ rfl (α (ι l₀) / α (ι l₁)) (div_ne_zero ha₀ ha₁) (hα.2 _ _ eva_108)
  have ten_101 : formHeight_1 ![(α (ι l₀) / α (ι l₁)) ^ k] = k * formHeight_1 ![α (ι l₀) / α (ι l₁)] := by
    rw [form_height_singleton_1, form_height_singleton_1, logHeight₁_pow, mul_div_assoc]
  have hy₁ : selected_polynomial_values α P ι k l₁ ≠ 0 := mul_ne_zero hz₁ (pow_ne_zero _ ha₁)
  have heq : (α (ι l₀) / α (ι l₁)) ^ k = (selected_polynomial_values α P ι k l₀ / selected_polynomial_values α P ι k l₁) *
      ((P (ι l₁)).eval (k : K) / (P (ι l₀)).eval (k : K)) := by
    simp only [selected_polynomial_values]
    rw [div_pow]
    field_simp
  have height_ratio_le : formHeight_1 ![(P (ι l₁)).eval (k : K) / (P (ι l₀)).eval (k : K)] ≤
      formHeight_1 ![(P (ι l₁)).eval (k : K)] + formHeight_1 ![(P (ι l₀)).eval (k : K)] := by
    have hinv : formHeight_1 ![((P (ι l₀)).eval (k : K))⁻¹] = formHeight_1 ![(P (ι l₀)).eval (k : K)] := by
      rw [form_height_singleton_1, form_height_singleton_1, logHeight₁_inv]
    rw [div_eq_mul_inv, ← hinv]
    exact hH.1 _ _
  have hlo_102 : (k : ℝ) * formHeight_1 ![α (ι l₀) / α (ι l₁)] ≤
      affineHeight_1 (selected_polynomial_values α P ι k) + 2 * polynomial_height_term e α P k := by
    rw [← ten_101, heq]
    have h1 := hH.1 (selected_polynomial_values α P ι k l₀ / selected_polynomial_values α P ι k l₁)
      ((P (ι l₁)).eval (k : K) / (P (ι l₀)).eval (k : K))
    have h2 := hH.2.2.2.1 m (selected_polynomial_values α P ι k) l₀ l₁ hy₁
    have h3 := eval_height_le_polynomial_term α P hP k (ι l₀)
    have h4 := eval_height_le_polynomial_term α P hP k (ι l₁)
    linarith
  have hc : (0 : ℝ) ≤ extension_set_of_finset (Module.finrank ℚ K) := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc (k : ℝ) = k * 1 := (mul_one _).symm
    _ ≤ k * ((extension_set_of_finset (Module.finrank ℚ K) : ℝ) * formHeight_1 ![α (ι l₀) / α (ι l₁)]) :=
        mul_le_mul_of_nonneg_left hγ hk
    _ = (extension_set_of_finset (Module.finrank ℚ K) : ℝ) * (k * formHeight_1 ![α (ι l₀) / α (ι l₁)]) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo_102 hc

private theorem exists_finite_place_exception_set {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (hα : ∀ i, α i ≠ 0) (hP : ∀ i, (P i).natDegree ≤ e) {k m : ℕ} (ι : Fin m → Fin n)
    (hz : ∀ l, (P (ι l)).eval (k : K) ≠ 0) :
    ∃ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (selected_polynomial_values α P ι k l) ≠ v (selected_polynomial_values α P ι k l')) → v ∈ T) ∧
        Real.log (finite_place_finset_weight T) ≤ 4 * (Module.finrank ℚ K : ℝ) * m * polynomial_height_term e α P k := by
  classical
  have hH := log_height_estimate K
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  let g : Fin m ⊕ Fin m → K := Sum.elim (fun l => α (ι l)) fun l => (P (ι l)).eval (k : K)
  have hg : ∀ q, g q ≠ 0 := by
    rintro (l | l)
    · exact hα (ι l)
    · exact hz l
  have hfin : {v : FinitePlace K | ∃ q, v (g q) ≠ 1}.Finite := by
    have hU : {v : FinitePlace K | ∃ q, v (g q) ≠ 1} =
        ⋃ q, Function.mulSupport fun v : FinitePlace K => v (g q) := by
      ext v
      simp [Function.mem_mulSupport]
    rw [hU]
    exact Set.finite_iUnion fun q => FinitePlace.hasFiniteMulSupport (hg q)
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rintro v ⟨l, l', hll⟩
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    by_contra hcon
    push_neg at hcon
    have h1 : ∀ l, v (selected_polynomial_values α P ι k l) = 1 := fun l => by
      have h_integrable_19 := hcon (Sum.inl l)
      have h_le_1280 := hcon (Sum.inr l)
      simp only [g, Sum.elim_inl, Sum.elim_inr] at h_integrable_19 h_le_1280
      simp only [selected_polynomial_values, map_mul, map_pow, h_integrable_19, h_le_1280, one_pow, mul_one]
    exact hll (by rw [h1 l, h1 l'])
  · let f : Fin m ⊕ Fin m → FinitePlace K → ℝ := fun q v =>
      if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0
    have h_lt_325 : ∀ v : FinitePlace K, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      fun v => Real.log_natCast_nonneg _
    have eq_zero_of_rat_mul_integral : ∀ q v, 0 ≤ f q v := fun q v => by
      by_cases h : v (g q) ≠ 1
      · simp only [f, if_pos h]
        exact h_lt_325 v
      · simp only [f, if_neg h]
        exact le_rfl
    have hsupp : ∀ q, Function.support (f q) ⊆ (hfin.toFinset : Set (FinitePlace K)) :=
      fun q v wed_100 => by
        rw [Function.mem_support] at wed_100
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        by_contra hcon
        apply wed_100
        have h1 : v (g q) = 1 := by
          by_contra h
          exact hcon ⟨q, h⟩
        simp [f, h1]
    have hq : ∀ q, (∑ᶠ v, f q v) ≤ 2 * (Module.finrank ℚ K : ℝ) * polynomial_height_term e α P k := fun q => by
      have h5 := hH.2.2.2.2 (g q) (hg q)
      rw [div_le_iff₀ hD] at h5
      have hgq : formHeight_1 ![g q] ≤ polynomial_height_term e α P k := by
        rcases q with l | l
        · exact (polynomial_height_condition_holds_9 K n α (ι l)).trans (form_height_le_polynomial_term α P k)
        · exact eval_height_le_polynomial_term α P hP k (ι l)
      have abv_100 : ∑ᶠ v, f q v ≤ 2 * formHeight_1 ![g q] * (Module.finrank ℚ K : ℝ) := h5
      nlinarith
    have h_loc_3903 : Real.log (finite_place_finset_weight hfin.toFinset) =
        ∑ v ∈ hfin.toFinset, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      unfold finite_place_finset_weight
      rw [Real.log_prod]
      intro v _
      exact Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
    rw [h_loc_3903]
    calc ∑ v ∈ hfin.toFinset, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
        ≤ ∑ v ∈ hfin.toFinset, ∑ q, f q v := Finset.sum_le_sum fun v wed_100 => by
          rw [Set.Finite.mem_toFinset] at wed_100
          obtain ⟨q, tangent_size_one_of_height_axioms⟩ := wed_100
          calc Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) = f q v := by
                simp only [f, if_pos tangent_size_one_of_height_axioms]
            _ ≤ ∑ q', f q' v :=
                Finset.single_le_sum (f := fun q' => f q' v) (fun q' _ => eq_zero_of_rat_mul_integral q' v) (Finset.mem_univ q)
      _ = ∑ q, ∑ v ∈ hfin.toFinset, f q v := Finset.sum_comm
      _ = ∑ q, ∑ᶠ v, f q v :=
          Finset.sum_congr rfl fun q _ => (finsum_eq_sum_of_support_subset (f q) (hsupp q)).symm
      _ ≤ ∑ _q : Fin m ⊕ Fin m, 2 * (Module.finrank ℚ K : ℝ) * polynomial_height_term e α P k :=
          Finset.sum_le_sum fun q _ => hq q
      _ = 4 * (Module.finrank ℚ K : ℝ) * m * polynomial_height_term e α P k := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring

private theorem exp_neg_height_le_abs (v : FinitePlace K) {a : K} (ha : a ≠ 0) :
    Real.exp (-((Module.finrank ℚ K : ℝ) * formHeight_1 ![a])) ≤ v a := by
  classical
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hva : 0 < v a := FinitePlace.pos_iff.mpr ha
  have hinv : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hfin : (Function.mulSupport fun v' : FinitePlace K => v' a⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport hinv
  have hsupp : Function.support (fun v' : FinitePlace K => Real.posLog (v' a⁻¹)) ⊆
      ((insert v hfin.toFinset : Finset (FinitePlace K)) : Set (FinitePlace K)) := by
    intro v' hv'
    rw [Function.mem_support] at hv'
    rw [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Set.Finite.mem_toFinset,
      Function.mem_mulSupport]
    right
    intro h1
    exact hv' (by rw [h1, Real.posLog_one])
  have hs : Real.posLog (v a⁻¹) ≤ ∑ᶠ v' : FinitePlace K, Real.posLog (v' a⁻¹) := by
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    exact Finset.single_le_sum (f := fun v' : FinitePlace K => Real.posLog (v' a⁻¹))
      (fun _ _ => Real.posLog_nonneg) (Finset.mem_insert_self v _)
  have hh : ∑ᶠ v' : FinitePlace K, Real.posLog (v' a⁻¹) ≤ logHeight₁ a := by
    rw [← logHeight₁_inv a]
    exact sum_finite_pos_log_le_height_2 a⁻¹
  have he : logHeight₁ a = (Module.finrank ℚ K : ℝ) * formHeight_1 ![a] := by
    rw [form_height_singleton_1]
    field_simp
  have h1 : Real.log (v a⁻¹) = -Real.log (v a) := by rw [map_inv₀, Real.log_inv]
  have h2 : Real.log (v a⁻¹) ≤ Real.posLog (v a⁻¹) := by
    rw [Real.posLog_apply]
    exact le_max_right _ _
  have exh_100 : -((Module.finrank ℚ K : ℝ) * formHeight_1 ![a]) ≤ Real.log (v a) := by linarith
  calc Real.exp (-((Module.finrank ℚ K : ℝ) * formHeight_1 ![a])) ≤ Real.exp (Real.log (v a)) :=
        Real.exp_le_exp.mpr exh_100
    _ = v a := Real.exp_log hva

theorem number_field_polynomial_bound_holds_3 : polynomial_height_term_estimates := by
  intro extension_set_of_finset hL K _ _ n e d hd hn α P hα hP k m ι hι hz
  subst hd
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hα0 : α ≠ 0 := fun h => hα.1 ⟨0, by omega⟩ (by rw [h]; rfl)
  refine ⟨height_base_vector_le hL hn hα, height_exp_poly_values_le α P hP hα0 k m ι,
    fun hm => exp_poly_values_nonvanishing_bound hL hα hP hι hz hm, exists_finite_place_exception_set α P hα.1 hP ι hz,
    fun w l => ?_, fun v l => ?_, polynomial_height_term_nonneg α P k, polynomial_height_term_le α P k⟩
  · have h := height_independence_condition_holds K w.embedding _ (hz l)
    rw [InfinitePlace.norm_embedding_eq] at h
    refine le_trans (Real.exp_le_exp.mpr ?_) h
    exact neg_le_neg (mul_le_mul_of_nonneg_left (eval_height_le_polynomial_term α P hP k (ι l)) hD.le)
  · refine le_trans (Real.exp_le_exp.mpr ?_) (exp_neg_height_le_abs v (hz l))
    exact neg_le_neg (mul_le_mul_of_nonneg_left (eval_height_le_polynomial_term α P hP k (ι l)) hD.le)

end w_arith.Roth_1.Subspace_1
