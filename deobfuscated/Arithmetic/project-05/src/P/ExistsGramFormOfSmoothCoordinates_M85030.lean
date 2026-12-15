module
public import P.LocalValuationCondition_M30898
public import P.NormPowEqNormCombine_M51217
public import P.FormalSeriesRelationLinearCombination_M15277
public import P.FormalRelationOfSectionGerm_M69788

@[expose] public section

namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations.local_valuation_of_absolute_value_extension
open ProperIntegralVariety w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.local_valuation_of_absolute_value_extension

section Norms
variable {F : Type} [Field F] [NumberField F]

private theorem norm_homogeneous_sum_le (hL : AbsoluteValueExtensionLaws) (w : Place_1 F) : ∀ {n : ℕ} (x : Fin n → F) (c : ℝ), 0 ≤ c →
    (∀ a, w.norm (x a) ≤ c) → w.norm (∑ a, x a) ≤ w.bound 2 ^ n * c := by
  intro n
  induction n with
  | zero =>
    intro x c hc _
    have h0 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
    simpa [h0] using hc
  | succ n ih =>
    intro x c hc hx
    have h2 : 1 ≤ w.bound 2 := ((hL F).2.1 w 2 1).1
    have ten_101 : 1 ≤ w.bound 2 ^ n := one_le_pow₀ h2
    rw [Fin.sum_univ_succ]
    refine (((hL F).1 w (x 0) (∑ a : Fin n, x a.succ)).2.2.2.2).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (ih _ c hc fun a => hx a.succ)) (zero_le_one.trans h2)
    exact (hx 0).trans (le_mul_of_one_le_left hc ten_101)

private theorem local_bound_le_product_bound (hL : AbsoluteValueExtensionLaws) (w : Place_1 F) {m n : ℕ} (N : Fin m → Fin n → ℕ+)
    (i : Fin m) (j : Fin n) : w.bound (N i j) ≤ w.bound (∏ i, ∏ j, N i j) :=
  (bound_le_bound_prod hL w (N i) j).trans (bound_le_bound_prod hL w (fun i => ∏ j, N i j) i)

private theorem sup_norm_le_local_bound (hL : AbsoluteValueExtensionLaws) (w : Place_1 F) {n m : ℕ} (u : Fin n → F) (v : Fin m → F)
    (c : Fin n → Fin m → F) (B : ℕ+) (hc : ∀ i j, w.norm (c i j) ≤ w.bound B) (huv : ∀ i, u i = ∑ j, c i j * v j) :
    ⨆ i, w.norm (u i) ≤ w.bound (2 ^ m * B) * ⨆ j, w.norm (v j) := by
  have hS : 0 ≤ ⨆ j, w.norm (v j) := Real.iSup_nonneg fun j => ((hL F).1 w (v j) 0).2.2.1
  have hB : 0 ≤ w.bound B := zero_le_one.trans ((hL F).2.1 w B 1).1
  refine Real.iSup_le (fun i => ?_) (mul_nonneg (zero_le_one.trans ((hL F).2.1 w _ 1).1) hS)
  rw [huv i, ((hL F).2.1 w (2 ^ m) B).2.1, place_bound_pow hL, mul_assoc]
  refine norm_homogeneous_sum_le hL w _ _ (mul_nonneg hB hS) fun j => ?_
  rw [((hL F).1 w _ _).1]
  exact mul_le_mul (hc i j) (le_ciSup (Finite.bddAbove_range fun j => w.norm (v j)) j) ((hL F).1 w _ 0).2.2.1 hB

private theorem log_bound_of_mutual_comparison (hL : AbsoluteValueExtensionLaws) (w : Place_1 F) {l S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S')
    {A B B' : ℕ+} (hA : |l + Real.log S'| ≤ Real.log (w.bound A)) (h₁ : S ≤ w.bound B * S')
    (h₂ : S' ≤ w.bound B' * S) : |l + Real.log S| ≤ Real.log (w.bound (A * B * B')) := by
  have hb : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N 1).1
  have eva_108 : ∀ N : ℕ+, w.bound N ≠ 0 := fun N => (one_pos.trans_le (hb N)).ne'
  rw [((hL F).2.1 w (A * B) B').2.1, ((hL F).2.1 w A B).2.1, Real.log_mul (mul_ne_zero (eva_108 A) (eva_108 B)) (eva_108 B'),
    Real.log_mul (eva_108 A) (eva_108 B)]
  have h_loc_6961 := Real.log_nonneg (hb B)
  have h_loc_13671 := Real.log_nonneg (hb B')
  rcases hS.eq_or_lt with rfl | hpos
  · have h0 : S' = 0 := le_antisymm (by simpa using h₂) hS'
    subst h0
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]
  · have h_lt_1150 : 0 < S' := by
      refine lt_of_le_of_ne hS' fun h0 => ?_
      rw [← h0, mul_zero] at h₁
      linarith
    have l₁ : Real.log S ≤ Real.log (w.bound B) + Real.log S' := by
      rw [← Real.log_mul (eva_108 B) h_lt_1150.ne']
      exact Real.log_le_log hpos h₁
    have l₂ : Real.log S' ≤ Real.log (w.bound B') + Real.log S := by
      rw [← Real.log_mul (eva_108 B') hpos.ne']
      exact Real.log_le_log h_lt_1150 h₂
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]

end Norms

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

private theorem local_generator_mem_stalk_ideal {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {n : ℕ}
    {h : Fin n → V.K} (hh : regular_on_affine_open Y U h) {x : V.X} (hx : x ∈ U.1) (i : Fin n) : h i ∈ point_function_set Y x := by
  classical
  refine (hh x hx (h i)).2 ⟨Pi.single i 1, fun j => ?_, by simp [Pi.single_apply]⟩
  rw [Pi.single_apply]
  split_ifs
  exacts [(localRing_1 x).one_mem, (localRing_1 x).zero_mem]

private theorem series_relation_of_mem {Y : V.X.IdealSheafData} {x : V.X} {f : V.K} (hf : f ∈ point_function_set Y x) :
    formal_series_relation x f := by
  obtain ⟨U, hx, a, -, rfl⟩ := hf
  exact ⟨_, rfl⟩

private theorem exists_gram_form_of_smooth_coordinates {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {n m : ℕ} {h : Fin n → V.K}
    {h' : Fin m → V.K} (hh : regular_on_affine_open Y U h) (hh' : regular_on_affine_open Y U' h') {x : V.X} (hx : x ∈ U.1)
    (hx' : x ∈ U'.1) : ∃ C : Fin n → Fin m → V.K, (∀ i j, formal_series_relation x (C i j)) ∧ ∀ i, h i = ∑ j, C i j * h' j := by
  choose C hC hsum using fun i => (hh' x hx' (h i)).1 (local_generator_mem_stalk_ideal hh hx i)
  exact ⟨C, hC, hsum⟩

end w_arith.MonotoneChainCompleteness.ArithmeticValuations.local_valuation_of_absolute_value_extension

namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations
open ProperIntegralVariety w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.local_valuation_of_absolute_value_extension w_arith.MonotoneChainCompleteness.ArithmeticValuations.local_valuation_of_absolute_value_extension

theorem valuation_extension_condition_holds_5 : local_valuation_of_absolute_value_extension := by
  intro hL hB _ k _ _ V Y l U n h s t hW hh ht N
  by_cases eva_108 : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ eva_108⟩
  choose matrix_transform_condition mem_succ_of_bounded_iteration hx variable_degree_and_coeff_le exists_nonarchimedean_product_approximation hxU hhx htx h_le_3333 using hW
  have h_loc_16179 : ∀ x, ∃ (C : Fin n → Fin (mem_succ_of_bounded_iteration x) → V.K) (D : Fin (mem_succ_of_bounded_iteration x) → Fin n → V.K), x ∈ U.1 →
      ((∀ i j, formal_series_relation x (C i j)) ∧ ∀ i, h i = ∑ j, C i j * hx x j) ∧
      ((∀ j i, formal_series_relation x (D j i)) ∧ ∀ j, hx x j = ∑ i, D j i * h i) := by
    intro x
    by_cases h_loc_4638 : x ∈ U.1
    · obtain ⟨C, hC⟩ := exists_gram_form_of_smooth_coordinates hh (hhx x) h_loc_4638 (hxU x)
      obtain ⟨D, hD⟩ := exists_gram_form_of_smooth_coordinates (hhx x) hh (hxU x) h_loc_4638
      exact ⟨C, D, fun _ => ⟨hC, hD⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h_loc_4638⟩
  choose C D hCD using h_loc_16179
  have hO : ∀ x, ∃ O : V.X.Opens, x ∈ O ∧ O ≤ (matrix_transform_condition x).1 ∧ (x ∈ U.1 → ∀ y ∈ O,
      (∀ i j, formal_series_relation y (C x i j)) ∧ ∀ j i, formal_series_relation y (D x j i)) := by
    intro x
    by_cases h_loc_4638 : x ∈ U.1
    · obtain ⟨O₁, h₁, h_loc_11790⟩ := exists_open_series_neighborhood (fun p : Fin n × Fin (mem_succ_of_bounded_iteration x) => C x p.1 p.2)
        fun p => (hCD x h_loc_4638).1.1 p.1 p.2
      obtain ⟨O₂, h₂, h_loc_12713⟩ := exists_open_series_neighborhood (fun p : Fin (mem_succ_of_bounded_iteration x) × Fin n => D x p.1 p.2)
        fun p => (hCD x h_loc_4638).2.1 p.1 p.2
      exact ⟨O₁ ⊓ O₂ ⊓ (matrix_transform_condition x).1, ⟨⟨h₁, h₂⟩, hxU x⟩, inf_le_right,
        fun _ y hy => ⟨fun i j => h_loc_11790 y hy.1.1 (i, j), fun j i => h_loc_12713 y hy.1.2 (j, i)⟩⟩
    · exact ⟨(matrix_transform_condition x).1, hxU x, le_rfl, fun h' => absurd h' h_loc_4638⟩
  choose O h_loc_13692 h_loc_13606 h_arg_3573 using hO
  obtain ⟨m, xa, g, c, hxa, hreg, hsum, ten_101⟩ := exists_local_series_data U O eva_108 fun x _ => h_loc_13692 x
  obtain ⟨M, hM⟩ := formal_series_relation_linear_combination hL hB ht g c (fun a y hy => (hreg a y hy).1)
    (fun a y hy => (hreg a y hy).2.1) hsum N
  have local_sq_error_cutoff_estimate : ∀ (a : Fin m) (f : V.K), (∀ y ∈ U.1, y ∈ O (xa a) → formal_series_relation y f) → ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F), P.pt ∈ U.1 →
        formal_series_relation P.pt f → (∀ j, w.norm (P.value_1 (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.value_1 (g a)) →
          w.norm (P.value_1 f) ≤ w.bound N' := by
    intro a f hf
    obtain ⟨e, he⟩ := ten_101 a f hf
    exact formal_relation_at_vanishing_point hL hB ht (fun y hy => (hreg a y hy).1) he N M
  have h_loc_13370 : ∀ x (j : Fin (variable_degree_and_coeff_le x)), ∀ y ∈ (matrix_transform_condition x).1, formal_series_relation y (exists_nonarchimedean_product_approximation x j) := fun x j =>
    (htx x (exists_nonarchimedean_product_approximation x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩)
  choose NT h_loc_17465 using fun a (j : Fin (variable_degree_and_coeff_le (xa a))) =>
    local_sq_error_cutoff_estimate a (exists_nonarchimedean_product_approximation (xa a) j) fun y _ hy => h_loc_13370 _ j y (h_loc_13606 _ hy)
  choose ideal_variable_locus h_loc_10562 using fun a (i : Fin n) (j : Fin (mem_succ_of_bounded_iteration (xa a))) =>
    local_sq_error_cutoff_estimate a (C (xa a) i j) fun y _ hy => (h_arg_3573 _ (hxa a) y hy).1 i j
  choose polynomial_witness_bound h_loc_9999 using fun a (j : Fin (mem_succ_of_bounded_iteration (xa a))) (i : Fin n) =>
    local_sq_error_cutoff_estimate a (D (xa a) j i) fun y _ hy => (h_arg_3573 _ (hxa a) y hy).2 j i
  choose compatible_submonoid h_loc_12515 using fun a => h_le_3333 (xa a) (∏ j, NT a j)
  refine ⟨∏ a, compatible_submonoid a * (2 ^ mem_succ_of_bounded_iteration (xa a) * ∏ i, ∏ j, ideal_variable_locus a i j) * (2 ^ n * ∏ j, ∏ i, polynomial_witness_bound a j i),
    fun F _ _ _ P w h_loc_16544 h_loc_19448 h_loc_11712 => ?_⟩
  obtain ⟨a, ha⟩ := hM F P w h_loc_16544 h_loc_11712
  have hga : is_unit_at P.pt (g a) := by
    refine P.value_ne_zero_iff_is_unit_at_1.1 fun h0 => ?_
    rw [h0, (((hL F).1 w 0 0).2.2.2.1).2 rfl, mul_zero] at ha
    exact absurd ha (by norm_num)
  have h_loc_11310 : P.pt ∈ O (xa a) := (hreg a P.pt h_loc_16544).2.2 hga
  have hPx : P.pt ∈ (matrix_transform_condition (xa a)).1 := h_loc_13606 _ h_loc_11310
  have h_analytic_53 := h_loc_12515 a F P w hPx h_loc_19448 fun j =>
    (h_loc_17465 a j F P w h_loc_16544 (h_loc_13370 _ j _ hPx) h_loc_11712 ha).trans (bound_le_bound_prod hL w (NT a) j)
  have h_le_822 := (h_arg_3573 _ (hxa a) _ h_loc_11310).1
  have h_loc_19178 := (h_arg_3573 _ (hxa a) _ h_loc_11310).2
  have h_mem_8 : ∀ i, formal_series_relation P.pt (h i) := fun i =>
    series_relation_of_mem (local_generator_mem_stalk_ideal hh h_loc_16544 i)
  have h_loc_1619 : ∀ j, formal_series_relation P.pt (hx (xa a) j) := fun j =>
    series_relation_of_mem (local_generator_mem_stalk_ideal (hhx _) hPx j)
  have h₁ := sup_norm_le_local_bound hL w (fun i => P.value_1 (h i)) (fun j => P.value_1 (hx (xa a) j))
    (fun i j => P.value_1 (C (xa a) i j)) (∏ i, ∏ j, ideal_variable_locus a i j)
    (fun i j => (h_loc_10562 a i j F P w h_loc_16544 (h_le_822 i j) h_loc_11712 ha).trans (local_bound_le_product_bound hL w (ideal_variable_locus a) i j))
    fun i => by
      rw [(hCD _ (hxa a)).1.2 i, function_field_specialization P _ fun j => (localRing_1 P.pt).mul_mem (h_le_822 i j) (h_loc_1619 j)]
      exact Finset.sum_congr rfl fun j _ => P.theta_eq_base_mul_eval (h_le_822 i j) (h_loc_1619 j)
  have h₂ := sup_norm_le_local_bound hL w (fun j => P.value_1 (hx (xa a) j)) (fun i => P.value_1 (h i))
    (fun j i => P.value_1 (D (xa a) j i)) (∏ j, ∏ i, polynomial_witness_bound a j i)
    (fun j i => (h_loc_9999 a j i F P w h_loc_16544 (h_loc_19178 j i) h_loc_11712 ha).trans (local_bound_le_product_bound hL w (polynomial_witness_bound a) j i))
    fun j => by
      rw [(hCD _ (hxa a)).2.2 j, function_field_specialization P _ fun i => (localRing_1 P.pt).mul_mem (h_loc_19178 j i) (h_mem_8 i)]
      exact Finset.sum_congr rfl fun i _ => P.theta_eq_base_mul_eval (h_loc_19178 j i) (h_mem_8 i)
  have bounded_field_representation_one : 1 ≤ w.bound (compatible_submonoid a * (2 ^ mem_succ_of_bounded_iteration (xa a) * ∏ i, ∏ j, ideal_variable_locus a i j) * (2 ^ n * ∏ j, ∏ i, polynomial_witness_bound a j i)) :=
    ((hL F).2.1 w _ 1).1
  exact (log_bound_of_mutual_comparison hL w (Real.iSup_nonneg fun i => ((hL F).1 w _ 0).2.2.1)
    (Real.iSup_nonneg fun j => ((hL F).1 w _ 0).2.2.1) h_analytic_53 h₁ h₂).trans
    (Real.log_le_log (one_pos.trans_le bounded_field_representation_one) (bound_le_bound_prod hL w
      (fun a => compatible_submonoid a * (2 ^ mem_succ_of_bounded_iteration (xa a) * ∏ i, ∏ j, ideal_variable_locus a i j) * (2 ^ n * ∏ j, ∏ i, polynomial_witness_bound a j i)) a))

end w_arith.MonotoneChainCompleteness.ArithmeticValuations
