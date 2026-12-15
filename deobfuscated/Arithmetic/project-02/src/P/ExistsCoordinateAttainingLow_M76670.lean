import P.TendstoOfFlatValuationTransfer_M36406

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section h_arg_3717

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] [Fintype ι]
  [Fintype κ] {t : Ω}

theorem finite_valuation_exponents (s : ι → F) (P : Place_1 Ω F) : {n | ∃ i, s i ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (s i) = n}.Finite :=
  (Set.finite_range fun i => P.valuation_pow_degree_le_of_total_degree_le (s i)).subset fun n ⟨i, _, hi⟩ => ⟨i, hi⟩

theorem exists_coordinate_attaining_low {s : ι → F} (hs : s ≠ 0) (P : Place_1 Ω F) : ∃ i, s i ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (s i) = low s P := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h := Int.csInf_mem (s := {n | ∃ i, s i ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (s i) = n}) ⟨_, i, hi, rfl⟩ (finite_valuation_exponents s P).bddBelow
  exact h

theorem low_le_order {s : ι → F} (P : Place_1 Ω F) {i : ι} (hi : s i ≠ 0) : low s P ≤ P.valuation_pow_degree_le_of_total_degree_le (s i) :=
  csInf_le (finite_valuation_exponents s P).bddBelow ⟨i, hi, rfl⟩

theorem order_ge_low (s : ι → F) (P : Place_1 Ω F) (i : ι) : P.finrank_le_sum_local_contributions (low s P) (s i) := by
  by_cases hi : s i = 0
  · exact Or.inl hi
  · exact Or.inr (low_le_order P hi)

theorem finite_support_neg_low (hC : Bou_101) {s : ι → F} (hs : s ≠ 0) :
    (Function.support fun P : Place_1 Ω F => -low s P).Finite := by
  have hfin : ∀ i, {P : Place_1 Ω F | s i ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (s i) ≠ 0}.Finite := by
    intro i
    by_cases hi : s i = 0
    · simp [hi]
    · exact (hC.algebraic_relation Ω F (s i) hi).subset fun P hP => hP.2
  refine (Set.finite_iUnion hfin).subset ?_
  intro P hP
  rw [Function.mem_support] at hP
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  by_contra hn
  simp only [not_exists, not_and, not_not] at hn
  obtain ⟨i, hi, e⟩ := exists_coordinate_attaining_low hs P
  exact hP (by rw [← e, hn i hi, neg_zero])

theorem derivation_matrix_eq_neg_low (hC : Bou_101) {s : ι → F} (hs : s ≠ 0) (P : Place_1 Ω F) : exists_linear_derivation_matrix Ω s P = -low s P := by
  unfold exists_linear_derivation_matrix
  rw [IntermediateFieldIndependence_2.CartierDivisor.divisor_of_function_apply _ (finite_support_neg_low hC hs)]

theorem det_product_choice_ne_zero (hC : Bou_101) {s : ι → F} (hs : s ≠ 0) (P : Place_1 Ω F) (b : Valuation Ω ℝ≥0) :
    exists_column_choice_for_det_product s P b ≠ 0 := by
  obtain ⟨i, hi, e⟩ := exists_coordinate_attaining_low hs P
  obtain ⟨-, -, h3⟩ := normalized_element_order_zero_and_val_ne_zero hC P hi
  rw [e] at h3
  have h4 : 0 < b (P.val (s i / P.exists_bounded_homogeneous_reduction ^ low s P)) := pos_iff_ne_zero.2 ((map_ne_zero b).2 h3)
  exact (h4.trans_le (Finset.le_sup (f := fun i => b (P.val (s i / P.exists_bounded_homogeneous_reduction ^ low s P))) (Finset.mem_univ i))).ne'

theorem order_sup_eq_min {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : eta_100 (x ⊔ y) = min (eta_100 x) (eta_100 y) := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.2 h, min_eq_right (fin_104 hx h)]
  · rw [sup_eq_left.2 h, min_eq_left (fin_104 hy h)]

theorem local_sup_extension_bound (hm : ValuationActionHypotheses L t) {J : Type} (c : J → Ω) :
    ∀ T : Finset J, T.Nonempty → (∀ j ∈ T, c j ≠ 0) → Isn_100 (fun b : AbsoluteValueExtensionPoint L t => eta_100 (T.sup fun j => b.1 (c j))) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a T ha ih =>
    intro _ hc
    have h1 := (hm.product (c a) (hc a (Finset.mem_insert_self a T))).1
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simpa using h1
    · have h2 := ih hT fun j hj => hc j (Finset.mem_insert_of_mem hj)
      have h3 := Isn_100.map₂ hm.both (fun u v => min u v) (by simp) h1 h2
      refine (congrArg Isn_100 (funext fun b => ?_)).mpr h3
      obtain ⟨j, hj⟩ := hT
      have hp : 0 < T.sup fun j => b.1 (c j) :=
        (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 (hc j (Finset.mem_insert_of_mem hj)))).trans_le
          (Finset.le_sup (f := fun j => b.1 (c j)) hj)
      rw [Finset.sup_insert]
      exact order_sup_eq_min (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 (hc a (Finset.mem_insert_self a T)))) hp

theorem sup_eq_sup_filter_ne_zero {J : Type} [Fintype J] (b : Valuation Ω ℝ≥0) (c : J → Ω) :
    (Finset.univ.sup fun j => b (c j)) = (Finset.univ.filter fun j => c j ≠ 0).sup fun j => b (c j) := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    by_cases hj : c j = 0
    · simp [hj]
    · exact Finset.le_sup (f := fun j => b (c j)) (by simp [hj])
  · exact Finset.sup_mono (Finset.filter_subset _ _)

theorem column_choice_ratio_bound (k : NormalLevelSubgroup) (ht : TrivialPolynomialReduction L t) {s : ι → F} (hs : s ≠ 0) (P : Place_1 Ω F) :
    Isn_100 (fun b : AbsoluteValueExtensionPoint L t => eta_100 (exists_column_choice_for_det_product s P b.1)) := by
  obtain ⟨i, hi, e⟩ := exists_coordinate_attaining_low hs P
  obtain ⟨-, -, h3⟩ := normalized_element_order_zero_and_val_ne_zero k.has_100 P hi
  rw [e] at h3
  have h := local_sup_extension_bound (k.valuation_matrix_of_block_normal_form ht) (fun i => P.val (s i / P.exists_bounded_homogeneous_reduction ^ low s P))
    (Finset.univ.filter fun j => P.val (s j / P.exists_bounded_homogeneous_reduction ^ low s P) ≠ 0) ⟨i, by simp [h3]⟩
    (fun j hj => (Finset.mem_filter.1 hj).2)
  refine (congrArg Isn_100 (funext fun b => ?_)).mpr h
  exact congrArg eta_100 (sup_eq_sup_filter_ne_zero b.1 (fun i => P.val (s i / P.exists_bounded_homogeneous_reduction ^ low s P)))

theorem affine_height_nonneg_1 (k : NormalLevelSubgroup) (ht : TrivialPolynomialReduction L t) {s : ι → F} (hs : s ≠ 0) (P : Place_1 Ω F) :
    0 ≤ affineHeight_1 L s t P := by
  obtain ⟨i, hi, e⟩ := exists_coordinate_attaining_low hs P
  obtain ⟨-, -, h3⟩ := normalized_element_order_zero_and_val_ne_zero k.has_100 P hi
  rw [e] at h3
  have hm := k.valuation_matrix_of_block_normal_form ht
  have hp := hm.product _ h3
  have hle := hm.valuation_extension_condition_77.mono hm.both (column_choice_ratio_bound k ht hs P) hp.1 fun b => fin_104
    (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 h3))
    (Finset.le_sup (f := fun i => b.1 (P.val (s i / P.exists_bounded_homogeneous_reduction ^ low s P))) (Finset.mem_univ i))
  unfold affineHeight_1
  linarith [hp.2]

theorem coordinate_divisor_degree_nonneg (k : NormalLevelSubgroup) {s : ι → F} (hs : s ≠ 0) : 0 ≤ (exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h : 0 ≤ (hol_100 Ω (s i) + exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels := Finsupp.sum_nonneg fun P _ => by
    show 0 ≤ (hol_100 Ω (s i) + exists_linear_derivation_matrix Ω s) P
    rw [Finsupp.add_apply, IntermediateFieldIndependence_2.holomorphic_order_eq_valuation_exponent k.has_100.algebraic_relation hi, derivation_matrix_eq_neg_low k.has_100 hs]
    linarith [low_le_order P hi]
  rw [CartierDivisor.support_partial_degree_add, k.has_100.algebra_condition_12 Ω F (s i) hi] at h
  linarith

theorem filtered_span_mem_divisor_space (k : NormalLevelSubgroup) {s : ι → F} (hs : s ≠ 0) (l : ι → L) : filtered_span_power_bound Ω s l ∈ galois_double_theta_translate Ω (exists_linear_derivation_matrix Ω s) := by
  rw [k.has_100.algebraic_extension_condition_1 Ω F (exists_linear_derivation_matrix Ω s) (filtered_span_power_bound Ω s l)]
  intro P
  rw [derivation_matrix_eq_neg_low k.has_100 hs, neg_neg]
  unfold filtered_span_power_bound
  refine P.local_bound_sum k.has_100.to_add_valuation_1 _ _ _ fun i _ => ?_
  by_cases hl : algebraMap L Ω (l i) = 0
  · exact Or.inl (by simp [algebraic_relation_of_cofinite_specializations, hl])
  · by_cases hi : s i = 0
    · exact Or.inl (by simp [hi])
    · refine Or.inr ?_
      rw [algebraic_relation_of_cofinite_specializations, P.valuation_mul_constant k.has_100.intermediate_field_polynomial_condition_holds_6 k.has_100.field_algebra_condition hl (s i)]
      exact low_le_order P hi

theorem coordinate_divisor_degree_eq (k : NormalLevelSubgroup) (s : ι → F) {σ : F} (hσ : σ ≠ 0) : (homogeneous_pullback_vanishing Ω s σ).finrank_adjoin_le_card_of_galois_labels = (exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels := by
  rw [homogeneous_pullback_vanishing, CartierDivisor.support_partial_degree_add, k.has_100.algebra_condition_12 Ω F σ hσ, zero_add]

theorem mem_divisor_space_iff_nonneg_vanishing (k : NormalLevelSubgroup) {s : ι → F} (hs : s ≠ 0) {σ : F} (hσ : σ ≠ 0) :
    σ ∈ galois_double_theta_translate Ω (exists_linear_derivation_matrix Ω s) ↔ 0 ≤ homogeneous_pullback_vanishing Ω s σ := by
  rw [k.has_100.algebraic_extension_condition_1 Ω F (exists_linear_derivation_matrix Ω s) σ, Finsupp.le_def]
  refine forall_congr' fun P => ?_
  rw [P.filtration_iff_le_valuation hσ]
  simp only [homogeneous_pullback_vanishing, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply,
    IntermediateFieldIndependence_2.holomorphic_order_eq_valuation_exponent k.has_100.algebraic_relation hσ, derivation_matrix_eq_neg_low k.has_100 hs]
  constructor <;> intro h <;> linarith

section Range

variable {s : ι → F} {s' : κ → F}

theorem exists_preimage_of_range_eq_2 (h : Set.range s' = Set.range s) (i : κ) : ∃ j, s j = s' i := by
  have : s' i ∈ Set.range s := by rw [← h]; exact Set.mem_range_self i
  exact this

theorem exists_preimage_of_range_eq_1 (h : Set.range s' = Set.range s) (i : ι) : ∃ j, s' j = s i := by
  have : s i ∈ Set.range s' := by rw [h]; exact Set.mem_range_self i
  exact this

theorem low_eq_of_range_eq (h : Set.range s' = Set.range s) (P : Place_1 Ω F) : low s' P = low s P := by
  unfold low
  congr 1
  ext n
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := exists_preimage_of_range_eq_2 h i
    exact ⟨j, by rw [hj]; exact hi, by rw [hj]⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := exists_preimage_of_range_eq_1 h i
    exact ⟨j, by rw [hj]; exact hi, by rw [hj]⟩

theorem sup_eq_of_range_eq {M : Type} [SemilatticeSup M] [OrderBot M] (h : Set.range s' = Set.range s) (f : F → M) :
    (Finset.univ.sup fun i => f (s' i)) = Finset.univ.sup fun i => f (s i) := by
  have e : Finset.univ.image s' = Finset.univ.image s := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.1 h a
  calc (Finset.univ.sup fun i => f (s' i)) = (Finset.univ.image s').sup f := (Finset.sup_image _ _ _).symm
    _ = (Finset.univ.image s).sup f := by rw [e]
    _ = _ := Finset.sup_image _ _ _

theorem derivation_matrix_eq_of_range_eq (h : Set.range s' = Set.range s) : exists_linear_derivation_matrix Ω s' = exists_linear_derivation_matrix Ω s := by
  simp only [exists_linear_derivation_matrix, low_eq_of_range_eq h]

theorem column_choice_eq_of_range_eq (h : Set.range s' = Set.range s) (P : Place_1 Ω F) (b : Valuation Ω ℝ≥0) :
    exists_column_choice_for_det_product s' P b = exists_column_choice_for_det_product s P b := by
  unfold exists_column_choice_for_det_product
  rw [low_eq_of_range_eq h P]
  exact sup_eq_of_range_eq h fun a => b (P.val (a / P.exists_bounded_homogeneous_reduction ^ low s P))

theorem valuation_at_level_eq_of_range_eq (h : Set.range s' = Set.range s) (n : ℕ) (b : Valuation Ω ℝ≥0) (φ : F) :
    valuation_at_level s' n b φ = valuation_at_level s n b φ := by
  unfold valuation_at_level
  have key : ∀ (V : ValuationSubring F) (c : Ω),
      (∃ i, ∃ a ∈ V, φ = c • (a * s' i ^ n)) ↔ ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n) := by
    intro V c
    constructor
    · rintro ⟨i, a, ha, e⟩
      obtain ⟨j, hj⟩ := exists_preimage_of_range_eq_2 h i
      exact ⟨j, a, ha, by rw [hj]; exact e⟩
    · rintro ⟨i, a, ha, e⟩
      obtain ⟨j, hj⟩ := exists_preimage_of_range_eq_1 h i
      exact ⟨j, a, ha, by rw [hj]; exact e⟩
  simp only [key]

theorem coordinate_relations_of_range_eq (h : Set.range s' = Set.range s) {Φ : Finset F} (hc : field_coordinate_relations Φ s) : field_coordinate_relations Φ s' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc.1
  obtain ⟨j, hj⟩ := exists_preimage_of_range_eq_1 h i
  refine ⟨Function.ne_iff.2 ⟨j, by rw [hj]; exact hi⟩, fun a c => ?_⟩
  obtain ⟨a', ha⟩ := exists_preimage_of_range_eq_2 h a
  obtain ⟨c', hc'⟩ := exists_preimage_of_range_eq_2 h c
  rw [← ha, ← hc']
  exact hc.2 a' c'

theorem prime_power_window_of_range_eq (h : Set.range s' = Set.range s) {Φ : Finset F} {σ : F} (hg : Num_100 L t Φ s σ) :
    Num_100 L t Φ s' σ := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨h1, by rw [derivation_matrix_eq_of_range_eq h]; exact h2, fun b => ?_⟩
  obtain ⟨S, M, r, hM, hF, wed_100⟩ := h3 b
  refine ⟨S, M, r, hM, hF, fun i => ?_⟩
  rw [wed_100 i]
  congr 1
  exact (sup_eq_of_range_eq h fun a => M.v i a).symm

end Range

end h_arg_3717

theorem analytic_field_property_1 : evaluation_derivative_linear_combination := by
  intro k L Ω F _ _ _ _ _ _ t ht ι _ s hs
  refine ⟨fun P => ⟨derivation_matrix_eq_neg_low k.has_100 hs P, order_ge_low s P, exists_coordinate_attaining_low hs P,
    fun b => det_product_choice_ne_zero k.has_100 hs P b.1, column_choice_ratio_bound k ht hs P, affine_height_nonneg_1 k ht hs P⟩,
    coordinate_divisor_degree_nonneg k hs, filtered_span_mem_divisor_space k hs, fun σ hσ => ⟨coordinate_divisor_degree_eq k s hσ, mem_divisor_space_iff_nonneg_vanishing k hs hσ⟩,
    fun κ _ s' h => ⟨derivation_matrix_eq_of_range_eq h, funext fun P => by simp only [affineHeight_1, column_choice_eq_of_range_eq h],
      fun n b => funext (valuation_at_level_eq_of_range_eq h n b), fun Φ => ⟨coordinate_relations_of_range_eq h, fun σ hσ => prime_power_window_of_range_eq h hσ⟩⟩⟩

end w_arith.ValuedFieldExtensions_5.Inter
