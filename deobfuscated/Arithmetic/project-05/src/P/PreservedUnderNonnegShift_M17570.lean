module

public import P.PadicComplexValuation_M36468

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

namespace square_corner_polynomial_order_condition
variable {𝓛 : FiniteAdditiveEncoding} {RationalMatrixFamilyBounds FiniteComparisonData : Type}

abbrev GeneratedFunctionAlgebra (𝓛 : FiniteAdditiveEncoding) := modular_matrix_space 𝓛.T × (𝓛.integer_index ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction)
abbrev AlgebraicCoordinateData (𝓛 : FiniteAdditiveEncoding) := modular_matrix_space 𝓛.T × Fin 𝓛.ArithmeticProjectorData

structure ComparisonIndexing {fin_200 EvenHeightInequalities I : Type} (tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) (select_player_value : I → Option FiniteComparisonData) : Prop where
  inj : ∀ i i' t, select_player_value i = some t → select_player_value i' = some t → i = i'
  used : ∀ t, (∃ i, select_player_value i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))

variable (ν : RationalMatrixFamilyBounds ≃ GeneratedFunctionAlgebra 𝓛) (select_player_value : AlgebraicCoordinateData 𝓛 → Option FiniteComparisonData)
def eval_tagged_role (n : 𝓛.NormalizedWeightCoordinates) : Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (select_player_value (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
def split_two_indices (z : RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool) : Option 𝓛.NormalizedWeightCoordinates :=
  if h : ∃ n, eval_tagged_role ν select_player_value n = some z then some h.choose else none
def split_index_of_tags (separating_coordinates_smul : 𝓛.fin_200 → 𝓛.iterated_ratio_closure → F) (tg : 𝓛.fin_200 → 𝓛.EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) : SplitIndexSystem 𝓛 :=
  ⟨separating_coordinates_smul, fun j s => (tg j s).bind (split_two_indices ν select_player_value)⟩
def optional_matrix_value (o : Option RationalMatrixFamilyBounds) : F := algebraic_independent_of_adjoin_eq_top (∃ w : modular_matrix_space 𝓛.T × 𝓛.integer_index, o = some (ν.symm (w.1, .inl w.2)))
def preserved_under_nonneg_shift (o : GeneratedFunctionAlgebra 𝓛) : 𝓛.NormalizedWeightCoordinates := (o.1, o.2.map id .inr)

lemma eval_tagged_role_left (o : RationalMatrixFamilyBounds) : eval_tagged_role ν select_player_value (preserved_under_nonneg_shift (ν o)) = some (.inl o) := by
  obtain ⟨⟨g, q | a⟩, rfl⟩ := ν.symm.surjective o <;> simp [eval_tagged_role, preserved_under_nonneg_shift]
lemma nonnegative_shift_preserves_condition : (preserved_under_nonneg_shift (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ <;> simp [preserved_under_nonneg_shift]

variable {ν select_player_value} {separating_coordinates_smul : 𝓛.fin_200 → 𝓛.iterated_ratio_closure → F} {tg : 𝓛.fin_200 → 𝓛.EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)} (ho : ComparisonIndexing tg select_player_value)
include ho

lemma tagged_role_injective_on_success {n n' z} (h : eval_tagged_role ν select_player_value n = some z) (h' : eval_tagged_role ν select_player_value n' = some z) : n = n' := by
  rw [← h'] at h
  have hz : eval_tagged_role ν select_player_value n' ≠ none := by simp [h']
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;>
    simp only [eval_tagged_role, Sum.elim_inl, Sum.elim_inr] at h hz
  case inr.inl.inr.inl =>
    rcases e : select_player_value (g, r) with _ | t <;> rcases e' : select_player_value (g', r') with _ | t' <;> simp [e, e'] at h hz
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ho.inj _ _ _ e e')
    rfl
  all_goals first | (simp at h; done) | simpa using h

lemma selected_index_iff_tagged_evaluation {z n} : split_two_indices ν select_player_value z = some n ↔ eval_tagged_role ν select_player_value n = some z := by
  unfold split_two_indices
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg _ (tagged_role_injective_on_success ho h.choose_spec e)⟩
  · simpa using fun e => h ⟨n, e⟩

lemma tagged_value_eq_some_iff {j s n} : (split_index_of_tags ν select_player_value separating_coordinates_smul tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ eval_tagged_role ν select_player_value n = some z := by
  simp only [split_index_of_tags, Option.bind_eq_some_iff, selected_index_iff_tagged_evaluation ho]

lemma select_player_value_inl (o : RationalMatrixFamilyBounds) : split_two_indices ν select_player_value (.inl o) = some (preserved_under_nonneg_shift (ν o)) := (selected_index_iff_tagged_evaluation ho).2 (eval_tagged_role_left ..)
lemma split_indices_of_selected {i t} (h : select_player_value i = some t) (b) :
    split_two_indices ν select_player_value (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := (selected_index_iff_tagged_evaluation ho).2 (by simp [eval_tagged_role, h])

variable [Fintype FiniteComparisonData] {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} {v : (RationalMatrixFamilyBounds → BoundedLatticePairs (𝓛.l + 1)) → DifferentialHeightData} (hw : matrix_witness_selector E separating_coordinates_smul tg v)
include hw

omit ho in
lemma tag_injective_of_some {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  refine Prod.mk.inj (?_ : (j, s) = (j', s'))
  rcases z with o | ⟨t, b⟩
  · exact (hw.1 o).unique h h'
  · exact ((hw.2.1 t).resolve_right (fun o => o b j s h) b).unique h h'

lemma selected_iff_target_exists (t b) : (∃ i, select_player_value i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  have k : ∀ b b', (∃ j s, tg j s = some (.inr (t, b))) → ∃ j s, tg j s = some (.inr (t, b')) :=
    fun b b' ⟨j, s, h⟩ => let ⟨p, e, _⟩ := (hw.2.1 t).resolve_right (fun o => o b j s h) b'; ⟨p.1, p.2, e⟩
  exact (ho.used t).trans ⟨k _ _, k _ _⟩

lemma exists_tag_of_evaluation {n z} (h : eval_tagged_role ν select_player_value n = some z) : ∃ j s, tg j s = some z := by
  rcases z with o | ⟨t, b⟩
  · exact let ⟨p, e, _⟩ := hw.1 o; ⟨p.1, p.2, e⟩
  · refine (selected_iff_target_exists ho hw t b).1 ?_
    obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [eval_tagged_role] at h
    exact ⟨_, h.1⟩

lemma selected_weight_index_eq_some {j s n} (h : (split_index_of_tags ν select_player_value separating_coordinates_smul tg).src j s = some n) :
    (split_index_of_tags ν select_player_value separating_coordinates_smul tg).selected_weight_index n = some j.2.1 := by
  have e : ∃ p : 𝓛.fin_200 × 𝓛.EvenHeightInequalities, (split_index_of_tags ν select_player_value separating_coordinates_smul tg).src p.1 p.2 = some n := ⟨(j, s), h⟩
  obtain ⟨z, a, b⟩ := (tagged_value_eq_some_iff ho).1 h
  obtain ⟨z', a', b'⟩ := (tagged_value_eq_some_iff ho).1 e.choose_spec
  obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
  rw [SplitIndexSystem.selected_weight_index, dite_eq_left e, (tag_injective_of_some hw a a').1]

lemma selected_index_none_iff {n} : (split_index_of_tags ν select_player_value separating_coordinates_smul tg).selected_weight_index n = none ↔ eval_tagged_role ν select_player_value n = none := by
  rcases e : eval_tagged_role ν select_player_value n with _ | z
  · simp [SplitIndexSystem.selected_weight_index, tagged_value_eq_some_iff ho, e]
  · obtain ⟨j, s, h⟩ := exists_tag_of_evaluation ho hw e
    simp [selected_weight_index_eq_some ho hw ((tagged_value_eq_some_iff ho).2 ⟨z, h, e⟩)]

lemma selected_index_has_tag_witness {n c} (h : (split_index_of_tags ν select_player_value separating_coordinates_smul tg).selected_weight_index n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = eval_tagged_role ν select_player_value n := by
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (mt (selected_index_none_iff (ν := ν) (n := n) ho hw).2 (by simp [h]))
  obtain ⟨j, s, a⟩ := exists_tag_of_evaluation ho hw e
  exact ⟨j, s, Option.some.inj ((selected_weight_index_eq_some ho hw ((tagged_value_eq_some_iff ho).2 ⟨z, a, e⟩)).symm.trans h), a.trans e.symm⟩

omit ho in
lemma total_left_tag_weight_bound : ∑ p, wt (fun s => optional_matrix_value ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have e : ∑ p, wt (fun s => optional_matrix_value ν ((tg p s).bind Sum.getLeft?)) =
      #{p : 𝓛.fin_200 × 𝓛.EvenHeightInequalities | optional_matrix_value ν ((tg p.1 p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := 𝓛.fin_200)]
  have k : ∀ p : 𝓛.fin_200 × 𝓛.EvenHeightInequalities, ∃ w : Option (modular_matrix_space 𝓛.T × 𝓛.integer_index), optional_matrix_value ν ((tg p.1 p.2).bind Sum.getLeft?) = 1 →
      ∃ u, w = some u ∧ tg p.1 p.2 = some (.inl (ν.symm (u.1, .inl u.2))) := fun p => by
    by_cases h : optional_matrix_value ν ((tg p.1 p.2).bind Sum.getLeft?) = 1
    · obtain ⟨u, hu⟩ := indicator_eq_one_iff_2.1 h
      exact ⟨some u, fun _ => ⟨u, rfl, by simpa [Option.bind_eq_some_iff] using hu⟩⟩
    · exact ⟨none, (absurd · h)⟩
  choose w hw' using k
  rw [e]
  refine (card_le_card_of_injOn (t := univ.map .some) w (fun p hp => ?_) fun p hp p' hp' o => ?_).trans (by simp)
  · obtain ⟨u, a, -⟩ := hw' p (by simpa using hp)
    simp [a]
  · obtain ⟨u, a, b⟩ := hw' p (by simpa using hp)
    obtain ⟨u', a', b'⟩ := hw' p' (by simpa using hp')
    obtain rfl : u = u' := Option.some.inj (a.symm.trans (o.trans a'))
    exact Prod.ext (tag_injective_of_some hw b b').1 (tag_injective_of_some hw b b').2

lemma selected_fiber_card_le_tag_weight (c) : #{o : modular_matrix_space 𝓛.T × 𝓛.integer_index | (split_index_of_tags ν select_player_value separating_coordinates_smul tg).selected_weight_index (o.1, .inl o.2) = some c} ≤
    ∑ a : modular_matrix_space 𝓛.T × 𝓛.complex_parameter_condition_1, wt fun s => optional_matrix_value ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have e : ∑ a : modular_matrix_space 𝓛.T × 𝓛.complex_parameter_condition_1, wt (fun s => optional_matrix_value ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{p : (modular_matrix_space 𝓛.T × 𝓛.complex_parameter_condition_1) × 𝓛.EvenHeightInequalities | optional_matrix_value ν ((tg (p.1.1, c, p.1.2) p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := modular_matrix_space 𝓛.T × 𝓛.complex_parameter_condition_1)]
  rw [e, ← card_image_of_injective _ (f := fun o : modular_matrix_space 𝓛.T × 𝓛.integer_index =>
    (some (.inl (ν.symm (o.1, .inl o.2))) : Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool))) (fun o o' h => by simpa [Prod.ext_iff] using h)]
  refine le_trans (card_le_card fun z hz => ?_) (card_image_le (f := fun p => tg (p.1.1, c, p.1.2) p.2))
  obtain ⟨o, h, rfl⟩ := mem_image.1 hz
  obtain ⟨j, s, rfl, a⟩ := selected_index_has_tag_witness ho hw (mem_filter.1 h).2
  refine mem_image.2 ⟨((j.1, j.2.2), s), mem_filter.2 ⟨mem_univ _, ?_⟩, a⟩
  exact indicator_eq_one_iff_2.2 ⟨o, by rw [show tg _ _ = _ from a]; rfl⟩

lemma tag_weight_sum_le (h4 : card 𝓛.EvenHeightInequalities ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : modular_matrix_space 𝓛.T × 𝓛.complex_parameter_condition_1, wt (fun s => optional_matrix_value ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => optional_matrix_value ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.EvenHeightInequalities) :
    (split_index_of_tags ν select_player_value separating_coordinates_smul tg).AffineRelationSystem := by
  refine ⟨fun n j s j' s' h h' => ?_, fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · obtain ⟨z, a, b⟩ := (tagged_value_eq_some_iff ho).1 h
    obtain ⟨z', a', b'⟩ := (tagged_value_eq_some_iff ho).1 h'
    obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
    exact tag_injective_of_some hw a a'
  · simp [selected_index_none_iff ho hw, eval_tagged_role]
  · simp [selected_index_none_iff ho hw, eval_tagged_role]
  · simp [selected_index_none_iff ho hw, eval_tagged_role]
  · refine (selected_fiber_card_le_tag_weight ho hw c).trans (Nat.le_of_mul_le_mul_left ((hb c).trans ?_) 𝓛.H.succ_pos)
    have := total_left_tag_weight_bound (ν := ν) hw
    nlinarith [Nat.mul_le_mul_left (𝓛.H + 1) h4]

lemma tag_matrix_eval (w : GeneratedFunctionAlgebra 𝓛 → BoundedLatticePairs (𝓛.l + 1)) : (split_index_of_tags ν select_player_value separating_coordinates_smul tg).val E w = v fun o => w (ν o) := by
  have un : ∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) ↔ ∀ i, select_player_value i ≠ some t := fun t =>
    ⟨fun h i e => let ⟨j, s, a⟩ := (selected_iff_target_exists ho hw t true).1 ⟨i, e⟩; h _ j s a,
      fun h b j s a => let ⟨i, e⟩ := (selected_iff_target_exists ho hw t b).2 ⟨j, s, a⟩; h i e⟩
  have cn : ∀ i : AlgebraicCoordinateData 𝓛, (split_index_of_tags ν select_player_value separating_coordinates_smul tg).selected_weight_index (i.1, .inr (.inl (i.2, false))) = none ↔ select_player_value i = none :=
    fun i => by simp [selected_index_none_iff ho hw, eval_tagged_role]
  rw [hw.2.2, SplitIndexSystem.val]
  simp only [un, cn]
  refine (prod_filter_eq_of_bijection (fun y i => (select_player_value i).elim 0 y) (fun y _ => ⟨fun i e => by simp [e], ?_⟩)
    (fun y y' h h' e => funext fun t => ?_) fun y h => ?_).symm
  · refine prod_congr rfl fun j _ => congrArg E (congrArg _ (funext fun s => congrFun ?_ s.2))
    simp only [split_index_of_tags]
    rcases e : tg j s.1 with _ | o | ⟨t, b⟩
    · rfl
    · rw [Option.bind_some, select_player_value_inl ho]
      simp only [Option.elim_some, Sum.elim_inl]
      obtain ⟨g, q | a⟩ := ν o <;> rfl
    · obtain ⟨i, hi⟩ := (selected_iff_target_exists ho hw t b).2 ⟨_, _, e⟩
      rw [Option.bind_some, split_indices_of_selected ho hi]
      simp [hi]
  · by_cases q : ∃ i, select_player_value i = some t
    · obtain ⟨i, hi⟩ := q
      simpa [hi] using congrFun e i
    · rw [h t (not_exists.1 q), h' t (not_exists.1 q)]
  · refine ⟨fun t => if q : ∃ i, select_player_value i = some t then y q.choose else 0, fun t q => dite_eq_right (not_exists.2 q),
      funext fun i => ?_⟩
    rcases e : select_player_value i with _ | t
    · exact (h i e).symm
    · have q : ∃ i, select_player_value i = some t := ⟨i, e⟩
      rw [Option.elim_some, dite_eq_left q, ho.inj _ _ _ q.choose_spec e]

end square_corner_polynomial_order_condition
end
end Ari_102.PolynomialEliminationData
