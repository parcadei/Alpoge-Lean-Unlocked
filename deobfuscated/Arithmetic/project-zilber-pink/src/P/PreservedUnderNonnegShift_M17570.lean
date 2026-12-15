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
  rcases hx : ν o with ⟨g, q | a⟩ <;> simp [eval_tagged_role, preserved_under_nonneg_shift, ← hx]
lemma nonnegative_shift_preserves_condition : (preserved_under_nonneg_shift (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ h <;> simp_all [preserved_under_nonneg_shift]

variable {ν select_player_value} {separating_coordinates_smul : 𝓛.fin_200 → 𝓛.iterated_ratio_closure → F} {tg : 𝓛.fin_200 → 𝓛.EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)} (ho : ComparisonIndexing tg select_player_value)
include ho

lemma tagged_role_injective_on_success {n n' z} (h : eval_tagged_role ν select_player_value n = some z) (h' : eval_tagged_role ν select_player_value n' = some z) : n = n' := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;> rcases z with o | ⟨t, c⟩ <;>
    simp [eval_tagged_role] at h h' <;> first | (have := ho.inj _ _ _ h.1 h'.1; simp_all) | (subst h; simp_all)

lemma selected_index_iff_tagged_evaluation {z n} : split_two_indices ν select_player_value z = some n ↔ eval_tagged_role ν select_player_value n = some z := by
  unfold split_two_indices
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun hn => congrArg some (tagged_role_injective_on_success ho h.choose_spec hn)⟩
  · exact ⟨fun e => absurd e (by simp), fun hn => absurd ⟨n, hn⟩ h⟩

lemma tagged_value_eq_some_iff {j s n} : (split_index_of_tags ν select_player_value separating_coordinates_smul tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ eval_tagged_role ν select_player_value n = some z := by
  simp only [split_index_of_tags, Option.bind_eq_some_iff, selected_index_iff_tagged_evaluation ho]

lemma select_player_value_inl (o : RationalMatrixFamilyBounds) : split_two_indices ν select_player_value (.inl o) = some (preserved_under_nonneg_shift (ν o)) := by
  exact (selected_index_iff_tagged_evaluation ho).2 (eval_tagged_role_left ν select_player_value o)
lemma split_indices_of_selected {i t} (h : select_player_value i = some t) (b) :
    split_two_indices ν select_player_value (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := by
  exact (selected_index_iff_tagged_evaluation ho).2 (by simp [eval_tagged_role, h])

variable [Fintype FiniteComparisonData] {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} {v : (RationalMatrixFamilyBounds → BoundedLatticePairs (𝓛.l + 1)) → DifferentialHeightData} (hw : matrix_witness_selector E separating_coordinates_smul tg v)
include hw

omit ho in
lemma tag_injective_of_some {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  have key : ((j, s) : 𝓛.fin_200 × 𝓛.EvenHeightInequalities) = (j', s') := by
    rcases z with o | ⟨t, b⟩
    · exact (hw.1 o).unique h h'
    · exact (((hw.2.1 t).resolve_right fun hn => hn b j s h) b).unique h h'
  simpa using key

lemma selected_iff_target_exists (t b) : (∃ i, select_player_value i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  rw [ho.used t]
  rcases hw.2.1 t with h | h
  · exact ⟨fun _ => (h b).exists.elim fun _ hs => ⟨_, _, hs⟩, fun _ => (h true).exists.elim fun _ hs => ⟨_, _, hs⟩⟩
  · exact ⟨fun ⟨j, s, hs⟩ => (h true j s hs).elim, fun ⟨j, s, hs⟩ => (h b j s hs).elim⟩

lemma exists_tag_of_evaluation {n z} (h : eval_tagged_role ν select_player_value n = some z) : ∃ j s, tg j s = some z := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [eval_tagged_role] at h
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩
  · obtain ⟨t, ht, rfl⟩ := h; exact (selected_iff_target_exists ho hw t b).1 ⟨_, ht⟩
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩

private lemma source_indices_unique {j s j' s' n} (h : (split_index_of_tags ν select_player_value separating_coordinates_smul tg).src j s = some n)
    (h' : (split_index_of_tags ν select_player_value separating_coordinates_smul tg).src j' s' = some n) : j = j' ∧ s = s' := by
  obtain ⟨z, hz, hn⟩ := (tagged_value_eq_some_iff ho).1 h
  obtain ⟨z', hz', hn'⟩ := (tagged_value_eq_some_iff ho).1 h'
  obtain rfl : z = z' := Option.some.inj (hn.symm.trans hn')
  exact tag_injective_of_some hw hz hz'

lemma selected_weight_index_eq_some {j s n} (h : (split_index_of_tags ν select_player_value separating_coordinates_smul tg).src j s = some n) :
    (split_index_of_tags ν select_player_value separating_coordinates_smul tg).selected_weight_index n = some j.2.1 := by
  have he : ∃ s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities, (split_index_of_tags ν select_player_value separating_coordinates_smul tg).src s.1 s.2 = some n := ⟨(j, s), h⟩
  rw [SplitIndexSystem.selected_weight_index, dite_eq_left he, (source_indices_unique ho hw he.choose_spec h).1]

lemma selected_index_none_iff {n} : (split_index_of_tags ν select_player_value separating_coordinates_smul tg).selected_weight_index n = none ↔ eval_tagged_role ν select_player_value n = none := by
  refine ⟨fun h => by_contra fun hn => ?_, fun h => dite_eq_right fun ⟨⟨j, s⟩, hs⟩ => ?_⟩
  · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨j, s, hs⟩ := exists_tag_of_evaluation ho hw hz
    simp [selected_weight_index_eq_some ho hw ((tagged_value_eq_some_iff ho).2 ⟨z, hs, hz⟩)] at h
  · obtain ⟨z, -, hz⟩ := (tagged_value_eq_some_iff ho).1 hs
    simp [h] at hz

lemma selected_index_has_tag_witness {n c} (h : (split_index_of_tags ν select_player_value separating_coordinates_smul tg).selected_weight_index n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = eval_tagged_role ν select_player_value n := by
  have eva_108 : eval_tagged_role ν select_player_value n ≠ none := fun hn => by simp [(selected_index_none_iff ho hw).2 hn] at h
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 eva_108
  obtain ⟨j, s, hs⟩ := exists_tag_of_evaluation ho hw hz
  refine ⟨j, s, ?_, hs.trans hz.symm⟩
  rw [selected_weight_index_eq_some ho hw ((tagged_value_eq_some_iff ho).2 ⟨z, hs, hz⟩)] at h
  exact Option.some.inj h

omit ho in
lemma total_left_tag_weight_bound : ∑ p, wt (fun s => optional_matrix_value ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have hsum : ∑ p, wt (fun s => optional_matrix_value ν ((tg p s).bind Sum.getLeft?)) =
      #{x : 𝓛.fin_200 × 𝓛.EvenHeightInequalities | optional_matrix_value ν ((tg x.1 x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #((univ : Finset (modular_matrix_space 𝓛.T × 𝓛.integer_index)).image
        fun w => (some (.inl (ν.symm (w.1, .inl w.2))) : Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool))) := by
        refine card_le_card_of_injOn (fun x => tg x.1 x.2) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and, optional_matrix_value, indicator_eq_one_iff_2, Option.bind_eq_some_iff,
            Sum.getLeft?_eq_some_iff] at hx
          obtain ⟨w, z, hz, rfl⟩ := hx
          simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
          exact ⟨w, hz.symm⟩
        · simp only [mem_coe, mem_filter, mem_univ, true_and, optional_matrix_value, indicator_eq_one_iff_2, Option.bind_eq_some_iff] at hx
          obtain ⟨w, z, hz, -⟩ := hx
          obtain ⟨h1, h2⟩ := tag_injective_of_some hw hz (by rw [← show tg x.1 x.2 = tg y.1 y.2 from hxy]; exact hz)
          exact Prod.ext h1 h2
    _ ≤ #(univ : Finset (modular_matrix_space 𝓛.T × 𝓛.integer_index)) := card_image_le
    _ = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by simp

lemma selected_fiber_card_le_tag_weight (c) : #{o : modular_matrix_space 𝓛.T × 𝓛.integer_index | (split_index_of_tags ν select_player_value separating_coordinates_smul tg).selected_weight_index (o.1, .inl o.2) = some c} ≤
    ∑ a : modular_matrix_space 𝓛.T × 𝓛.complex_parameter_condition_1, wt fun s => optional_matrix_value ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have hsum : ∑ a : modular_matrix_space 𝓛.T × 𝓛.complex_parameter_condition_1, wt (fun s => optional_matrix_value ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{x : (modular_matrix_space 𝓛.T × 𝓛.complex_parameter_condition_1) × 𝓛.EvenHeightInequalities | optional_matrix_value ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #(((univ : Finset ((modular_matrix_space 𝓛.T × 𝓛.complex_parameter_condition_1) × 𝓛.EvenHeightInequalities)).filter
        fun x => optional_matrix_value ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1).image
        fun x => tg (x.1.1, c, x.1.2) x.2) := by
        refine card_le_card_of_injOn (fun o => (some (.inl (ν.symm (o.1, .inl o.2))) : Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)))
          (fun o ho' => ?_) (fun o _ o' _ h => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and] at ho'
          obtain ⟨j, s, rfl, hs⟩ := selected_index_has_tag_witness ho hw ho'
          simp only [coe_image, coe_filter, mem_univ, true_and, Set.mem_image]
          refine ⟨((j.1, j.2.2), s), ?_, hs.trans (by simp [eval_tagged_role])⟩
          simp only [optional_matrix_value, indicator_eq_one_iff_2]
          exact ⟨o, by simp [hs, eval_tagged_role]⟩
        · simpa [Prod.ext_iff] using h
    _ ≤ _ := card_image_le

lemma tag_weight_sum_le (h4 : card 𝓛.EvenHeightInequalities ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : modular_matrix_space 𝓛.T × 𝓛.complex_parameter_condition_1, wt (fun s => optional_matrix_value ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => optional_matrix_value ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.EvenHeightInequalities) :
    (split_index_of_tags ν select_player_value separating_coordinates_smul tg).AffineRelationSystem := by
  refine ⟨fun n j s j' s' h h' => source_indices_unique ho hw h h', fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · simp [selected_index_none_iff ho hw, eval_tagged_role]
  · simp [selected_index_none_iff ho hw, eval_tagged_role]
  · simp [selected_index_none_iff ho hw, eval_tagged_role]
  · refine (selected_fiber_card_le_tag_weight ho hw c).trans (Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos 𝓛.H))
    calc _ ≤ _ := hb c
      _ ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + (𝓛.H + 1) * 2 ^ 𝓛.T :=
        Nat.add_le_add (total_left_tag_weight_bound hw) (Nat.mul_le_mul_left _ h4)
      _ = (𝓛.H + 1) * ((𝓛.π + 1) * 2 ^ 𝓛.T) := by ring

lemma tag_matrix_eval (w : GeneratedFunctionAlgebra 𝓛 → BoundedLatticePairs (𝓛.l + 1)) : (split_index_of_tags ν select_player_value separating_coordinates_smul tg).val E w = v fun o => w (ν o) := by
  have hlo_127 : ∀ i, (split_index_of_tags ν select_player_value separating_coordinates_smul tg).selected_weight_index (i.1, .inr (.inl (i.2, false))) = none ↔ select_player_value i = none :=
    fun i => by rw [selected_index_none_iff ho hw]; simp [eval_tagged_role]
  have h_loc_14439 : ∀ (y : FiniteComparisonData → BoundedLatticePairs (𝓛.l + 1)) j s, ((split_index_of_tags ν select_player_value separating_coordinates_smul tg).src j s).elim 0
      (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => (select_player_value (n.1, r.1)).elim 0 y) fun a => w (n.1, .inr a))) =
      (tg j s).elim 0 (Sum.elim (fun o => w (ν o)) fun t => y t.1) := by
    intro y j s
    rcases hz : tg j s with _ | o | ⟨t, b⟩
    · simp [split_index_of_tags, hz]
    · rw [show (split_index_of_tags ν select_player_value separating_coordinates_smul tg).src j s = some (preserved_under_nonneg_shift (ν o)) by simp [split_index_of_tags, hz, select_player_value_inl ho]]
      rcases hx : ν o with ⟨g, q | a⟩ <;> simp [preserved_under_nonneg_shift, hx]
    · obtain ⟨i, hi⟩ := (selected_iff_target_exists ho hw t b).2 ⟨j, s, hz⟩
      rw [show (split_index_of_tags ν select_player_value separating_coordinates_smul tg).src j s = some (i.1, .inr (.inl (i.2, b))) by simp [split_index_of_tags, hz, split_indices_of_selected ho hi]]
      simp [hi]
  rw [hw.2.2, SplitIndexSystem.val]
  symm
  refine prod_filter_eq_of_bijection (fun y i => (select_player_value i).elim 0 y) (fun y _ => ⟨fun i hi => ?_, ?_⟩) (fun a b ha hb hab => ?_)
    (fun y' hy' => ?_)
  · simp [(hlo_127 i).1 hi]
  · refine Finset.prod_congr rfl fun j _ => congrArg E (funext fun p => ?_)
    rcases p with _ | ⟨s, k⟩
    · rfl
    · exact congrFun (h_loc_14439 y j s) k
  · funext t
    by_cases ht : ∃ i, select_player_value i = some t
    · obtain ⟨i, hi⟩ := ht
      simpa [hi] using congrFun hab i
    · have hn : ∀ b' j s, tg j s ≠ some (.inr (t, b')) := fun b' j s h => ht ((selected_iff_target_exists ho hw t b').2 ⟨j, s, h⟩)
      rw [ha t hn, hb t hn]
  · refine ⟨fun t => if h : ∃ i, select_player_value i = some t then y' h.choose else 0, fun t ht => ?_, funext fun i => ?_⟩
    · dsimp only
      rw [dite_eq_right]
      rintro ⟨i, hi⟩
      obtain ⟨j, s, h⟩ := (selected_iff_target_exists ho hw t true).1 ⟨i, hi⟩
      exact ht true j s h
    · rcases hi : select_player_value i with _ | t
      · exact (hy' i ((hlo_127 i).2 hi)).symm
      · have h : ∃ i, select_player_value i = some t := ⟨i, hi⟩
        simp only [Option.elim, dite_eq_left h]
        rw [ho.inj _ _ t h.choose_spec hi]

end square_corner_polynomial_order_condition
end
end Ari_102.PolynomialEliminationData
