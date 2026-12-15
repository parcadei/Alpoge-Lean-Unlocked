module
public import P.PreservedUnderNonnegShift_M17570
public import P.ResidueBasisLiftsOfInjectiveMatrix_M79427
public import P.ValuationDetLeOfSpan_M14700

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
variable {𝓛 : FiniteAdditiveEncoding} {RationalMatrixFamilyBounds FiniteComparisonData CompatibleLevelOperators ι κ : Type}

def optional_weight_entry (z : Option 𝓛.NormalizedWeightCoordinates) : Option 𝓛.PrimeAdicLiftingHypotheses → F := z.elim 0 fun n k => k.elim 1 (𝓛.exists_bounded_projection_code n)
def optional_coordinate_row (z : Option (Fin (𝓛.H + 1))) : Option (Fin 𝓛.b) → F := z.elim 0 fun c k => k.elim 1 (valuation_nat_cast_eq_one_of_ne_zero 𝓛.b c)

private lemma option_extension_injective {A K : Type} {e : A → K → F} (he : e.Injective) :
    (fun o : Option A => o.elim 0 fun t (k : Option K) => k.elim 1 (e t)).Injective := by
  intro o o' h
  have h0 := congrFun h none
  cases o <;> cases o' <;> simp at h0 ⊢
  exact he (funext fun k => by simpa using congrFun h (some k))

lemma binary_encoding_inj_on : (𝓛.exists_bounded_projection_code).Injective := fun _ _ h =>
  Prod.ext (funext fun k => congrFun h (.inl k)) (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma optional_weight_entry_eq : (optional_weight_entry (𝓛 := 𝓛)).Injective := option_extension_injective binary_encoding_inj_on

def option_function_embedding (ν : RationalMatrixFamilyBounds ≃ GeneratedFunctionAlgebra 𝓛) : Option RationalMatrixFamilyBounds ↪ (Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses → F) where
  toFun o k := k.elim (fun b => cond b (optional_weight_entry (o.map fun o => preserved_under_nonneg_shift (ν o)) none) (optional_matrix_value ν o))
    fun k => optional_weight_entry (o.map fun o => preserved_under_nonneg_shift (ν o)) (some k)
  inj' o o' h := Option.map_injective (nonnegative_shift_preserves_condition.comp ν.injective) (optional_weight_entry_eq (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma option_embedding_none (ν : RationalMatrixFamilyBounds ≃ GeneratedFunctionAlgebra 𝓛) : option_function_embedding ν none = 0 := by
  funext k
  rcases k with (_ | _) | _ <;> simp [option_function_embedding, optional_weight_entry, optional_matrix_value]

lemma exists_normalized_weighted_family [Fintype FiniteComparisonData] [Fintype CompatibleLevelOperators] (h : card FiniteComparisonData ≤ 2 ^ card CompatibleLevelOperators) :
    ∃ bounded_weighted_family_estimate : Option FiniteComparisonData ↪ (Option CompatibleLevelOperators → F), bounded_weighted_family_estimate none = 0 ∧ ∀ t, bounded_weighted_family_estimate (some t) none = 1 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := FiniteComparisonData) (β := CompatibleLevelOperators → F) (by simpa using h)
  exact ⟨⟨_, option_extension_injective e.injective⟩, rfl, fun _ => rfl⟩

def relation_coordinate_map {relation_witness_compatible : Type} (extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F) (bounded_weighted_family_estimate : Option FiniteComparisonData → CompatibleLevelOperators → F) (z : Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) :
    relation_witness_compatible ⊕ CompatibleLevelOperators ⊕ Unit → F :=
  Sum.elim (extension_set_of_finset (z.bind Sum.getLeft?)) (Sum.elim (bounded_weighted_family_estimate ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    algebraic_independent_of_adjoin_eq_top ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma extension_map_injective_1 {relation_witness_compatible : Type} (extension_set_of_finset : Option RationalMatrixFamilyBounds ↪ (relation_witness_compatible → F)) (bounded_weighted_family_estimate : Option FiniteComparisonData ↪ (CompatibleLevelOperators → F)) :
    (relation_coordinate_map extension_set_of_finset bounded_weighted_family_estimate).Injective := by
  intro z z' h
  have h1 := extension_set_of_finset.injective (funext fun k => congrFun h (.inl k))
  have h2 := bounded_weighted_family_estimate.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  rcases z with _ | _ | ⟨t, b⟩ <;> rcases z' with _ | _ | ⟨t', b'⟩ <;> simp_all [relation_coordinate_map, indep_congr_1]
  cases b <;> cases b' <;> simp_all

def comparison_index (tg : 𝓛.fin_200 → 𝓛.EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) (i : AlgebraicCoordinateData 𝓛) : Option FiniteComparisonData :=
  (height_bound_of_cm_count (fun s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma differential_height_bound [Fintype FiniteComparisonData] {separating_coordinates_smul : 𝓛.fin_200 → 𝓛.iterated_ratio_closure → F} {tg : 𝓛.fin_200 → 𝓛.EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)}
    {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} {v : (RationalMatrixFamilyBounds → BoundedLatticePairs (𝓛.l + 1)) → DifferentialHeightData} (hw : matrix_witness_selector E separating_coordinates_smul tg v)
    (h : #{s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.ArithmeticProjectorData * 2 ^ 𝓛.T) :
    ComparisonIndexing tg (comparison_index tg) := by
  have key : ∀ i t, comparison_index tg i = some t ↔ ∃ p : 𝓛.fin_200 × 𝓛.EvenHeightInequalities, tg p.1 p.2 = some (.inr (t, true)) ∧
      exi_111 (fun s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) p =
        Fintype.equivFin _ i := by
    intro i t
    simp only [comparison_index, Option.bind_eq_some_iff, lookup_eq_some_iff_1]
    constructor
    · rintro ⟨p, ⟨hS, hr⟩, hp⟩
      refine ⟨p, ?_, hr⟩
      rcases e : tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp_all
    · rintro ⟨p, hp, hr⟩
      exact ⟨p, ⟨by simp [hp], hr⟩, by simp [hp]⟩
  refine ⟨fun i i' t h h' => ?_, fun t => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨j, s, hs⟩ => ?_⟩⟩
  · obtain ⟨p, hp, hr⟩ := (key i t).1 h
    obtain ⟨p', hp', hr'⟩ := (key i' t).1 h'
    obtain ⟨e1, e2⟩ := tag_injective_of_some hw hp hp'
    obtain rfl : p = p' := Prod.ext e1 e2
    exact (Fintype.equivFin _).injective (Fin.ext (hr.symm.trans hr'))
  · obtain ⟨p, hp, -⟩ := (key i t).1 hi
    exact ⟨p.1, p.2, hp⟩
  · have hS : (fun s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) (j, s) := by
      simp [hs]
    have hc : #{p : 𝓛.fin_200 × 𝓛.EvenHeightInequalities | ((tg p.1 p.2).bind Sum.getRight?).map Prod.snd = some true} ≤
        card (AlgebraicCoordinateData 𝓛) := by
      refine le_trans (card_le_card fun p => ?_) (h.trans ?_)
      · simp only [mem_filter, mem_univ, true_and]
        rcases tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp
      · simp [AlgebraicCoordinateData, mul_comm]
    exact ⟨(Fintype.equivFin _).symm ⟨_, (submodule_indices_lt (S := fun s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities =>
      ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) hS).trans_le (by convert hc)⟩,
      (key _ t).2 ⟨(j, s), hs, by rw [Equiv.apply_symm_apply]⟩⟩

variable [Fintype FiniteComparisonData] [Fintype CompatibleLevelOperators] {ν : RationalMatrixFamilyBounds ≃ GeneratedFunctionAlgebra 𝓛} {bounded_weighted_family_estimate : Option FiniteComparisonData ↪ (Option CompatibleLevelOperators → F)} {PairedRepresentationBounds : (ι → F) → Prop}
  {separating_coordinates_smul : (ι → F) → 𝓛.fin_200 → 𝓛.iterated_ratio_closure → F} {tg : (ι → F) → 𝓛.fin_200 → 𝓛.EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)}
  {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} {v : (ι → F) → (RationalMatrixFamilyBounds → BoundedLatticePairs (𝓛.l + 1)) → DifferentialHeightData} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {select_player_value : (ι → F) → AlgebraicCoordinateData 𝓛 → Option FiniteComparisonData}

lemma tag_embedding_zero_case (h : bounded_representation_on PairedRepresentationBounds s a) (c0 : bounded_weighted_family_estimate none = 0) (rk : 𝓛.fin_200 × 𝓛.EvenHeightInequalities → (Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ Option CompatibleLevelOperators ⊕ Unit → κ)
    (hk : ∀ x, PairedRepresentationBounds x → ∀ p k, a x (rk p k) = relation_coordinate_map (option_function_embedding ν) bounded_weighted_family_estimate (tg x p.1 p.2) k)
    (h1 : card (𝓛.fin_200 × 𝓛.EvenHeightInequalities) + card (AlgebraicCoordinateData 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card CompatibleLevelOperators + σ + 10 ^ 5 ≤ q) :
    bounded_representation_on PairedRepresentationBounds (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (AlgebraicCoordinateData 𝓛)) × Option CompatibleLevelOperators =>
      bounded_weighted_family_estimate (comparison_index (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  refine h.paired_representation_sum ((Mie_100.lie_word_functional_of_card_bound (n := card (AlgebraicCoordinateData 𝓛)) (h1.trans h2) (fun j => rk j (.inr (.inr ())))
    fun j k => rk j (.inr (.inl k))).le (by simp only [Fintype.card_option]; nb) fun _ => rfl) fun x hx => ?_
  funext p
  have hS : (fun j => a x (rk j (.inr (.inr ()))) = 1) =
      fun s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities => ((tg x s.1 s.2).bind Sum.getRight?).map Prod.snd = some true := by
    funext j
    rw [hk x hx]
    exact indicator_eq_one_eq _
  rw [hS, functional_apply_eq_option_elim]
  simp only [comparison_index, Equiv.apply_symm_apply, hk x hx]
  cases height_bound_of_cm_count (fun s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities => ((tg x s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) p.1 <;>
    simp [relation_coordinate_map, c0]

variable (hw : ∀ x, PairedRepresentationBounds x → matrix_witness_selector E (separating_coordinates_smul x) (tg x) (v x)) (ho : ∀ x, PairedRepresentationBounds x → ComparisonIndexing (tg x) (select_player_value x))
  (c0 : bounded_weighted_family_estimate none = 0) (c1 : ∀ t, bounded_weighted_family_estimate (some t) none = 1) (transformed_chart_value : AlgebraicCoordinateData 𝓛 → Option CompatibleLevelOperators → κ)
  (hr : ∀ x, PairedRepresentationBounds x → ∀ i k, a x (transformed_chart_value i k) = bounded_weighted_family_estimate (select_player_value x i) k)
include hw ho c0 c1 hr

lemma tag_embedding_singleton_case (h : bounded_representation_on PairedRepresentationBounds s a) (k₀ : κ)
    (rk : 𝓛.fin_200 × 𝓛.EvenHeightInequalities → (Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ Option CompatibleLevelOperators ⊕ Unit → κ)
    (hk : ∀ x, PairedRepresentationBounds x → ∀ p k, a x (rk p k) = relation_coordinate_map (option_function_embedding ν) bounded_weighted_family_estimate (tg x p.1 p.2) k)
    (h1 : 2 * (card (𝓛.fin_200 × 𝓛.EvenHeightInequalities) + card (AlgebraicCoordinateData 𝓛)) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card CompatibleLevelOperators + 4 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : bounded_representation_on PairedRepresentationBounds (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : (𝓛.fin_200 × 𝓛.EvenHeightInequalities) × Option 𝓛.PrimeAdicLiftingHypotheses =>
      optional_weight_entry ((split_index_of_tags ν (select_player_value x) (separating_coordinates_smul x) (tg x)).src p.1.1 p.1.2) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine h.bounded_height_family_estimate (D := 𝓛.fin_200 × 𝓛.EvenHeightInequalities ⊕ AlgebraicCoordinateData 𝓛 × Bool) (fun y j k => y (rk j k))
    (fun y d k => d.elim (fun j => Sum.elim (fun c => y (rk j (.inl c))) (fun _ => 0) k)
      fun i => Sum.elim (fun _ => 0) (Sum.elim (fun w => y (transformed_chart_value i.1 w)) fun _ => cond i.2 (y (transformed_chart_value i.1 none)) 0) k)
    (fun y d k => d.elim (fun j => y (rk j (.inl (k.elim (.inl true) .inr))))
      fun i => y (transformed_chart_value i.1 none) * optional_weight_entry (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun j k => depends_on_one_coordinate.exists_complex_lattice_realization _) ?_ ?_ (extension_map_injective_1 (option_function_embedding ν) bounded_weighted_family_estimate) (fun x z k => optional_weight_entry (z.bind (split_two_indices ν (select_player_value x))) k)
    (fun x j => tg x j.1 j.2)
    (fun x d => d.elim (fun j => ((tg x j.1 j.2).bind Sum.getLeft?).map .inl)
      fun i => (select_player_value x i.1).map fun t => .inr (t, i.2))
    (fun x hx j => funext (hk x hx j)) ?_ ?_ ?_ h2 ?_ h4 (by omega)
  · rintro (j | ⟨i, b⟩) (c | w | u)
    all_goals first | exact depends_on_one_coordinate.exists_complex_lattice_realization _ | exact depends_on_one_coordinate.const _ | exact (depends_on_one_coordinate.exists_complex_lattice_realization (transformed_chart_value i none)).map fun v => cond b v 0
  · rintro (j | ⟨i, b⟩) k
    exacts [depends_on_one_coordinate.exists_complex_lattice_realization _, (depends_on_one_coordinate.exists_complex_lattice_realization _).map (· * _)]
  · rintro x hx (j | ⟨i, b⟩)
    · rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩ <;> constructor <;> funext k <;>
        rcases k with (_ | _) | _ | _ <;> simp [relation_coordinate_map, hk x hx, e, c0, option_function_embedding, optional_weight_entry, select_player_value_inl (ho x hx)]
    · rcases e : select_player_value x i with _ | t
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [relation_coordinate_map, hr x hx, e, c0, optional_weight_entry, option_embedding_none]
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [relation_coordinate_map, hr x hx, e, c1, option_embedding_none, split_indices_of_selected (ho x hx) e, indep_congr_1]
  · intro x hx j
    rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl j, by simp [e]⟩
    · exact ⟨.inl j, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (selected_iff_target_exists (ho x hx) (hw x hx) t b).2 ⟨j.1, j.2, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at h1 ⊢
    omega
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool, Fintype.card_fin, Fintype.card_unit]
    omega

lemma source_tag_cardinality_bound (h : bounded_representation_on PairedRepresentationBounds s a) (k₀ : κ) (derivation_residue_set : 𝓛.fin_200 × 𝓛.EvenHeightInequalities → Option 𝓛.PrimeAdicLiftingHypotheses → κ)
    (hs : ∀ x, PairedRepresentationBounds x → ∀ p k, a x (derivation_residue_set p k) = optional_weight_entry ((split_index_of_tags ν (select_player_value x) (separating_coordinates_smul x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.NormalizedWeightCoordinates + card (𝓛.fin_200 × 𝓛.EvenHeightInequalities) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : bounded_representation_on PairedRepresentationBounds (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.NormalizedWeightCoordinates × Option (Fin 𝓛.b) =>
      optional_coordinate_row ((split_index_of_tags ν (select_player_value x) (separating_coordinates_smul x) (tg x)).selected_weight_index p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.bounded_height_family_estimate (Q := 𝓛.NormalizedWeightCoordinates) (D := Option (𝓛.fin_200 × 𝓛.EvenHeightInequalities))
    (fun y n k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (transformed_chart_value (n.1, r.1) none)) fun _ => 1) * optional_weight_entry (some n) k)
    (fun y d k => d.elim 0 fun p => y (derivation_residue_set p k)) (fun y d k => d.elim 0 fun p => y (derivation_residue_set p none) * optional_coordinate_row (some p.1.2.1) k)
    ?_ ?_ ?_ optional_weight_entry_eq (fun x z k => optional_coordinate_row (z.bind (split_index_of_tags ν (select_player_value x) (separating_coordinates_smul x) (tg x)).selected_weight_index) k)
    (fun x n => if eval_tagged_role ν (select_player_value x) n = none then none else some n)
    (fun x d => d.bind fun p => (split_index_of_tags ν (select_player_value x) (separating_coordinates_smul x) (tg x)).src p.1 p.2) ?_ ?_ ?_ ?_ h2 ?_ h4
    (by omega)).le le_rfl ?_
  · rintro ⟨g, q | ⟨r, b⟩ | c⟩ k
    all_goals first | exact depends_on_one_coordinate.const _ | exact (depends_on_one_coordinate.exists_complex_lattice_realization (transformed_chart_value (g, r) none)).map (· * _)
  · rintro (_ | p) k
    exacts [depends_on_one_coordinate.const _, depends_on_one_coordinate.exists_complex_lattice_realization _]
  · rintro (_ | p) k
    exacts [depends_on_one_coordinate.const _, (depends_on_one_coordinate.exists_complex_lattice_realization (derivation_residue_set p none)).map (· * _)]
  · rintro x hx ⟨g, q | ⟨r, b⟩ | c⟩
    · simp [eval_tagged_role]
    · funext k
      rcases e : select_player_value x (g, r) with _ | t <;> simp [eval_tagged_role, hr x hx, e, c0, c1, optional_weight_entry]
    · simp [eval_tagged_role]
  · rintro x hx (_ | p)
    · constructor <;> funext k <;> simp [optional_weight_entry, optional_coordinate_row]
    · refine ⟨funext (hs x hx p), funext fun k => ?_⟩
      rcases e : (split_index_of_tags ν (select_player_value x) (separating_coordinates_smul x) (tg x)).src p.1 p.2 with _ | n
      · simp [hs x hx, e, optional_weight_entry, optional_coordinate_row]
      · simp [hs x hx, e, optional_weight_entry, optional_coordinate_row, selected_weight_index_eq_some (ho x hx) (hw x hx) e]
  · intro x hx n
    by_cases hn : eval_tagged_role ν (select_player_value x) n = none
    · exact ⟨none, by simp [hn]⟩
    · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
      obtain ⟨j, s, hj⟩ := exists_tag_of_evaluation (ho x hx) (hw x hx) hz
      exact ⟨some (j, s), by simp [hn, (tagged_value_eq_some_iff (ho x hx)).2 ⟨z, hj, hz⟩]⟩
  · simp only [Fintype.card_option]
    omega
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  · intro x hx
    funext p
    rcases p with k | ⟨n, k⟩
    · rfl
    · by_cases hn : eval_tagged_role ν (select_player_value x) n = none
      · simp [hn, (selected_index_none_iff (ho x hx) (hw x hx)).2 hn]
      · simp [hn]

omit ho transformed_chart_value hr in
theorem control (hF : Mie_100 s fun x => weighted_family_map (option_function_embedding ν) bounded_weighted_family_estimate (separating_coordinates_smul x) (tg x))
    (hc : ∀ x, PairedRepresentationBounds x → #{p : 𝓛.fin_200 × 𝓛.EvenHeightInequalities | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.ArithmeticProjectorData * 2 ^ 𝓛.T)
    (h1 : has_hilbert_growth 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card CompatibleLevelOperators + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    bounded_representation_on PairedRepresentationBounds (s + N * q ^ 100) fun x (y : modular_matrix_space 𝓛.T × Option _) =>
      y.2.elim 1 ((split_index_of_tags ν (comparison_index (tg x)) (separating_coordinates_smul x) (tg x)).modular_coefficient y.1) := by
  have hs := h1.relation_generator_set
  have hn := h1.extract_weighted_indices
  have ho : ∀ x, PairedRepresentationBounds x → ComparisonIndexing (tg x) (comparison_index (tg x)) := fun x hx => differential_height_bound (hw x hx) (hc x hx)
  have h0 := hF.on.paired_representation_sum (PairedRepresentationBounds := PairedRepresentationBounds) (Mie_100.lie_101 (Empty.elim : Empty → _) fun _ => (1 : F))
    (g := fun _ (_ : Unit) => 1) fun _ _ => rfl
  have hA := tag_embedding_zero_case (ν := ν) (N := 3 * N) (q := q) (σ := σ) h0 c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have hB := tag_embedding_singleton_case (N := 3 * N) (q := q) (σ := σ) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) hA (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have hC := source_tag_cardinality_bound (N := 3 * N) (q := q) (σ := σ) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) hB (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (hC.proj fun y => y.2.elim (.inl (.inl (.inl (.inr ())))) fun k => k.elim
    (fun k => k.2.elim (fun l => .inl (.inl (.inl (.inl ((y.1, k.1), .inl l)))))
      fun z => .inl (.inr (((y.1, k.1), z.1), z.2)))
    fun k => .inr ((y.1, k.1), k.2)).le (h1.lie_word_functional_of_graph_condition (by omega)) fun x _ => ?_
  funext ⟨g, o⟩
  rcases o with _ | ⟨⟨c, w⟩, l | ⟨sl, pairing_eq_zero_of_weight_sum_ne_zero_1⟩⟩ | ⟨u, analytic_growth_bound_of_local_estimates⟩ <;> try rfl
  · rcases e : (split_index_of_tags ν (comparison_index (tg x)) (separating_coordinates_smul x) (tg x)).src (g, c, w) sl with _ | n <;>
      simp [SplitIndexSystem.modular_coefficient, optional_weight_entry, e]
  · rcases e : (split_index_of_tags ν (comparison_index (tg x)) (separating_coordinates_smul x) (tg x)).selected_weight_index (g, u) with _ | n <;> simp [SplitIndexSystem.modular_coefficient, optional_coordinate_row, e]

end square_corner_polynomial_order_condition
end
end Ari_102.PolynomialEliminationData
