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

lemma binary_encoding_inj_on : (𝓛.exists_bounded_projection_code).Injective := fun _ _ h => Prod.ext (funext fun k => congrFun h (.inl k))
  (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma optional_weight_entry_eq : (optional_weight_entry (𝓛 := 𝓛)).Injective := by
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (binary_encoding_inj_on (funext fun k => congrFun h (some k)))

def option_function_embedding (ν : RationalMatrixFamilyBounds ≃ GeneratedFunctionAlgebra 𝓛) : Option RationalMatrixFamilyBounds ↪ (Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses → F) where
  toFun o k := k.elim (fun b => cond b (optional_weight_entry (o.map fun o => preserved_under_nonneg_shift (ν o)) none) (optional_matrix_value ν o))
    fun k => optional_weight_entry (o.map fun o => preserved_under_nonneg_shift (ν o)) (some k)
  inj' o o' h := Option.map_injective (nonnegative_shift_preserves_condition.comp ν.injective) (optional_weight_entry_eq (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma option_embedding_none (ν : RationalMatrixFamilyBounds ≃ GeneratedFunctionAlgebra 𝓛) : option_function_embedding ν none = 0 := by
  funext k; rcases k with (_ | _) | k
  exacts [indicator_eq_zero_of_not (by simp), rfl, rfl]

lemma exists_normalized_weighted_family [Fintype FiniteComparisonData] [Fintype CompatibleLevelOperators] (h : card FiniteComparisonData ≤ 2 ^ card CompatibleLevelOperators) :
    ∃ bounded_weighted_family_estimate : Option FiniteComparisonData ↪ (Option CompatibleLevelOperators → F), bounded_weighted_family_estimate none = 0 ∧ ∀ t, bounded_weighted_family_estimate (some t) none = 1 := by
  obtain ⟨e⟩ : Nonempty (FiniteComparisonData ↪ (CompatibleLevelOperators → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨⟨fun o => o.elim 0 fun t k => k.elim 1 (e t), ?_⟩, rfl, fun _ => rfl⟩
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (e.injective (funext fun k => congrFun h (some k)))

def relation_coordinate_map {relation_witness_compatible : Type} (extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F) (bounded_weighted_family_estimate : Option FiniteComparisonData → CompatibleLevelOperators → F) (z : Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) :
    relation_witness_compatible ⊕ CompatibleLevelOperators ⊕ Unit → F :=
  Sum.elim (extension_set_of_finset (z.bind Sum.getLeft?)) (Sum.elim (bounded_weighted_family_estimate ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    algebraic_independent_of_adjoin_eq_top ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma extension_map_injective_1 {relation_witness_compatible : Type} (extension_set_of_finset : Option RationalMatrixFamilyBounds ↪ (relation_witness_compatible → F)) (bounded_weighted_family_estimate : Option FiniteComparisonData ↪ (CompatibleLevelOperators → F)) :
    (relation_coordinate_map extension_set_of_finset bounded_weighted_family_estimate).Injective := fun z z' h => by
  have h1 := extension_set_of_finset.injective (funext fun k => congrFun h (.inl k))
  have h2 := bounded_weighted_family_estimate.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  simp only [relation_coordinate_map, Sum.elim_inr, eq_indicator_iff_1, indicator_eq_one_iff_2] at h3
  rcases z with _ | o | ⟨t, _ | _⟩ <;> rcases z' with _ | o' | ⟨t', _ | _⟩ <;> simp_all

def comparison_index (tg : 𝓛.fin_200 → 𝓛.EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) (i : AlgebraicCoordinateData 𝓛) : Option FiniteComparisonData :=
  (height_bound_of_cm_count (fun s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma differential_height_bound [Fintype FiniteComparisonData] {separating_coordinates_smul : 𝓛.fin_200 → 𝓛.iterated_ratio_closure → F} {tg : 𝓛.fin_200 → 𝓛.EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)}
    {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} {v : (RationalMatrixFamilyBounds → BoundedLatticePairs (𝓛.l + 1)) → DifferentialHeightData} (hw : matrix_witness_selector E separating_coordinates_smul tg v)
    (h : #{s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.ArithmeticProjectorData * 2 ^ 𝓛.T) :
    ComparisonIndexing tg (comparison_index tg) := by
  let S := fun s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true
  have k : ∀ i t, comparison_index tg i = some t ↔
      ∃ s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities, tg s.1 s.2 = some (.inr (t, true)) ∧ exi_111 S s = Fintype.equivFin _ i := fun i t => by
    simp only [comparison_index, Option.bind_eq_some_iff (f := fun s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities => Option.map _ _), lookup_eq_some_iff_1]
    refine exists_congr fun s => ?_
    rcases tg s.1 s.2 with _ | o | ⟨t', _ | _⟩ <;> simp [S, and_comm]
  refine ⟨fun i i' t a a' => ?_, fun t => ⟨fun ⟨i, a⟩ => let ⟨s, b, _⟩ := (k i t).1 a; ⟨_, _, b⟩, fun ⟨j, s, a⟩ => ?_⟩⟩
  · obtain ⟨s, b, c⟩ := (k i t).1 a
    obtain ⟨s', b', c'⟩ := (k i' t).1 a'
    obtain rfl : s = s' := Prod.ext (tag_injective_of_some hw b b').1 (tag_injective_of_some hw b b').2
    exact (Fintype.equivFin _).injective (Fin.ext (c.symm.trans c'))
  · have : exi_111 S (j, s) < card (AlgebraicCoordinateData 𝓛) := by
      refine (submodule_indices_lt (by simp [S, a])).trans_le ((card_le_card fun p => ?_).trans (h.trans_eq (by simp [mul_comm])))
      simp only [mem_filter, mem_univ, true_and, S]
      rcases tg p.1 p.2 with _ | o | t' <;> simp
    exact ⟨(Fintype.equivFin _).symm ⟨_, this⟩, (k _ t).2 ⟨(j, s), a, by simp⟩⟩

variable [Fintype FiniteComparisonData] [Fintype CompatibleLevelOperators] {ν : RationalMatrixFamilyBounds ≃ GeneratedFunctionAlgebra 𝓛} {bounded_weighted_family_estimate : Option FiniteComparisonData ↪ (Option CompatibleLevelOperators → F)} {PairedRepresentationBounds : (ι → F) → Prop}
  {separating_coordinates_smul : (ι → F) → 𝓛.fin_200 → 𝓛.iterated_ratio_closure → F} {tg : (ι → F) → 𝓛.fin_200 → 𝓛.EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)}
  {E : (𝓛.differential_family_bound → F) → DifferentialHeightData} {v : (ι → F) → (RationalMatrixFamilyBounds → BoundedLatticePairs (𝓛.l + 1)) → DifferentialHeightData} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {select_player_value : (ι → F) → AlgebraicCoordinateData 𝓛 → Option FiniteComparisonData}

lemma tag_embedding_zero_case (h : bounded_representation_on PairedRepresentationBounds s a) (c0 : bounded_weighted_family_estimate none = 0) (rk : 𝓛.fin_200 × 𝓛.EvenHeightInequalities → (Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ Option CompatibleLevelOperators ⊕ Unit → κ)
    (hk : ∀ x, PairedRepresentationBounds x → ∀ p k, a x (rk p k) = relation_coordinate_map (option_function_embedding ν) bounded_weighted_family_estimate (tg x p.1 p.2) k)
    (h1 : card (𝓛.fin_200 × 𝓛.EvenHeightInequalities) + card (AlgebraicCoordinateData 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card CompatibleLevelOperators + σ + 10 ^ 5 ≤ q) :
    bounded_representation_on PairedRepresentationBounds (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (AlgebraicCoordinateData 𝓛)) × Option CompatibleLevelOperators =>
      bounded_weighted_family_estimate (comparison_index (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  refine (h.paired_representation_sum (Mie_100.lie_word_functional_of_card_bound (J := 𝓛.fin_200 × 𝓛.EvenHeightInequalities) (h1.trans h2) (fun p => rk p (.inr (.inr ())))
    fun p (k : Option CompatibleLevelOperators) => rk p (.inr (.inl k)))
    fun x hx => funext fun p => ?_).le ?_ fun _ _ => rfl
  · simp only [hk x hx, relation_coordinate_map, Sum.elim_inr, Sum.elim_inl, indicator_eq_one_eq, functional_apply_eq_option_elim, comparison_index, Equiv.apply_symm_apply]
    cases height_bound_of_cm_count (J := 𝓛.fin_200 × 𝓛.EvenHeightInequalities) _ p.1.1 <;> simp [c0]
  · calc _ ≤ s + q * N * q * q ^ 2 := by rw [Fintype.card_option]; gcongr <;> omega
      _ = _ := by ring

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
  refine h.bounded_height_family_estimate (D := 𝓛.fin_200 × 𝓛.EvenHeightInequalities ⊕ AlgebraicCoordinateData 𝓛 × Bool) (fun y p k => y (rk p k))
    (fun y => Sum.elim (fun p => Sum.elim (fun k => y (rk p (.inl k))) 0) fun i =>
      Sum.elim 0 (Sum.elim (fun k => y (transformed_chart_value i.1 k)) fun _ => y (transformed_chart_value i.1 none) * algebraic_independent_of_adjoin_eq_top (i.2 = true)))
    (fun y => Sum.elim (fun p k => y (rk p (.inl (k.elim (.inl true) .inr)))) fun i k =>
      y (transformed_chart_value i.1 none) * optional_weight_entry (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun _ _ => .exists_complex_lattice_realization _) ?_ ?_ (extension_map_injective_1 (option_function_embedding ν) bounded_weighted_family_estimate) (fun x z => optional_weight_entry (z.bind (split_two_indices ν (select_player_value x))))
    (fun x p => tg x p.1 p.2) (fun x => Sum.elim (fun p => ((tg x p.1 p.2).bind Sum.getLeft?).map .inl)
      fun i => (select_player_value x i.1).map fun t => .inr (t, i.2))
    (fun x hx p => funext (hk x hx p)) (fun x hx => ?_) (fun x hx p => ?_) (by simp at h1 ⊢; omega) h2
    (by simp; omega) h4 (by omega)
  · rintro (p | i) (k | k | k)
    exacts [.exists_complex_lattice_realization _, .const _, .const _, .const _, .exists_complex_lattice_realization _, (depends_on_one_coordinate.exists_complex_lattice_realization _).map (· * _)]
  · rintro (p | i) k
    exacts [.exists_complex_lattice_realization _, (depends_on_one_coordinate.exists_complex_lattice_realization _).map (· * _)]
  · rintro (p | ⟨i, b⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr, hk x hx, hr x hx, relation_coordinate_map]
    · rcases (tg x p.1 p.2).bind Sum.getLeft? with _ | o
      · refine ⟨funext ?_, funext fun k => congrFun (option_embedding_none ν) _⟩
        rintro (k | k | k) <;> simp [c0]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c0]
        · rw [Option.map_some, Option.bind_some, select_player_value_inl (ho x hx)]; cases k <;> rfl
    · rcases e : select_player_value x i with _ | t
      · refine ⟨funext ?_, funext fun k => by simp [c0, optional_weight_entry]⟩
        rintro (k | k | k) <;> simp [c0, option_embedding_none]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c1, option_embedding_none]
        · rw [Option.map_some, Option.bind_some, split_indices_of_selected (ho x hx) e, c1, one_mul]
  · rcases e : tg x p.1 p.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl p, by simp [e]⟩
    · exact ⟨.inl p, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (selected_iff_target_exists (ho x hx) (hw x hx) t b).2 ⟨_, _, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩

lemma source_tag_cardinality_bound (h : bounded_representation_on PairedRepresentationBounds s a) (k₀ : κ) (derivation_residue_set : 𝓛.fin_200 × 𝓛.EvenHeightInequalities → Option 𝓛.PrimeAdicLiftingHypotheses → κ)
    (hs : ∀ x, PairedRepresentationBounds x → ∀ p k, a x (derivation_residue_set p k) = optional_weight_entry ((split_index_of_tags ν (select_player_value x) (separating_coordinates_smul x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.NormalizedWeightCoordinates + card (𝓛.fin_200 × 𝓛.EvenHeightInequalities) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : bounded_representation_on PairedRepresentationBounds (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.NormalizedWeightCoordinates × Option (Fin 𝓛.b) =>
      optional_coordinate_row ((split_index_of_tags ν (select_player_value x) (separating_coordinates_smul x) (tg x)).selected_weight_index p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.bounded_height_family_estimate (D := Option (𝓛.fin_200 × 𝓛.EvenHeightInequalities)) (σ := σ) (N := N) (q := q)
    (fun y (n : 𝓛.NormalizedWeightCoordinates) k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (transformed_chart_value (n.1, r.1) none)) fun _ => 1) *
      optional_weight_entry (some n) k)
    (fun y d => d.elim 0 fun p k => y (derivation_residue_set p k)) (fun y d => d.elim 0 fun p k => y (derivation_residue_set p none) * optional_coordinate_row (some p.1.2.1) k)
    ?_ ?_ ?_ optional_weight_entry_eq (fun x z => optional_coordinate_row (z.bind (split_index_of_tags ν (select_player_value x) (separating_coordinates_smul x) (tg x)).selected_weight_index))
    (fun x n => (eval_tagged_role ν (select_player_value x) n).map fun _ => n)
    (fun x d => d.bind fun p => (split_index_of_tags ν (select_player_value x) (separating_coordinates_smul x) (tg x)).src p.1 p.2)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx n => ?_) (by rw [Fintype.card_option]; omega) h2
    (by simp; omega) h4 (by omega)).le le_rfl fun x hx => congrArg _ (funext fun p => ?_)
  · rintro ⟨g, w | r | c⟩ k
    exacts [.const _, (depends_on_one_coordinate.exists_complex_lattice_realization _).map (· * _), .const _]
  · rintro (_ | p) k
    exacts [.const _, .exists_complex_lattice_realization _]
  · rintro (_ | p) k
    exacts [.const _, (depends_on_one_coordinate.exists_complex_lattice_realization _).map (· * _)]
  · rintro ⟨g, w | r | c⟩ <;> funext k <;> simp only [eval_tagged_role, Sum.elim_inl, Sum.elim_inr, hr x hx]
    · simp
    · cases select_player_value x (g, r.1) <;> simp [c0, c1, optional_weight_entry]
    · simp
  · rintro (_ | p)
    · exact ⟨rfl, rfl⟩
    refine ⟨funext (hs x hx p), funext fun k => ?_⟩
    simp only [Option.elim_some, Option.bind_some, hs x hx]
    rcases e : (split_index_of_tags ν (select_player_value x) (separating_coordinates_smul x) (tg x)).src p.1 p.2 with _ | n
    · simp [optional_weight_entry, optional_coordinate_row]
    · simp [optional_weight_entry, selected_weight_index_eq_some (ho x hx) (hw x hx) e]
  · rcases e : eval_tagged_role ν (select_player_value x) n with _ | z
    · exact ⟨none, rfl⟩
    · obtain ⟨j, t, b⟩ := exists_tag_of_evaluation (ho x hx) (hw x hx) e
      exact ⟨some (j, t), (tagged_value_eq_some_iff (ho x hx)).2 ⟨z, b, e⟩⟩
  · rcases e : eval_tagged_role ν (select_player_value x) p.1 with _ | z
    · rw [(selected_index_none_iff (ho x hx) (hw x hx)).2 e]; rfl
    · rfl

omit ho transformed_chart_value hr in
theorem control (hF : Mie_100 s fun x => weighted_family_map (option_function_embedding ν) bounded_weighted_family_estimate (separating_coordinates_smul x) (tg x))
    (hc : ∀ x, PairedRepresentationBounds x → #{p : 𝓛.fin_200 × 𝓛.EvenHeightInequalities | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.ArithmeticProjectorData * 2 ^ 𝓛.T)
    (h1 : has_hilbert_growth 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card CompatibleLevelOperators + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    bounded_representation_on PairedRepresentationBounds (s + N * q ^ 100) fun x (y : modular_matrix_space 𝓛.T × Option _) =>
      y.2.elim 1 ((split_index_of_tags ν (comparison_index (tg x)) (separating_coordinates_smul x) (tg x)).modular_coefficient y.1) := by
  have ho := fun x hx => differential_height_bound (hw x hx) (hc x hx)
  have n1 := h1.relation_generator_set
  have power_growth_estimate_of_le_pow := h1.extract_weighted_indices
  have symmetric_shear_conjugation := (hF.on (PairedRepresentationBounds := PairedRepresentationBounds)).paired_representation_sum (g := fun _ (_ : Unit) => 1) (Mie_100.lie_101 Empty.elim fun _ => 1) fun _ _ => rfl
  have g1 := tag_embedding_zero_case (tg := tg) (ν := ν) (N := 3 * N) (q := q) symmetric_shear_conjugation c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have g2 := tag_embedding_singleton_case (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) g1 (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have lift_compatibility_of_intertwining := source_tag_cardinality_bound (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) g2 (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (lift_compatibility_of_intertwining.proj fun y : modular_matrix_space 𝓛.T × Option _ => y.2.elim (.inl (.inl (.inl (.inr ())))) (Sum.elim
    (fun k => k.2.elim (fun i => .inl (.inl (.inl (.inl ((y.1, k.1), .inl i)))))
      fun i => .inl (.inr (((y.1, k.1), i.1), i.2))) fun k => .inr ((y.1, k.1), k.2))).le
    (h1.lie_word_functional_of_graph_condition (by omega)) fun x _ => funext ?_
  rintro ⟨g, _ | ⟨j, i | ⟨i, k⟩⟩ | ⟨n, k⟩⟩
  · rfl
  · rfl
  · simp only [SplitIndexSystem.modular_coefficient, optional_weight_entry, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    cases SplitIndexSystem.src _ _ _ <;> rfl
  · simp only [SplitIndexSystem.modular_coefficient, optional_coordinate_row, Option.elim_some, Sum.elim_inr]
    cases SplitIndexSystem.selected_weight_index _ _ <;> rfl

end square_corner_polynomial_order_condition
end
end Ari_102.PolynomialEliminationData
