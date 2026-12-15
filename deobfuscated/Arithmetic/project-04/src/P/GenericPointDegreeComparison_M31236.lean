import P.ExistsMonicDivisionDegreeBound_M21288
import P.TendstoOfFlatValuationTransfer_M55610
set_option autoImplicit false

open Submodule Set Filter

namespace UniformBounds_1.ValuationSubmoduleCriteria
variable {F K κ α : Type} [Field F] [Field K] [Algebra F K]

theorem valuation_cover_of_finite_family (bp : ∀ (O : ValuationSubring K) [DecidablePred (· ∉ O)] {W T : Finset K}, T ⊆ W →
      O.valuation (∏ w ∈ T, w) ≤ O.valuation (∏ w ∈ W.filter (· ∉ O), w)) (P : α → Prop) (T : α → Set K) (rational_box_approximation_of_coordinates : ∀ u, (T u).Finite)
    (h : ∀ O : ValuationSubring K, (∀ c, algebraMap F K c ∈ O) → ∃ u, P u ∧ T u ⊆ O) {Y : Set K} (valuation_cutoff_1 : Y.Finite) :
    ∃ (M : ℕ) (x : Fin M → K) (b : ℕ) (X : Fin b → K) (u : Fin b → α), insert 1 Y ⊆ range x ∧
      (∀ i, P (u i) ∧ X i ≠ 0 ∧ ∀ t ∈ insert 1 (T (u i)), X i * t ∈ range x) ∧
      ∀ c, ∃ N, span F (range x) ^ (c + N) ≤ span F (range (X ^ c)) * span F (range x) ^ N := by
  classical
  obtain ⟨U, hU⟩ := ValuedFieldExtensions_3.Val.exists_finite_valuation_cover_2 (k := F) (fun u O => P u ∧ T u ⊆ O) fun O o =>
    let ⟨u, p, t⟩ := h O o
    ⟨u, T u, rational_box_approximation_of_coordinates u, t, fun _ s => ⟨p, s⟩⟩
  obtain ⟨W, hW⟩ := (valuation_cutoff_1.union (U.finite_toSet.biUnion fun u _ => rational_box_approximation_of_coordinates u)).exists_finset
  obtain ⟨M, x, -, reindex_sum_matrix⟩ := (W.powerset.image fun T => ∏ w ∈ T, w).finite_toSet.fin_param
  have hx : ∀ a, a ∈ range x ↔ ∃ T ⊆ W, ∏ w ∈ T, w = a := fun a => by
    rw [reindex_sum_matrix, Finset.mem_coe, Finset.mem_image]
    simp only [Finset.mem_powerset]
  obtain ⟨b, p, -, exists_finite_level_representatives⟩ := ((U.finite_toSet.prod (finite_range x)).inter_of_left
    {p | P p.1 ∧ p.2 ≠ 0 ∧ ∀ t ∈ insert 1 (T p.1), p.2 * t ∈ range x}).fin_param
  refine ⟨M, x, b, fun i => (p i).2, fun i => (p i).1, insert_subset ((hx _).2 ⟨∅, Finset.empty_subset _, rfl⟩) fun w k =>
    (hx w).2 ⟨{w}, Finset.singleton_subset_iff.2 ((hW w).2 (.inl k)), Finset.prod_singleton _ _⟩, fun i => (exists_finite_level_representatives.le ⟨i, rfl⟩).2, fun c => ?_⟩
  refine (ValuedFieldExtensions_3.DifferentialGeneratingSystem.complex_binary_matrix.number_field_evaluation_estimate (s := c) (x := x) fun j => ValuedFieldExtensions_3.DifferentialGeneratingSystem.complex_binary_matrix.tendsto_of_flat_valuation_transfer _ (span_le.2 (range_subset_iff.2 fun i =>
    pow_mem_pow _ (subset_span (exists_finite_level_representatives.le ⟨i, rfl⟩).1.2) c)) fun O o _ => ?_).exists
  obtain ⟨u, mu, pu, local_condition_of_not_dvd⟩ := hU O o
  obtain ⟨T', t1, t2⟩ := (hx _).1 (mem_range_self j)
  have r1 : ∏ w ∈ W.filter (· ∉ O), w ∈ range x := (hx _).2 ⟨_, Finset.filter_subset _ _, rfl⟩
  obtain ⟨i, hi⟩ := (Set.ext_iff.1 exists_finite_level_representatives (u, ∏ w ∈ W.filter (· ∉ O), w)).2 ⟨⟨mu, r1⟩, pu,
    Finset.prod_ne_zero_iff.2 fun w k z => (Finset.mem_filter.1 k).2 (z ▸ O.zero_mem), by
      rintro w (rfl | k)
      · rwa [mul_one]
      · exact (hx _).2 ⟨insert w (W.filter (· ∉ O)), Finset.insert_subset ((hW w).2 (.inr (mem_biUnion mu k))) (Finset.filter_subset _ _), by
          rw [Finset.prod_insert fun l : w ∈ W.filter (· ∉ O) => (Finset.mem_filter.1 l).2 (local_condition_of_not_dvd k), mul_comm]⟩⟩
  refine ⟨(p i).2 ^ c, subset_span ⟨i, rfl⟩, ?_⟩
  rw [map_pow, ← t2, hi]
  exact pow_le_pow_left' (bp O t1) _

theorem generic_point_degree_comparison {l L : ℕ} (h : l ≤ L) (e : Fin l → K) : ∃ e' : Fin L → K, (∀ j, e' j ∈ insert 1 (range e)) ∧ ∏ j, e' j = ∏ j, e j ∧
    ∀ A : Fin l → ℤ, ∃ A' : Fin L → ℤ, ∏ j, e j ^ A j = ∏ j, e' j ^ A' j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨Fin.append e 1, fun j => ?_, by simp [Fin.prod_univ_add], fun A => ⟨Fin.append A 0, by simp [Fin.prod_univ_add]⟩⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact .inr ⟨i, rfl⟩
  · rw [Fin.append_right]; exact .inl rfl

theorem exists_integral_tuple_of_valuation_bounds (O : ValuationSubring K) (J : (κ → K) → K) {n m : ℕ} (g : Fin n → K)
    (h : ∀ j, ∃ u : κ → K, (∀ i, u i ∈ O) ∧ O.valuation (g j) ≤ 1 * O.valuation (J u) ^ m) :
    ∃ u : κ → K, (∀ i, u i ∈ O) ∧ ∀ w, J u / w ∈ O → ∀ j, g j / w ^ m ∈ O := by
  choose u hu l using h
  obtain ⟨o, ho⟩ := Finite.exists_max fun o : Option (Fin n) => O.valuation (J (o.elim 0 u))
  refine ⟨o.elim 0 u, by cases o; exacts [fun _ => O.zero_mem, hu _], fun w k j => ?_⟩
  have := (l j).trans ((one_mul _).trans_le (pow_le_pow_left' (ho (some j)) m))
  rw [← map_pow] at this
  obtain ⟨a, e⟩ := (O.valuation_le_iff _ _).1 this
  rw [← e, mul_div_assoc, ← div_pow]
  exact mul_mem a.2 (pow_mem k m)

end UniformBounds_1.ValuationSubmoduleCriteria
