module

public import P.ArithmeticAction_M06369
public import P.EncodingSizeBounds_M60289

@[expose] public section

namespace Ari_102.PolynomialEliminationData.SeparatedPrimeScales
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a analytic_growth_bound_of_local_estimates : ℕ} {𝓜 : FiniteEvaluationScheme l} (e : ∀ k, 𝓜.ConjugateIntegralOrder k ↪ Fin (a + 1)) (cd : 𝓜.PrimitiveIdempotentData → Fin analytic_growth_bound_of_local_estimates → F)
variable {X Λ C T fin_200 : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype fin_200] {J M : ℕ} (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → BoundedLatticePairs l) → DifferentialHeightData)

abbrev Pad_200 (fin_200 : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := fin_200 × Fin (2 ^ (M - j))
def signed_incidence (v : X) : Bool → C ⊕ Λ → Prop := arithmeticAction_1 (st v) (op v)
def lookup_index (j : fin_200) (p : residue_finset J M) : Option X := select_player_value γ (signed_incidence st op) (Pad_200 fin_200 J M) ⟨p.1, j, p.2⟩
def lookup_entry (j : fin_200) (s : residue_family_1 J M) : Option T :=
  (lookup_index γ st op j s.1).bind fun v => (height_bound_of_cm_count (signed_incidence st op v true) s.2).bind (integrable_on_norm_sub_sq (st v))
def minimal_pole_value (cl : Option Λ ↪ (Fin J → F)) (j : fin_200) (y : MinimalPole J M γ analytic_growth_bound_of_local_estimates l (a + 1)) : F :=
  (lookup_index γ st op j y.1).elim 0 fun v => (height_bound_of_cm_count (signed_incidence st op v y.2.1) y.2.2.1).elim 0 (extended_coordinate_function e cd (st v) (op v) cl) y.2.2.2
def finite_matrix_bounds (fin_200 : Type) [Fintype fin_200] (J M : ℕ) : Prop := ∀ v, ∃! p : fin_200 × residue_finset J M, lookup_index γ st op p.1 p.2 = some v

variable {γ st op}

lemma weighted_frobenius_card (h : J ≤ M) (j : Fin (J + 1)) : card (Pad_200 fin_200 J M j) * 2 ^ j.1 = card fin_200 * 2 ^ M := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

lemma finite_transport_of_card_bounds (hγ : 1 ≤ γ) (hM : J ≤ M) (h1 : card (C ⊕ Λ) ≤ 2 ^ J)
    (h : 2 * ∑ v, (γ * (1 + common_zero_iff_of_span_eq (signed_incidence st op v true)) + common_zero_iff_of_span_eq (signed_incidence st op v false)) ≤ card fin_200 * (2 ^ M * γ)) :
    finite_matrix_bounds γ st op fin_200 J M := fun v => by
  obtain ⟨⟨c, j, p⟩, hp, hu⟩ := exists_unique_player (Pl := Pad_200 fin_200 J M) hγ h1
    (fun j => by rwa [← mul_assoc, weighted_frobenius_card hM, mul_assoc]) v
  exact ⟨(j, ⟨c, p⟩), hp, fun ⟨j', c', p'⟩ h => by cases hu ⟨c', j', p'⟩ h; rfl⟩

lemma signed_incidence_bound {j : fin_200} {p : residue_finset J M} {v : X} (h : lookup_index γ st op j p = some v) (b : Bool) :
    common_zero_iff_of_span_eq (signed_incidence st op v b) ≤ 2 ^ p.1.1 * cond b 1 γ := size_le_of_select_player h b

lemma signed_incidence_witness {j : fin_200} {s : residue_family_1 J M} {t : T} : lookup_entry γ st op j s = some t ↔ ∃ v i, lookup_index γ st op j s.1 = some v ∧
    height_bound_of_cm_count (signed_incidence st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [lookup_entry, Option.bind_eq_some_iff, integrable_on_norm_sub_sq, Option.join_eq_some_iff]

lemma lookup_incidence_unique (h : finite_matrix_bounds γ st op fin_200 J M) {s s' : fin_200 × residue_family_1 J M} {v : X} {i : C ⊕ Λ}
    (c : lookup_index γ st op s.1 s.2.1 = some v) (d : height_bound_of_cm_count (signed_incidence st op v true) s.2.2 = some i)
    (c' : lookup_index γ st op s'.1 s'.2.1 = some v) (d' : height_bound_of_cm_count (signed_incidence st op v true) s'.2.2 = some i) : s = s' := by
  obtain ⟨j, p, s⟩ := s
  obtain ⟨j', p', s'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  rw [show s = s' from Fin.ext (height_lookup_injective d d')]

lemma exists_lookup_entry_iff (h : finite_matrix_bounds γ st op fin_200 J M) (t : T) :
    (∃ (j : fin_200) (s : residue_family_1 J M), lookup_entry γ st op j s = some t) ↔ ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨j, s, h⟩ => let ⟨v, i, h⟩ := signed_incidence_witness.1 h; ⟨v, i, h.2.2⟩, fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨s, hs⟩ := (mem_iff_exists_enumeration (signed_incidence_bound hp true) (.inr i)).1 (by simp [signed_incidence, arithmeticAction_1, integrable_on_norm_sub_sq, hi])
  exact ⟨j, ⟨p, s⟩, signed_incidence_witness.2 ⟨v, i, hp, hs, hi⟩⟩

lemma forall_lookup_entry_ne_iff (h : finite_matrix_bounds γ st op fin_200 J M) (t : T) :
    (∀ (j : fin_200) (s : residue_family_1 J M), lookup_entry γ st op j s ≠ some t) ↔ ∀ v i, st v i ≠ some (some t) := by
  simp only [ne_eq, ← not_exists, exists_lookup_entry_iff h]

lemma exists_lookup_pair (h : finite_matrix_bounds γ st op fin_200 J M) {t : T} (ht : ∃! p : X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s : fin_200 × residue_family_1 J M, lookup_entry γ st op s.1 s.2 = some t := by
  obtain ⟨p, hp, hu⟩ := ht
  obtain ⟨j, s, hs⟩ := (exists_lookup_entry_iff h t).2 ⟨_, _, hp⟩
  refine ⟨(j, s), hs, fun s' hs' => ?_⟩
  obtain ⟨v, i, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := signed_incidence_witness.1 hs
  obtain ⟨v', i', d1, d2, d3⟩ := signed_incidence_witness.1 hs'
  cases (hu (v, i) curve_point_vanishing_of_fiber_hypotheses).trans (hu (v', i') d3).symm
  exact lookup_incidence_unique h d1 d2 c1 c2

lemma card_lookup_le (h : finite_matrix_bounds γ st op fin_200 J M) {A : Type} (S : A → T) :
    #{s : fin_200 × residue_family_1 J M | ∃ t, lookup_entry γ st op s.1 s.2 = some (S t)} ≤
      #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton' (fun (p : X × Λ) (s : fin_200 × residue_family_1 J M) => lookup_index γ st op s.1 s.2.1 = some p.1 ∧
    height_bound_of_cm_count (signed_incidence st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_) fun p _ s hs s' hs' => ?_
  · obtain ⟨t, ht⟩ := (mem_filter.1 hs).2
    obtain ⟨v, i, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := signed_incidence_witness.1 ht
    exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, t, curve_point_vanishing_of_fiber_hypotheses⟩, c1, c2⟩
  · exact lookup_incidence_unique h hs.2.1 hs.2.2 hs'.2.1 hs'.2.2

lemma fin_of_nat_val_eq (hγ : 1 ≤ γ) (j : Fin (J + 1)) (b : Bool) (s : Fin (2 ^ j.1 * cond b 1 γ)) :
    (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
  Nat.mod_eq_of_lt (s.2.trans (Nat.lt_succ_of_le (Nat.mul_le_mul (ana_101 (by omega)) (by cases b <;> simp [hγ]))))

def lattice_pair_height_evaluation (st : X → Λ → Option (Option T)) (op : X → C → (Λ → BoundedLatticePairs l) → DifferentialHeightData) (x : T → BoundedLatticePairs l) (v : X) : DifferentialHeightData :=
  ∑ w : Λ → BoundedLatticePairs l, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 x (st v i) (w i)) * ∏ c, op v c w

lemma uniform_transport_of_embedding {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    (pri_108 : ∀ v c, op v c = 1 ∨ 𝓜.EtaleSolution Λ (op v c)) (x : T → BoundedLatticePairs l) (j : fin_200) :
    uniform_transport_condition e cd J M γ (Sum.elim (minimal_pole_value e cd γ st op cl j) fun p => (lookup_entry γ st op j p.1).elim 0 x p.2) =
      ∏ p : residue_finset J M, (lookup_index γ st op j p).elim 1 (lattice_pair_height_evaluation st op x) := by
  simp only [uniform_transport_condition, Sum.elim_inl, Sum.elim_inr, minimal_pole_value, lookup_entry, fin_of_nat_val_eq hγ _ true, fin_of_nat_val_eq hγ _ false]
  refine prod_congr rfl fun p _ => ?_
  rcases hp : lookup_index γ st op j p with _ | v
  · refine (product_reindex_of_action e cd (C := C) (fun _ => none) (fun _ => 1) (fun _ => none) (fun _ => none) hl hc h0
      (fun _ => .inl rfl) (by rintro (_ | _) <;> simp [arithmeticAction_1]) (by rintro (_ | _) <;> simp [arithmeticAction_1, integrable_on_norm_sub_sq]) (by simp)
      x).trans ?_
    simpa [IsSaturated_1, funext_iff] using sum_indicator_eq_mul (K := DifferentialHeightData) (0 : Λ → BoundedLatticePairs l) fun _ => 1
  · simp only [Option.elim_some, Option.bind_some]
    exact product_reindex_of_action e cd (st v) (op v) (fun s : Fin (2 ^ p.1.1 * γ) => height_bound_of_cm_count (signed_incidence st op v false) s)
      (fun s : Fin (2 ^ p.1.1 * 1) => height_bound_of_cm_count (signed_incidence st op v true) s) hl hc h0 (pri_108 v) (mem_iff_exists_enumeration (signed_incidence_bound hp false))
      (mem_iff_exists_enumeration (signed_incidence_bound hp true)) (fun _ _ _ p q => Fin.ext (height_lookup_injective p q)) x

lemma transport_product_bound (h : finite_matrix_bounds γ st op fin_200 J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ) (pri_108 : ∀ v c, op v c = 1 ∨ 𝓜.EtaleSolution Λ (op v c)) (x : T → BoundedLatticePairs l) :
    ∏ j : fin_200, uniform_transport_condition e cd J M γ (Sum.elim (minimal_pole_value e cd γ st op cl j) fun p => (lookup_entry γ st op j p.1).elim 0 x p.2) =
      ∏ v, lattice_pair_height_evaluation st op x v := by
  simp only [uniform_transport_of_embedding e cd hl hc h0 hγ pri_108]
  rw [← Fintype.prod_prod_type']
  exact prod_option_eq_of_unique_preimage (fun q : fin_200 × residue_finset J M => lookup_index γ st op q.1 q.2) _ fun v _ => h v

lemma sum_false_incidence : ∑ v, common_zero_iff_of_span_eq (signed_incidence st op v false) =
    #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} := by
  simp only [common_zero_iff_of_span_eq, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib]
  rw [add_comm]
  congr!

lemma sum_true_incidence : ∑ v, common_zero_iff_of_span_eq (signed_incidence st op v true) = #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [common_zero_iff_of_span_eq, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp [signed_incidence, arithmeticAction_1, integrable_on_norm_sub_sq, Option.ne_none_iff_exists', Option.join_eq_some_iff]

lemma card_successful_transitions_le {RationalMatrixFamilyBounds FiniteComparisonData : Type} [Fintype RationalMatrixFamilyBounds] {st : X → Λ → Option (Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card RationalMatrixFamilyBounds + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine le_trans (card_le_card fun p hp => ?_) ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_image_le (s := univ) (f := fun o => (h o).choose)) _))
  obtain ⟨o | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨o, mem_univ _, ((h o).choose_spec.2 p ht).symm⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)

lemma sum_incidence_le {Z : ℕ} (hγ : 1 ≤ γ) (int_109 : 1 ≤ Z) (h : card (C ⊕ Λ) ≤ 2 * Z) :
    ∑ v, (γ * (1 + common_zero_iff_of_span_eq (signed_incidence st op v true)) + common_zero_iff_of_span_eq (signed_incidence st op v false)) ≤ card X * (5 * Z * γ) := by
  refine sum_le_card_nsmul univ _ _ fun v _ => ?_
  have h1 : common_zero_iff_of_span_eq (signed_incidence st op v true) ≤ 2 * Z := (card_le_univ _).trans h
  have h2 : common_zero_iff_of_span_eq (signed_incidence st op v false) ≤ 2 * Z := (card_le_univ _).trans h
  nlinarith [Nat.mul_le_mul_left γ h1, Nat.mul_le_mul_right Z hγ, Nat.mul_le_mul_left γ int_109]

end
end Ari_102.PolynomialEliminationData.SeparatedPrimeScales
