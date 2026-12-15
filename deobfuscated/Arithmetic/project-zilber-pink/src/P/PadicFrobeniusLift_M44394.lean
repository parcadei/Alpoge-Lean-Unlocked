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

variable {l a analytic_growth_bound_of_local_estimates : ℕ} {𝓜 : FiniteEvaluationScheme l} (e : ∀ k, 𝓜.ConjugateIntegralOrder k ↪ Fin (a + 1))
  (cd : 𝓜.PrimitiveIdempotentData → Fin analytic_growth_bound_of_local_estimates → F)
variable {X Λ C T fin_200 : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype fin_200] {J M : ℕ}
  (γ : ℕ)
variable (st : X → Λ → Option (Option T)) (op : X → C → (Λ → BoundedLatticePairs l) → DifferentialHeightData)

abbrev Pad_200 (fin_200 : Type) (J M : ℕ) (j : Fin (J + 1)) : Type := fin_200 × Fin (2 ^ (M - j))
def signed_incidence (v : X) : Bool → C ⊕ Λ → Prop := arithmeticAction_1 (st v) (op v)
def lookup_index (j : fin_200) (p : residue_finset J M) : Option X := select_player_value γ (signed_incidence st op) (Pad_200 fin_200 J M) ⟨p.1, j, p.2⟩
def lookup_entry (j : fin_200) (s : residue_family_1 J M) : Option T :=
  (lookup_index γ st op j s.1).bind fun v => (height_bound_of_cm_count (signed_incidence st op v true) s.2).bind (integrable_on_norm_sub_sq (st v))
def minimal_pole_value (cl : Option Λ ↪ (Fin J → F)) (j : fin_200) (y : MinimalPole J M γ analytic_growth_bound_of_local_estimates l (a + 1)) : F :=
  (lookup_index γ st op j y.1).elim 0 fun v =>
    (height_bound_of_cm_count (signed_incidence st op v y.2.1) y.2.2.1).elim 0 (extended_coordinate_function e cd (st v) (op v) cl) y.2.2.2
def finite_matrix_bounds (fin_200 : Type) [Fintype fin_200] (J M : ℕ) : Prop :=
  ∀ v, ∃! p : fin_200 × residue_finset J M, lookup_index γ st op p.1 p.2 = some v

variable {γ st op}

lemma weighted_frobenius_card (h : J ≤ M) (j : Fin (J + 1)) :
    card (Pad_200 fin_200 J M j) * 2 ^ j.1 = card fin_200 * 2 ^ M := by
  simp only [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_add,
    Nat.sub_add_cancel ((Nat.le_of_lt_succ j.2).trans h)]

lemma finite_transport_of_card_bounds (hγ : 1 ≤ γ) (hM : J ≤ M) (h1 : card (C ⊕ Λ) ≤ 2 ^ J)
    (h : 2 * ∑ v, (γ * (1 + common_zero_iff_of_span_eq (signed_incidence st op v true)) + common_zero_iff_of_span_eq (signed_incidence st op v false)) ≤
      card fin_200 * (2 ^ M * γ)) :
    finite_matrix_bounds γ st op fin_200 J M := by
  intro v
  obtain ⟨⟨j, w, q⟩, wed_100, hu⟩ := exists_unique_player (ac := signed_incidence st op) (Pl := Pad_200 fin_200 J M) hγ h1
    (fun j => by rwa [← mul_assoc, weighted_frobenius_card hM, mul_assoc]) v
  exact ⟨⟨w, j, q⟩, wed_100, fun ⟨w', j', q'⟩ h' => by cases hu ⟨j', w', q'⟩ h'; rfl⟩

lemma signed_incidence_bound {j : fin_200} {p : residue_finset J M} {v : X} (h : lookup_index γ st op j p = some v) (b : Bool) :
    common_zero_iff_of_span_eq (signed_incidence st op v b) ≤ 2 ^ p.1.1 * cond b 1 γ :=
  size_le_of_select_player h b

lemma signed_incidence_witness {j : fin_200} {s : residue_family_1 J M} {t : T} :
    lookup_entry γ st op j s = some t ↔ ∃ v i, lookup_index γ st op j s.1 = some v ∧
      height_bound_of_cm_count (signed_incidence st op v true) s.2 = some (.inr i) ∧ st v i = some (some t) := by
  simp [lookup_entry, Option.bind_eq_some_iff, Sum.exists, integrable_on_norm_sub_sq, Option.join_eq_some_iff]

lemma lookup_incidence_unique (h : finite_matrix_bounds γ st op fin_200 J M) {s s' : fin_200 × residue_family_1 J M} {v : X} {i : C ⊕ Λ}
    (c : lookup_index γ st op s.1 s.2.1 = some v) (d : height_bound_of_cm_count (signed_incidence st op v true) s.2.2 = some i)
    (c' : lookup_index γ st op s'.1 s'.2.1 = some v) (d' : height_bound_of_cm_count (signed_incidence st op v true) s'.2.2 = some i) :
    s = s' := by
  obtain ⟨j, p, k⟩ := s
  obtain ⟨j', p', k'⟩ := s'
  cases (h v).unique (y₁ := (j, p)) (y₂ := (j', p')) c c'
  cases Fin.ext (height_lookup_injective d d')
  rfl

lemma exists_lookup_entry_iff (h : finite_matrix_bounds γ st op fin_200 J M) (t : T) :
    (∃ (j : fin_200) (s : residue_family_1 J M), lookup_entry γ st op j s = some t) ↔
      ∃ v i, st v i = some (some t) := by
  refine ⟨fun ⟨_, _, hs⟩ => (signed_incidence_witness.1 hs).imp fun _ ⟨i, _, _, hi⟩ => ⟨i, hi⟩,
    fun ⟨v, i, hi⟩ => ?_⟩
  obtain ⟨⟨j, p⟩, hp, -⟩ := h v
  obtain ⟨k, hk⟩ := (mem_iff_exists_enumeration (signed_incidence_bound hp true) (.inr i)).1 (by simp [signed_incidence, arithmeticAction_1, integrable_on_norm_sub_sq, hi])
  exact ⟨j, ⟨p, k⟩, signed_incidence_witness.2 ⟨v, i, hp, hk, hi⟩⟩

lemma forall_lookup_entry_ne_iff (h : finite_matrix_bounds γ st op fin_200 J M) (t : T) :
    (∀ (j : fin_200) (s : residue_family_1 J M), lookup_entry γ st op j s ≠ some t) ↔
      ∀ v i, st v i ≠ some (some t) := by
  simpa only [not_exists] using (exists_lookup_entry_iff h t).not

lemma exists_lookup_pair (h : finite_matrix_bounds γ st op fin_200 J M) {t : T}
    (ht : ∃! p : X × Λ, st p.1 p.2 = some (some t)) :
    ∃! s : fin_200 × residue_family_1 J M, lookup_entry γ st op s.1 s.2 = some t := by
  obtain ⟨⟨v, i⟩, h_loc_18471, hu⟩ := ht
  refine existsUnique_of_exists_of_unique (by simpa using (exists_lookup_entry_iff h t).2 ⟨v, i, h_loc_18471⟩)
    fun s s' hs hs' => ?_
  obtain ⟨v₁, i₁, c, d, e₁⟩ := signed_incidence_witness.1 hs
  obtain ⟨v₂, i₂, c', d', e₂⟩ := signed_incidence_witness.1 hs'
  cases hu (v₁, i₁) e₁; cases hu (v₂, i₂) e₂
  exact lookup_incidence_unique h c d c' d'

lemma card_lookup_le (h : finite_matrix_bounds γ st op fin_200 J M) {A : Type} (S : A → T) :
    #{s : fin_200 × residue_family_1 J M | ∃ t, lookup_entry γ st op s.1 s.2 = some (S t)} ≤
      #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (S t))} := by
  refine card_le_card_of_forall_subsingleton (r := fun s p => lookup_index γ st op s.1 s.2.1 = some p.1 ∧
    height_bound_of_cm_count (signed_incidence st op p.1 true) s.2.2 = some (.inr p.2)) (fun s hs => ?_)
    fun p _ s₁ h₁ s₂ h₂ => lookup_incidence_unique h h₁.2.1 h₁.2.2 h₂.2.1 h₂.2.2
  obtain ⟨v, i, c, d, hst⟩ := signed_incidence_witness.1 (mem_filter.1 hs).2.choose_spec
  exact ⟨(v, i), mem_filter.2 ⟨mem_univ _, _, hst⟩, c, d⟩

lemma fin_of_nat_val_eq (hγ : 1 ≤ γ) (j : Fin (J + 1)) (b : Bool) (s : Fin (2 ^ j.1 * cond b 1 γ)) :
    (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s := by
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt]
  have := Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 j.2)
  have := s.2
  cases b <;> simp only [cond_true, cond_false, mul_one] at this <;> nlinarith

def lattice_pair_height_evaluation (st : X → Λ → Option (Option T)) (op : X → C → (Λ → BoundedLatticePairs l) → DifferentialHeightData) (x : T → BoundedLatticePairs l)
    (v : X) : DifferentialHeightData :=
  ∑ w : Λ → BoundedLatticePairs l, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 x (st v i) (w i)) * ∏ c, op v c w

lemma uniform_transport_of_embedding {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ) (pri_108 : ∀ v c, op v c = 1 ∨ 𝓜.EtaleSolution Λ (op v c))
    (x : T → BoundedLatticePairs l) (j : fin_200) :
    uniform_transport_condition e cd J M γ
        (Sum.elim (minimal_pole_value e cd γ st op cl j) fun p => (lookup_entry γ st op j p.1).elim 0 x p.2) =
      ∏ p : residue_finset J M, (lookup_index γ st op j p).elim 1 (lattice_pair_height_evaluation st op x) := by
  refine prod_congr rfl fun p _ => ?_
  have exists_invariant_of_bounded_degree : ∀ s : Fin (2 ^ p.1.1 * γ), (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
    fin_of_nat_val_eq hγ p.1 false
  have power_series_evaluation_comp : ∀ s : Fin (2 ^ p.1.1 * 1), (Fin.ofNat (2 ^ J * γ + 1) s : ℕ) = s :=
    fin_of_nat_val_eq hγ p.1 true
  simp only [Sum.elim_inl, Sum.elim_inr, minimal_pole_value, lookup_entry, exists_invariant_of_bounded_degree, power_series_evaluation_comp]
  rcases hp : lookup_index γ st op j p with _ | v
  · refine (product_reindex_of_action e cd (fun _ => none) (fun _ : C => 1) (fun _ => none) (fun _ => none) hl hc h0
      (by simp) (by simp [arithmeticAction_1, Sum.forall]) (by simp [arithmeticAction_1, integrable_on_norm_sub_sq, Sum.forall]) (by simp) x).trans
      ((sum_congr rfl fun w _ => ?_).trans (sum_indicator_eq_mul 0 fun _ => 1))
    simp [IsSaturated_1, funext_iff]
  · simp only [Option.elim_some, Option.bind_some, lattice_pair_height_evaluation]
    exact product_reindex_of_action e cd _ _ _ _ hl hc h0 (pri_108 v) (mem_iff_exists_enumeration (signed_incidence_bound hp false))
      (mem_iff_exists_enumeration (signed_incidence_bound hp true)) (fun _ _ _ a b => Fin.ext (height_lookup_injective a b)) x

lemma transport_product_bound (h : finite_matrix_bounds γ st op fin_200 J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    (pri_108 : ∀ v c, op v c = 1 ∨ 𝓜.EtaleSolution Λ (op v c)) (x : T → BoundedLatticePairs l) :
    ∏ j : fin_200, uniform_transport_condition e cd J M γ
        (Sum.elim (minimal_pole_value e cd γ st op cl j) fun p => (lookup_entry γ st op j p.1).elim 0 x p.2) =
      ∏ v, lattice_pair_height_evaluation st op x v := by
  simp only [uniform_transport_of_embedding e cd hl hc h0 hγ pri_108 x]
  rw [← Fintype.prod_prod_type']
  exact prod_option_eq_of_unique_preimage _ _ fun v _ => h v

lemma sum_false_incidence : ∑ v, common_zero_iff_of_span_eq (signed_incidence st op v false) =
    #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} := by
  simp only [common_zero_iff_of_span_eq, card_filter, Fintype.sum_sum_type, sum_add_distrib, Fintype.sum_prod_type]
  rw [add_comm]
  congr! 4 <;> rfl

lemma sum_true_incidence :
    ∑ v, common_zero_iff_of_span_eq (signed_incidence st op v true) = #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} := by
  simp only [common_zero_iff_of_span_eq, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_zero fun c _ => if_neg (by simp [signed_incidence, arithmeticAction_1, integrable_on_norm_sub_sq]), zero_add]
  congr! with i
  simp [signed_incidence, arithmeticAction_1, integrable_on_norm_sub_sq, Option.ne_none_iff_exists', Option.join_eq_some_iff]

lemma card_successful_transitions_le {RationalMatrixFamilyBounds FiniteComparisonData : Type} [Fintype RationalMatrixFamilyBounds] {st : X → Λ → Option (Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData))}
    (h : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o))) :
    #{p : X × Λ | ∃ t, st p.1 p.2 = some (some t)} ≤
      card RationalMatrixFamilyBounds + #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} := by
  refine (card_le_card fun p hp => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_image_le (f := fun o => (h o).exists.choose)).trans_eq card_univ) _))
  obtain ⟨t | t, ht⟩ := (mem_filter.1 hp).2
  · exact mem_union_left _ (mem_image.2 ⟨t, mem_univ _, (h t).unique (h t).exists.choose_spec ht⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, t, ht⟩)

lemma sum_incidence_le {Z : ℕ} (hγ : 1 ≤ γ) (int_109 : 1 ≤ Z) (h : card (C ⊕ Λ) ≤ 2 * Z) :
    ∑ v, (γ * (1 + common_zero_iff_of_span_eq (signed_incidence st op v true)) + common_zero_iff_of_span_eq (signed_incidence st op v false)) ≤
      card X * (5 * Z * γ) := by
  refine (sum_le_card_nsmul _ _ (5 * Z * γ) fun v _ => ?_).trans (by simp)
  have c (b) : common_zero_iff_of_span_eq (signed_incidence st op v b) ≤ 2 * Z := (card_filter_le _ _).trans (card_univ.trans_le h)
  nlinarith [c true, c false]

end
end Ari_102.PolynomialEliminationData.SeparatedPrimeScales
