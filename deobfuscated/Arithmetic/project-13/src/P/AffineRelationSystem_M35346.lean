module

public import P.IndexedClassPresentation_M50238

@[expose] public section

namespace Ari_102.PolynomialEliminationData.complex_pair_condition
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

structure TranslatedThresholdFamily (T η : ℕ) where
  H : Fin T → Bool
  φ : Fin T → Fin η
  inj : ∀ t t', H t = H t' → φ t = φ t' → t = t'

lemma nonempty_translated_threshold_family {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (TranslatedThresholdFamily T η) := by
  refine ⟨⟨fun t => decide (T / 2 ≤ t), fun t => ⟨if T / 2 ≤ t then t - T / 2 else t, ?_⟩, fun t t' e e' => ?_⟩⟩
  · split_ifs <;> omega
  · simp only [decide_eq_decide, Fin.mk.injEq] at e e'
    apply Fin.ext
    split_ifs at e' <;> omega

abbrev iterated_function_operator (T η : ℕ) := modular_matrix_space T × modular_matrix_space η
abbrev finite_scale_index (T η : ℕ) := modular_matrix_space T × F × modular_matrix_space η
def exists_bounded_projection_code {η : ℕ} (n : F × modular_matrix_space η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma binary_encoding_inj_on {η : ℕ} : Function.Injective (exists_bounded_projection_code (η := η)) := fun n n' e =>
  Prod.ext (congrFun e none) (funext fun t => congrFun e (some t))
lemma add_twice_cancel {T : ℕ} (a b : modular_matrix_space T) : a + b + b = a := by
  ext t
  simp [add_assoc, CharTwo.add_self_eq_zero]

namespace TranslatedThresholdFamily
variable {T η : ℕ} {PrimeAdicLiftingHypotheses : Type} (G : TranslatedThresholdFamily T η)

def valuation_of_directional_difference (s : Bool) (d : modular_matrix_space η) : modular_matrix_space T := fun t => if G.H t = s then d (G.φ t) else 0
def weighted_sum_on_count_fibre (s : Bool) (g : modular_matrix_space T) : modular_matrix_space η := aeval_preserves_congruence (G.H · = s) G.φ g
def signed_matrix_term (s : Bool) (m : iterated_function_operator T η → modular_matrix_space η) (i : iterated_function_operator T η) : modular_matrix_space η := m i + G.weighted_sum_on_count_fibre s i.1
def mid (m : iterated_function_operator T η → modular_matrix_space η) (i : iterated_function_operator T η) : modular_matrix_space T := i.1 + G.valuation_of_directional_difference false (G.signed_matrix_term false m i)
def rational_bound_of_scaled_adjoint_pair (m : Bool → iterated_function_operator T η → modular_matrix_space η) (s : Bool) (i : iterated_function_operator T η) : modular_matrix_space T := cond s (G.mid (m false) i) i.1
def definable_dist_of_norm (m : Bool → iterated_function_operator T η → modular_matrix_space η) (s : Bool) (i : iterated_function_operator T η) : modular_matrix_space T := G.rational_bound_of_scaled_adjoint_pair m s i + G.valuation_of_directional_difference s (G.signed_matrix_term s (m s) i)
def slice_intersection_dimension_bound (c : iterated_function_operator T η → Bool ⊕ PrimeAdicLiftingHypotheses → F) (m : Bool → iterated_function_operator T η → modular_matrix_space η) (s : Bool) (i : iterated_function_operator T η) : finite_scale_index T η :=
  (G.rational_bound_of_scaled_adjoint_pair m s i, coeff_inl_false c i, G.signed_matrix_term s (m s) i)
def derivation_relation_of_vanishing (c : iterated_function_operator T η → Bool ⊕ PrimeAdicLiftingHypotheses → F) (m : Bool → iterated_function_operator T η → modular_matrix_space η) (s : Bool) : finite_scale_index T η → Option (Bool × Fin η) → F :=
  aeval_preserves_congruence (AdmissibleSubobjectAction c) (G.slice_intersection_dimension_bound c m s) fun i =>
    option_value (correspondence_growth_conditions (cond s (G.signed_matrix_term false (m false) i) i.2) (lead c (G.signed_matrix_term true (m true)) i))
def scale_index_value {V : Type} (s : Bool) (u : finite_scale_index T η → V) (g : modular_matrix_space T) (n : F × modular_matrix_space η) : V := u (g + G.valuation_of_directional_difference s n.2, n)

variable {G} {c : iterated_function_operator T η → Bool ⊕ PrimeAdicLiftingHypotheses → F} {m : Bool → iterated_function_operator T η → modular_matrix_space η}

lemma weighted_fibre_sum_apply {s : Bool} {t : Fin T} (h : G.H t = s) (g : modular_matrix_space T) : G.weighted_sum_on_count_fibre s g (G.φ t) = g t :=
  eval_at_active_index (ac := (G.H · = s)) (fun a b ha hb => G.inj a b (ha.trans hb.symm)) h
lemma weighted_sum_on_fibre_congr {s : Bool} {g g' : modular_matrix_space T} (h : ∀ t, G.H t = s → g t = g' t) : G.weighted_sum_on_count_fibre s g = G.weighted_sum_on_count_fibre s g' := by
  funext r
  unfold weighted_sum_on_count_fibre aeval_preserves_congruence
  split_ifs with e
  exacts [h _ e.choose_spec.1, rfl]
lemma mid_apply (m : iterated_function_operator T η → modular_matrix_space η) (i : iterated_function_operator T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, valuation_of_directional_difference, signed_matrix_term, Pi.add_apply]
  split_ifs with h
  · rw [weighted_fibre_sum_apply h, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · exact add_zero _
lemma fibre_coordinate_true (i : iterated_function_operator T η) (t : Fin T) : G.definable_dist_of_norm m true i t = m (G.H t) i (G.φ t) := by
  simp only [definable_dist_of_norm, rational_bound_of_scaled_adjoint_pair, Bool.cond_true, Pi.add_apply, mid_apply, valuation_of_directional_difference, signed_matrix_term]
  cases h : G.H t
  · simp
  · simp [weighted_fibre_sum_apply h, add_comm, ← add_assoc, CharTwo.add_self_eq_zero]
lemma signed_term_slice_eq {V : Type} (s : Bool) (u : finite_scale_index T η → V) (i : iterated_function_operator T η) :
    G.scale_index_value s u (G.definable_dist_of_norm m s i) (coeff_inl_false c i, G.signed_matrix_term s (m s) i) = u (G.slice_intersection_dimension_bound c m s i) := by
  rw [scale_index_value, definable_dist_of_norm, add_twice_cancel, slice_intersection_dimension_bound]
lemma exists_signed_term_index (s : Bool) (i : iterated_function_operator T η) (g : modular_matrix_space T) (n : F × modular_matrix_space η) : G.slice_intersection_dimension_bound c m s i = (g + G.valuation_of_directional_difference s n.2, n) ↔
    G.definable_dist_of_norm m s i = g ∧ (coeff_inl_false c i, G.signed_matrix_term s (m s) i) = n := by
  rw [slice_intersection_dimension_bound, Prod.mk.injEq]
  refine and_congr_left ?_
  rintro rfl
  exact ⟨fun e => by rw [definable_dist_of_norm, e, add_twice_cancel], by rintro rfl; rw [definable_dist_of_norm, add_twice_cancel]⟩

lemma indexed_presentation_signed_false {m : iterated_function_operator T η → modular_matrix_space η} (h : IndexedClassPresentation c Prod.fst m) : IndexedClassPresentation c (G.mid m) (G.signed_matrix_term false m) := by
  intro i j a b e r d
  rw [mid, mid, d, add_left_inj] at e
  rw [signed_matrix_term, signed_matrix_term, e, add_left_inj] at d
  exact h i j a b e r d

structure AffineRelationSystem (G : TranslatedThresholdFamily T η) (c : iterated_function_operator T η → Bool ⊕ PrimeAdicLiftingHypotheses → F) (m : Bool → iterated_function_operator T η → modular_matrix_space η) : Prop where
  bool_pair_map : ∀ s i, AdmissibleSubobjectAction c i → m s (subobject_of_weighted_submodule c i) = m s i
  names : ∀ s, IndexedClassPresentation c (G.rational_bound_of_scaled_adjoint_pair m s) (m s)

lemma AffineRelationSystem.eq_of_slice_invariant_eq (h : G.AffineRelationSystem c m) (s : Bool) (i j : iterated_function_operator T η) (a : AdmissibleSubobjectAction c i) (b : AdmissibleSubobjectAction c j)
    (e : G.slice_intersection_dimension_bound c m s i = G.slice_intersection_dimension_bound c m s j) : i = j := by
  simp only [slice_intersection_dimension_bound, Prod.mk.injEq] at e
  refine h.names s i j a b e.1 e.2.1 ?_
  have : G.weighted_sum_on_count_fibre s i.1 = G.weighted_sum_on_count_fibre s j.1 := weighted_sum_on_fibre_congr fun t ht => by
    have := congrFun e.1 t
    cases s
    · exact this
    · simpa [rational_bound_of_scaled_adjoint_pair, mid_apply, ht] using this
  simpa only [signed_matrix_term, this, add_left_inj] using e.2.2

lemma tagged_family_compatible_of_lift {V : Type} [Zero V] (h : lifting_coefficient_condition c) (ok : G.AffineRelationSystem c m) (v : iterated_function_operator T η → V) (u : Bool → finite_scale_index T η → V) :
    ((∀ s p, G.derivation_relation_of_vanishing c m s p none ≠ 1 → u s p = 0) ∧
      (∀ g, tagged_family_compatible (fun n => Sum.elim (fun n : F × modular_matrix_space η => if n.1 = 0 then c (g, n.2) (.inl true) else 0)
          (fun n => G.derivation_relation_of_vanishing c m false (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim exists_bounded_projection_code fun n => exists_bounded_projection_code (0, fun t => G.derivation_relation_of_vanishing c m false (g, n) (some (false, t))))
        (Sum.elim (fun n => v (g, n.2)) fun n => u false (g, n))) ∧
      (∀ g, tagged_family_compatible (fun n => Sum.elim (fun n => G.scale_index_value false (G.derivation_relation_of_vanishing c m false) g n none)
          (fun n => G.derivation_relation_of_vanishing c m true (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim exists_bounded_projection_code fun n => exists_bounded_projection_code (n.1, fun t => G.derivation_relation_of_vanishing c m true (g, n) (some (false, t))))
        (Sum.elim (G.scale_index_value false (u false) g) fun n => u true (g, n))) ∧
      ∀ g, tagged_family_compatible (fun n : (F × modular_matrix_space η) ⊕ F × modular_matrix_space η =>
          Sum.elim (fun _ => 0) (fun n => G.scale_index_value true (G.derivation_relation_of_vanishing c m true) g n none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst)
        (Sum.elim exists_bounded_projection_code fun n => exists_bounded_projection_code (0, fun t => G.scale_index_value true (G.derivation_relation_of_vanishing c m true) g n (some (true, t))))
        (Sum.elim (fun _ => 0) (G.scale_index_value true (u true) g))) ↔
    (∀ s, u s = aeval_preserves_congruence (AdmissibleSubobjectAction c) (G.slice_intersection_dimension_bound c m s) v) ∧ ∀ i, AdmissibleSubobjectAction c i → v i = v (subobject_of_weighted_submodule c i) := by
  have fl : ∀ s p, G.derivation_relation_of_vanishing c m s p none = 1 ↔ ∃ i, AdmissibleSubobjectAction c i ∧ G.slice_intersection_dimension_bound c m s i = p :=
    fun s => congruence_indicator_eq_one_iff (r := none) fun _ => rfl
  have fr : ∀ s g n, G.scale_index_value s (G.derivation_relation_of_vanishing c m s) g n none = 1 ↔
      ∃ i, AdmissibleSubobjectAction c i ∧ G.definable_dist_of_norm m s i = g ∧ (coeff_inl_false c i, G.signed_matrix_term s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [exists_signed_term_index])
  have fs : ∀ s g n, G.derivation_relation_of_vanishing c m s (g, n) none = 1 ↔ ∃ i, AdmissibleSubobjectAction c i ∧ G.rational_bound_of_scaled_adjoint_pair m s i = g ∧ (coeff_inl_false c i, G.signed_matrix_term s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [slice_intersection_dimension_bound, Prod.mk.injEq])
  have is_term_eval_section : ∀ s i, AdmissibleSubobjectAction c i → G.derivation_relation_of_vanishing c m s (G.slice_intersection_dimension_bound c m s i) = _ := fun s i a => eval_at_active_index (ok.eq_of_slice_invariant_eq s) a
  have nm : ∀ s i j, AdmissibleSubobjectAction c i → AdmissibleSubobjectAction c j → G.definable_dist_of_norm m s i = G.definable_dist_of_norm m s j →
      (coeff_inl_false c i, G.signed_matrix_term s (m s) i) = (coeff_inl_false c j, G.signed_matrix_term s (m s) j) → i = j := fun s i j a b e e' =>
    ok.eq_of_slice_invariant_eq s i j a b (((exists_signed_term_index s i _ _).2 ⟨e, e'⟩).trans ((exists_signed_term_index s j _ _).2 ⟨rfl, rfl⟩).symm)
  rw [equivariant_coordinate_comparison h (G.definable_dist_of_norm m true) (G.signed_matrix_term true (m true)) (fun i => exists_bounded_projection_code (0, G.signed_matrix_term true (m true) i)) (fr true),
    fiber_indicator_sum_comparison (ac := AdmissibleSubobjectAction c) (G.definable_dist_of_norm m false) (fun i => (coeff_inl_false c i, G.signed_matrix_term false (m false) i))
      (fun i => (coeff_inl_false c i, G.signed_matrix_term true (m true) i)) (fr false) (fs true),
    fiber_indicator_sum_comparison (ac := AdmissibleSubobjectAction c) Prod.fst (fun i => (0, i.2)) (fun i => (coeff_inl_false c i, G.signed_matrix_term false (m false) i)) ?_ (fs false)]
  · simp only [ne_eq, fl, signed_term_slice_eq, masked_extension_iff (ok.eq_of_slice_invariant_eq _), forall_and]
    constructor
    · rintro ⟨z, e1, e2, spe_100⟩
      have k : ∀ i, AdmissibleSubobjectAction c i → u true (G.slice_intersection_dimension_bound c m true i) = v i := fun i a => ((e1 i a).trans (e2 i a)).symm
      refine ⟨⟨?_, z⟩, fun i a => (k i a).symm.trans ((spe_100 i a).trans (k _ (admissible_action_weighted_submodule h a)))⟩
      rintro (_ | _) i a
      exacts [(e1 i a).symm, k i a]
    · rintro ⟨⟨k, z⟩, e⟩
      exact ⟨z, fun i a => (k false i a).symm, fun i a => (k false i a).trans (k true i a).symm,
        fun i a => (k true i a).trans ((e i a).trans (k true _ (admissible_action_weighted_submodule h a)).symm)⟩
  · exact fun i a => congrArg (fun w => exists_bounded_projection_code (0, w)) (funext fun t => congrFun (is_term_eval_section false i a) (some (false, t)))
  · exact fun i j _ _ e e' => Prod.ext e (Prod.mk.inj (binary_encoding_inj_on e')).2
  · rintro g ⟨ρ, n⟩
    refine ⟨fun a => ?_, by rintro ⟨i, a, rfl, ⟨⟩⟩; simpa using a⟩
    by_cases r : ρ = 0
    · exact ⟨(g, n), by simpa [r] using a, rfl, by rw [r]⟩
    · simp [r] at a
  · exact fun i a => congrArg (fun w => exists_bounded_projection_code (coeff_inl_false c i, w)) (funext fun t => congrFun (is_term_eval_section true i a) (some (false, t)))
  · exact fun i j a b e e' => nm false i j a b e (binary_encoding_inj_on e')
  · exact fun i a => funext fun t => by rw [fibre_coordinate_true, fibre_coordinate_true, ok.bool_pair_map _ i a]
  · intro i a
    rw [signed_term_slice_eq, is_term_eval_section true i a]
    simp only [lead, ite_eq_left a]
    rfl
  · exact fun i j a b e r d => nm true i j a b e (Prod.ext r (Prod.mk.inj (binary_encoding_inj_on d)).2)

end TranslatedThresholdFamily

end
end Ari_102.PolynomialEliminationData.complex_pair_condition
