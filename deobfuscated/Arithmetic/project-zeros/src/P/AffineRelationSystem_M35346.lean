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

lemma nonempty_translated_threshold_family {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (TranslatedThresholdFamily T η) :=
  ⟨{ H := fun t => decide (T / 2 ≤ t.1)
     φ := fun t => ⟨if T / 2 ≤ t.1 then t.1 - T / 2 else t.1, by have := t.2; split_ifs <;> omega⟩
     inj := fun t t' h1 h2 => by
       have := t.2; have := t'.2
       ext
       (by_cases a : T / 2 ≤ t.1 <;> by_cases b : T / 2 ≤ t'.1 <;> simp_all [Fin.ext_iff]); omega }⟩

abbrev iterated_function_operator (T η : ℕ) := modular_matrix_space T × modular_matrix_space η
abbrev finite_scale_index (T η : ℕ) := modular_matrix_space T × F × modular_matrix_space η
def exists_bounded_projection_code {η : ℕ} (n : F × modular_matrix_space η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma binary_encoding_inj_on {η : ℕ} : Function.Injective (exists_bounded_projection_code (η := η)) := fun _ _ h =>
  Prod.ext (congrFun h none) (funext fun t => congrFun h (some t))
lemma add_twice_cancel {T : ℕ} (a b : modular_matrix_space T) : a + b + b = a :=
  funext fun t => CharTwo.add_cancel_right (a t) (b t)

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
  eval_at_active_index (fun _ _ hi hj e => G.inj _ _ (hi.trans hj.symm) e) h
lemma weighted_sum_on_fibre_congr {s : Bool} {g g' : modular_matrix_space T} (h : ∀ t, G.H t = s → g t = g' t) : G.weighted_sum_on_count_fibre s g = G.weighted_sum_on_count_fibre s g' := by
  funext d; unfold weighted_sum_on_count_fibre aeval_preserves_congruence; split_ifs with hx
  · exact h _ hx.choose_spec.1
  · rfl
lemma mid_apply (m : iterated_function_operator T η → modular_matrix_space η) (i : iterated_function_operator T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, valuation_of_directional_difference, signed_matrix_term, Pi.add_apply]
  split_ifs with h
  · rw [weighted_fibre_sum_apply h]; generalize i.1 t = x; generalize m i (G.φ t) = y; revert x y; decide
  · exact add_zero _
lemma fibre_coordinate_true (i : iterated_function_operator T η) (t : Fin T) : G.definable_dist_of_norm m true i t = m (G.H t) i (G.φ t) := by
  change G.mid (m false) i t + G.valuation_of_directional_difference true (G.signed_matrix_term true (m true) i) t = _
  rw [mid_apply]
  cases hH : G.H t
  · simp [valuation_of_directional_difference, hH]
  · simp only [valuation_of_directional_difference, hH, signed_matrix_term, Pi.add_apply, weighted_fibre_sum_apply hH, Bool.true_eq_false, ite_false, ite_true]
    generalize i.1 t = x; generalize m true i (G.φ t) = y; revert x y; decide
lemma signed_term_slice_eq {V : Type} (s : Bool) (u : finite_scale_index T η → V) (i : iterated_function_operator T η) :
    G.scale_index_value s u (G.definable_dist_of_norm m s i) (coeff_inl_false c i, G.signed_matrix_term s (m s) i) = u (G.slice_intersection_dimension_bound c m s i) := by
  simp only [scale_index_value, definable_dist_of_norm, slice_intersection_dimension_bound, add_twice_cancel]
lemma exists_signed_term_index (s : Bool) (i : iterated_function_operator T η) (g : modular_matrix_space T) (n : F × modular_matrix_space η) : G.slice_intersection_dimension_bound c m s i = (g + G.valuation_of_directional_difference s n.2, n) ↔
    G.definable_dist_of_norm m s i = g ∧ (coeff_inl_false c i, G.signed_matrix_term s (m s) i) = n := by
  constructor
  · intro h
    have h2 : (coeff_inl_false c i, G.signed_matrix_term s (m s) i) = n := congrArg Prod.snd h
    have h1 : G.rational_bound_of_scaled_adjoint_pair m s i = g + G.valuation_of_directional_difference s n.2 := congrArg Prod.fst h
    refine ⟨?_, h2⟩
    subst h2
    simp only [definable_dist_of_norm, h1, add_twice_cancel]
  · rintro ⟨rfl, rfl⟩
    simp only [slice_intersection_dimension_bound, definable_dist_of_norm, add_twice_cancel]

lemma indexed_presentation_signed_false {m : iterated_function_operator T η → modular_matrix_space η} (h : IndexedClassPresentation c Prod.fst m) : IndexedClassPresentation c (G.mid m) (G.signed_matrix_term false m) := by
  intro i j a b e1 e2 spe_100
  have h1 : i.1 = j.1 := by
    unfold mid at e1; rw [spe_100] at e1; exact add_right_cancel e1
  refine h i j a b h1 e2 ?_
  unfold signed_matrix_term at spe_100; rw [h1] at spe_100; exact add_right_cancel spe_100

structure AffineRelationSystem (G : TranslatedThresholdFamily T η) (c : iterated_function_operator T η → Bool ⊕ PrimeAdicLiftingHypotheses → F) (m : Bool → iterated_function_operator T η → modular_matrix_space η) : Prop where
  bool_pair_map : ∀ s i, AdmissibleSubobjectAction c i → m s (subobject_of_weighted_submodule c i) = m s i
  names : ∀ s, IndexedClassPresentation c (G.rational_bound_of_scaled_adjoint_pair m s) (m s)

lemma AffineRelationSystem.eq_of_slice_invariant_eq (h : G.AffineRelationSystem c m) (s : Bool) (i j : iterated_function_operator T η) (a : AdmissibleSubobjectAction c i) (b : AdmissibleSubobjectAction c j)
    (e : G.slice_intersection_dimension_bound c m s i = G.slice_intersection_dimension_bound c m s j) : i = j := by
  simp only [slice_intersection_dimension_bound, Prod.mk.injEq] at e
  obtain ⟨e1, e2, spe_100⟩ := e
  have hp : G.weighted_sum_on_count_fibre s i.1 = G.weighted_sum_on_count_fibre s j.1 := weighted_sum_on_fibre_congr fun t ht => by
    cases s
    · exact congrFun e1 t
    · have := congrFun e1 t
      simpa [rational_bound_of_scaled_adjoint_pair, mid_apply, ht] using this
  refine h.names s i j a b e1 e2 ?_
  unfold signed_matrix_term at spe_100; rw [hp] at spe_100; exact add_right_cancel spe_100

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
  have fl : ∀ s p, G.derivation_relation_of_vanishing c m s p none = 1 ↔ ∃ i, AdmissibleSubobjectAction c i ∧ G.slice_intersection_dimension_bound c m s i = p := fun s p => by
    unfold TranslatedThresholdFamily.derivation_relation_of_vanishing; exact congruence_indicator_eq_one_iff (v := fun i => option_value (correspondence_growth_conditions (cond s (G.signed_matrix_term false (m false) i) i.2)
      (lead c (G.signed_matrix_term true (m true)) i))) (fun i => rfl) p
  have is_term_eval_section : ∀ s i, AdmissibleSubobjectAction c i → G.derivation_relation_of_vanishing c m s (G.slice_intersection_dimension_bound c m s i) =
      option_value (correspondence_growth_conditions (cond s (G.signed_matrix_term false (m false) i) i.2) (lead c (G.signed_matrix_term true (m true)) i)) := fun s i a => by
    unfold TranslatedThresholdFamily.derivation_relation_of_vanishing; exact eval_at_active_index (fun i j a b e => ok.eq_of_slice_invariant_eq s i j a b e) a
  have fr : ∀ s g n, G.scale_index_value s (G.derivation_relation_of_vanishing c m s) g n none = 1 ↔
      ∃ i, AdmissibleSubobjectAction c i ∧ G.definable_dist_of_norm m s i = g ∧ (coeff_inl_false c i, G.signed_matrix_term s (m s) i) = n := fun s g n => by
    show G.derivation_relation_of_vanishing c m s (g + G.valuation_of_directional_difference s n.2, n) none = 1 ↔ _
    rw [fl]; simp only [exists_signed_term_index]
  have fs : ∀ s g n, G.derivation_relation_of_vanishing c m s (g, n) none = 1 ↔
      ∃ i, AdmissibleSubobjectAction c i ∧ G.rational_bound_of_scaled_adjoint_pair m s i = g ∧ (coeff_inl_false c i, G.signed_matrix_term s (m s) i) = n := fun s g n => by
    rw [fl]; simp only [slice_intersection_dimension_bound, Prod.mk.injEq]
  have det : ∀ s i j, AdmissibleSubobjectAction c i → AdmissibleSubobjectAction c j → G.definable_dist_of_norm m s i = G.definable_dist_of_norm m s j → coeff_inl_false c i = coeff_inl_false c j →
      G.signed_matrix_term s (m s) i = G.signed_matrix_term s (m s) j → i = j := fun s i j a b e1 e2 spe_100 => ok.eq_of_slice_invariant_eq s i j a b <| by
    have hj : G.slice_intersection_dimension_bound c m s j = (G.definable_dist_of_norm m s j + G.valuation_of_directional_difference s (G.signed_matrix_term s (m s) j), (coeff_inl_false c j, G.signed_matrix_term s (m s) j)) :=
      (exists_signed_term_index s j _ _).2 ⟨rfl, rfl⟩
    rw [hj]; exact (exists_signed_term_index s i _ (coeff_inl_false c j, G.signed_matrix_term s (m s) j)).2 ⟨e1, by rw [e2, spe_100]⟩
  have mvs : ∀ s, u s = aeval_preserves_congruence (AdmissibleSubobjectAction c) (G.slice_intersection_dimension_bound c m s) v ↔ (∀ i, AdmissibleSubobjectAction c i → u s (G.slice_intersection_dimension_bound c m s i) = v i) ∧
      ∀ p, (¬ ∃ i, AdmissibleSubobjectAction c i ∧ G.slice_intersection_dimension_bound c m s i = p) → u s p = 0 := fun s =>
    masked_extension_iff (fun i j a b e => ok.eq_of_slice_invariant_eq s i j a b e)
  have tendsto_inv_pow_at_top_zero : ∀ i, G.scale_index_value false (u false) (G.definable_dist_of_norm m false i) (coeff_inl_false c i, G.signed_matrix_term false (m false) i) =
      u false (G.slice_intersection_dimension_bound c m false i) := fun i => signed_term_slice_eq false (u false) i
  have r1 : ∀ i, G.scale_index_value true (u true) (G.definable_dist_of_norm m true i) (coeff_inl_false c i, G.signed_matrix_term true (m true) i) =
      u true (G.slice_intersection_dimension_bound c m true i) := fun i => signed_term_slice_eq true (u true) i
  have hB := fiber_indicator_sum_comparison (ac := AdmissibleSubobjectAction c) Prod.fst (fun i : iterated_function_operator T η => ((0 : F), i.2))
    (fun i => (coeff_inl_false c i, G.signed_matrix_term false (m false) i))
    (fa := fun g n => if n.1 = 0 then c (g, n.2) (.inl true) else 0) (fb := fun g n => G.derivation_relation_of_vanishing c m false (g, n) none)
    (ta := fun _ => exists_bounded_projection_code) (tb := fun g n => exists_bounded_projection_code (0, fun t => G.derivation_relation_of_vanishing c m false (g, n) (some (false, t))))
    (va := fun g n => v (g, n.2)) (vb := fun g n => u false (g, n))
    (fun g n => by
      obtain ⟨r, k⟩ := n
      simp only [Prod.mk.injEq]
      split_ifs with hr
      · subst hr; exact ⟨fun e => ⟨(g, k), e, rfl, rfl, rfl⟩, by rintro ⟨i, a, rfl, -, rfl⟩; exact a⟩
      · exact ⟨fun e => absurd e (by decide), by rintro ⟨i, a, -, h0, -⟩; exact absurd h0.symm hr⟩)
    (fun g n => fs false g n)
    (fun i a => by
      show exists_bounded_projection_code (0, fun t => G.derivation_relation_of_vanishing c m false (G.slice_intersection_dimension_bound c m false i) (some (false, t))) = exists_bounded_projection_code (0, i.2)
      rw [is_term_eval_section false i a]; rfl)
    (fun i j _ _ e1 e2 => Prod.ext e1 (Prod.ext_iff.1 (binary_encoding_inj_on e2)).2)
  have hC := fiber_indicator_sum_comparison (ac := AdmissibleSubobjectAction c) (fun i => G.definable_dist_of_norm m false i) (fun i => (coeff_inl_false c i, G.signed_matrix_term false (m false) i))
    (fun i => (coeff_inl_false c i, G.signed_matrix_term true (m true) i))
    (fa := fun g n => G.scale_index_value false (G.derivation_relation_of_vanishing c m false) g n none) (fb := fun g n => G.derivation_relation_of_vanishing c m true (g, n) none)
    (ta := fun _ => exists_bounded_projection_code) (tb := fun g n => exists_bounded_projection_code (n.1, fun t => G.derivation_relation_of_vanishing c m true (g, n) (some (false, t))))
    (va := fun g => G.scale_index_value false (u false) g) (vb := fun g n => u true (g, n))
    (fun g n => fr false g n) (fun g n => fs true g n)
    (fun i a => by
      show exists_bounded_projection_code (coeff_inl_false c i, fun t => G.derivation_relation_of_vanishing c m true (G.slice_intersection_dimension_bound c m true i) (some (false, t))) = _
      rw [is_term_eval_section true i a]; rfl)
    (fun i j a b e1 e2 => by
      have e := binary_encoding_inj_on e2
      exact indexed_presentation_signed_false (ok.names false) i j a b e1 (congrArg Prod.fst e) (congrArg Prod.snd e))
  have hD := equivariant_coordinate_comparison h (fun i => G.definable_dist_of_norm m true i) (fun i => G.signed_matrix_term true (m true) i)
    (fun i => exists_bounded_projection_code (0, G.signed_matrix_term true (m true) i))
    (fb := fun g n => G.scale_index_value true (G.derivation_relation_of_vanishing c m true) g n none) (ta := fun _ => exists_bounded_projection_code)
    (tb := fun g n => exists_bounded_projection_code (0, fun t => G.scale_index_value true (G.derivation_relation_of_vanishing c m true) g n (some (true, t))))
    (va := fun _ _ => (0 : V)) (vb := fun g => G.scale_index_value true (u true) g)
    (fun g n => fr true g n)
    (fun i a => funext fun t => by rw [fibre_coordinate_true, fibre_coordinate_true, ok.bool_pair_map _ i a])
    (fun i a => by
      show exists_bounded_projection_code (0, fun t => G.scale_index_value true (G.derivation_relation_of_vanishing c m true) (G.definable_dist_of_norm m true i) (coeff_inl_false c i, G.signed_matrix_term true (m true) i)
        (some (true, t))) = _
      rw [signed_term_slice_eq, is_term_eval_section true i a]
      simp only [lead, option_value, correspondence_growth_conditions, Option.elim, Bool.cond_true]
      split_ifs
      rfl)
    (fun i j a b e1 e2 spe_100 => det true i j a b e1 e2 (congrArg Prod.snd (binary_encoding_inj_on spe_100)))
  refine (and_congr_right' (and_congr hB (and_congr hC hD))).trans ?_
  constructor
  · rintro ⟨hA, hb, hc, hd⟩
    have pair_eq_code_of_equality : ∀ i, AdmissibleSubobjectAction c i → u false (G.slice_intersection_dimension_bound c m false i) = v i := fun i a => (hb i a).symm
    have f1 : ∀ i, AdmissibleSubobjectAction c i → u true (G.slice_intersection_dimension_bound c m true i) = v i := fun i a =>
      (hc i a).symm.trans ((tendsto_inv_pow_at_top_zero i).trans (pair_eq_code_of_equality i a))
    refine ⟨fun s => (mvs s).2 ⟨?_, fun p hp => hA s p fun e => hp ((fl s p).1 e)⟩, fun i a => ?_⟩
    · cases s
      · exact pair_eq_code_of_equality
      · exact f1
    · exact (f1 i a).symm.trans ((r1 i).symm.trans ((hd i a).trans ((r1 _).trans (f1 _ (admissible_action_weighted_submodule h a)))))
  · rintro ⟨hu, wed_100⟩
    have E : ∀ s i, AdmissibleSubobjectAction c i → u s (G.slice_intersection_dimension_bound c m s i) = v i := fun s => ((mvs s).1 (hu s)).1
    refine ⟨fun s p hp => ((mvs s).1 (hu s)).2 p fun e => hp ((fl s p).2 e), fun i a => (E false i a).symm,
      fun i a => (tendsto_inv_pow_at_top_zero i).trans ((E false i a).trans (E true i a).symm), fun i a => ?_⟩
    exact (r1 i).trans ((E true i a).trans ((wed_100 i a).trans ((E true _ (admissible_action_weighted_submodule h a)).symm.trans (r1 _).symm)))

end TranslatedThresholdFamily

end
end Ari_102.PolynomialEliminationData.complex_pair_condition
