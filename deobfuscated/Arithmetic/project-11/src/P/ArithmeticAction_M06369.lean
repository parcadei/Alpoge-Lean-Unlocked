module

public import P.RootCorootAxioms_M53093

@[expose] public section

namespace Ari_102.PolynomialEliminationData.SeparatedPrimeScales
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a n analytic_growth_bound_of_local_estimates : ℕ} {𝓜 : FiniteEvaluationScheme l} (e : ∀ k, 𝓜.ConjugateIntegralOrder k ↪ Fin (a + 1)) (cd : 𝓜.PrimitiveIdempotentData → Fin analytic_growth_bound_of_local_estimates → F)

lemma lattice_pair_height_zero_eq_one {cd : 𝓜.PrimitiveIdempotentData → Fin analytic_growth_bound_of_local_estimates → F} (h0 : ∀ k, cd k ≠ 0) (sh : Fin (a + 1) × Fin l → F)
    (u : Fin (a + 1) → BoundedLatticePairs l) : differential_height_of_lattice_pairs e cd 0 sh u = 1 :=
  prod_eq_one fun k _ => ite_eq_right (h0 k).symm

lemma lattice_height_representation (Λ : Type) (f : (Λ → BoundedLatticePairs l) → DifferentialHeightData) :
    ∃ (h_loc_6176 : Fin analytic_growth_bound_of_local_estimates → F) (sh : Fin (a + 1) × Fin l → F) (ana_103 : Fin (a + 1) → Option Λ),
      cd.Injective → 𝓜.EtaleSolution Λ f → ∀ w, f w = differential_height_of_lattice_pairs e cd h_loc_6176 sh fun r => (ana_103 r).elim 0 w := by
  by_cases h : 𝓜.EtaleSolution Λ f
  swap
  · exact ⟨0, 0, fun _ => none, fun _ h' => absurd h' h⟩
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨cd k, fun p => Function.extend (e k) sh 0 p.1 p.2, Function.extend (e k) arg fun _ => none,
    fun hc _ w => ?_⟩
  rw [differential_height_of_lattice_pairs, Fintype.prod_eq_single k fun k' hk => ite_eq_right fun q => hk (hc q).symm, ite_eq_left rfl, h]
  simp only [(e k).injective.extend_apply]

def differential_height_vector {Λ : Type} (f : (Λ → BoundedLatticePairs l) → DifferentialHeightData) : Fin analytic_growth_bound_of_local_estimates → F := (lattice_height_representation e cd Λ f).choose
def differential_height_array {Λ : Type} (f : (Λ → BoundedLatticePairs l) → DifferentialHeightData) : Fin (a + 1) × Fin l → F := (lattice_height_representation e cd Λ f).choose_spec.choose
def lattice_choice_indices {Λ : Type} (f : (Λ → BoundedLatticePairs l) → DifferentialHeightData) : Fin (a + 1) → Option Λ :=
  (lattice_height_representation e cd Λ f).choose_spec.choose_spec.choose
lemma etale_encoding_compatible {Λ : Type} {f : (Λ → BoundedLatticePairs l) → DifferentialHeightData} (hc : cd.Injective) (h : 𝓜.EtaleSolution Λ f) (w : Λ → BoundedLatticePairs l) :
    f w = differential_height_of_lattice_pairs e cd (differential_height_vector e cd f) (differential_height_array e cd f) fun r => (lattice_choice_indices e cd f r).elim 0 w :=
  (lattice_height_representation e cd Λ f).choose_spec.choose_spec.choose_spec hc h w

variable {Λ C T : Type} (st : Λ → Option (Option T)) (op : C → (Λ → BoundedLatticePairs l) → DifferentialHeightData)

def integrable_on_norm_sub_sq : C ⊕ Λ → Option T := Sum.elim (fun _ => none) fun i => (st i).join
def arithmeticAction_1 (b : Bool) (j : C ⊕ Λ) : Prop := cond b (integrable_on_norm_sub_sq st j ≠ none) (j.elim (op · ≠ 1) (st · ≠ none))
def exists_matrix_lift_1 (j : C ⊕ Λ) (r : Fin (a + 1)) : Option Λ :=
  j.elim (fun c => if (lattice_choice_indices e cd (op c) r).map st = some none then none else lattice_choice_indices e cd (op c) r) some
def extended_coordinate_function (cn : Option Λ ↪ (Fin n → F)) (j : C ⊕ Λ) : RootCorootAxioms analytic_growth_bound_of_local_estimates l (a + 1) n → F :=
  Sum.elim (j.elim (fun c => differential_height_vector e cd (op c)) 0) (Sum.elim (j.elim (fun c => differential_height_array e cd (op c)) 0)
    fun p => cn (exists_matrix_lift_1 e cd st op j p.1) p.2)

lemma matrix_lift_ne_some {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : arithmeticAction_1 st op b j) (r : Fin (a + 1)) :
    exists_matrix_lift_1 e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [exists_matrix_lift_1, Sum.elim_inl]
    split_ifs with q
    · simp
    · intro d
      simp [d, hi] at q
  · rintro ⟨⟩
    cases b <;> simp [arithmeticAction_1, integrable_on_norm_sub_sq, hi] at hj

lemma extended_encoding_compatible {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.EtaleSolution Λ (op c)) {w : Λ → BoundedLatticePairs l}
    (hw : ∀ i, st i = none → w i = 0) :
    differential_height_of_lattice_pairs e cd (fun k => extended_coordinate_function e cd st op cn (.inl c) (.inl k)) (fun k => extended_coordinate_function e cd st op cn (.inl c) (.inr (.inl k)))
      (fun r => (exists_matrix_lift_1 e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [etale_encoding_compatible e cd hc h]
  refine congrArg (differential_height_of_lattice_pairs e cd _ _) (funext fun r => ?_)
  simp only [exists_matrix_lift_1, Sum.elim_inl]
  split_ifs with d
  · obtain ⟨i, hi, hs⟩ := Option.map_eq_some_iff.1 d
    rw [hi]
    exact (hw i hs).symm
  · rfl

variable {finite_index_type_3 model_pair_subobject : Type} [Fintype finite_index_type_3] [Fintype model_pair_subobject] (is_term_sum : finite_index_type_3 → Option (C ⊕ Λ)) (subgroup_image_eq_orbit : model_pair_subobject → Option (C ⊕ Λ))

def signed_matrix_term : finite_index_type_3 × Fin (a + 1) ⊕ model_pair_subobject → Option Λ :=
  Sum.elim (fun j => (is_term_sum j.1).bind (exists_matrix_lift_1 e cd st op · j.2)) fun s => (subgroup_image_eq_orbit s).bind (exists_matrix_lift_1 e cd st op · 0)

lemma not_in_image_iff_none (hi : ∀ j, arithmeticAction_1 st op false j ↔ ∃ s, is_term_sum s = some j) (ho : ∀ j, arithmeticAction_1 st op true j ↔ ∃ s, subgroup_image_eq_orbit s = some j)
    (i : Λ) : (∀ j, signed_matrix_term e cd st op is_term_sum subgroup_image_eq_orbit j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun H => ?_⟩
  · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [signed_matrix_term, hs, exists_matrix_lift_1])
  · rintro (⟨s, r⟩ | s) H' <;> obtain ⟨j, hj, hn⟩ := Option.bind_eq_some_iff.1 H'
    · exact matrix_lift_ne_some e cd st op H ((hi j).2 ⟨_, hj⟩) _ hn
    · exact matrix_lift_ne_some e cd st op H ((ho j).2 ⟨_, hj⟩) _ hn

lemma partial_encoding_injective [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.EtaleSolution Λ (op c)) (hi : ∀ j, arithmeticAction_1 st op false j ↔ ∃ s, is_term_sum s = some j)
    (hu : ∀ s s' j, is_term_sum s = some j → is_term_sum s' = some j → s = s') {w : Λ → BoundedLatticePairs l} (hw : ∀ i, st i = none → w i = 0) :
    ∏ s, differential_height_of_lattice_pairs e cd (fun k => (is_term_sum s).elim 0 (extended_coordinate_function e cd st op cn) (.inl k))
      (fun k => (is_term_sum s).elim 0 (extended_coordinate_function e cd st op cn) (.inr (.inl k)))
      (fun r => (signed_matrix_term e cd st op is_term_sum subgroup_image_eq_orbit (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  refine (prod_congr rfl fun s _ => ?_).trans ((prod_option_eq_of_unique_preimage is_term_sum (Sum.elim (op · w) 1) ?_).trans (by simp))
  · simp only [signed_matrix_term, Sum.elim_inl]
    rcases hs : is_term_sum s with _ | c | i
    · exact lattice_pair_height_zero_eq_one e h0 _ _
    · exact extended_encoding_compatible e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
    · exact lattice_pair_height_zero_eq_one e h0 _ _
  · rintro (c | i) hc
    · obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun d => hc (congrFun d w)
      exact ⟨s, hs, fun t ht => hu _ _ _ ht hs⟩
    · exact absurd rfl hc

lemma exists_encoded_weights (ho : ∀ j, arithmeticAction_1 st op true j ↔ ∃ s, subgroup_image_eq_orbit s = some j) (x : T → BoundedLatticePairs l) (w : Λ → BoundedLatticePairs l) :
    (∀ i, IsSaturated_1 x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((subgroup_image_eq_orbit s).bind (integrable_on_norm_sub_sq st)).elim 0 x = (signed_matrix_term e cd st op is_term_sum subgroup_image_eq_orbit (.inr s)).elim 0 w := by
  refine ⟨fun H => ⟨fun i hi => by simpa [hi, IsSaturated_1] using H i, fun s => ?_⟩, fun H i => ?_⟩
  · rcases hs : subgroup_image_eq_orbit s with _ | c | i
    · simp [signed_matrix_term, hs]
    · simpa [arithmeticAction_1, integrable_on_norm_sub_sq] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩
      have h2 := H i
      rcases d : st i with _ | _ | _ <;> simp_all [arithmeticAction_1, integrable_on_norm_sub_sq, IsSaturated_1, signed_matrix_term, exists_matrix_lift_1]
  · rcases d : st i with _ | _ | u
    · exact H.1 i d
    · trivial
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [arithmeticAction_1, integrable_on_norm_sub_sq, d])
      simpa [signed_matrix_term, hs, integrable_on_norm_sub_sq, d, exists_matrix_lift_1, IsSaturated_1, eq_comm] using H.2 s

lemma product_reindex_of_action [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (uniform_point_valuation_bound : cn none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.EtaleSolution Λ (op c))
    (hi : ∀ j, arithmeticAction_1 st op false j ↔ ∃ s, is_term_sum s = some j) (ho : ∀ j, arithmeticAction_1 st op true j ↔ ∃ s, subgroup_image_eq_orbit s = some j)
    (hu : ∀ s s' j, is_term_sum s = some j → is_term_sum s' = some j → s = s') (x : T → BoundedLatticePairs l) :
    IntegralMatrixHypotheses e cd (fun s => (is_term_sum s).elim 0 (extended_coordinate_function e cd st op cn))
      (fun s k => (subgroup_image_eq_orbit s).elim 0 (extended_coordinate_function e cd st op cn) (.inr (.inr (0, k)))) (fun s => ((subgroup_image_eq_orbit s).bind (integrable_on_norm_sub_sq st)).elim 0 x) =
      ∑ w, algebraic_independent_of_adjoin_eq_top (∀ i, IsSaturated_1 x (st i) (w i)) * ∏ c, op c w := by
  have e1 : ∀ (o : Option (C ⊕ Λ)) r, (fun k => o.elim 0 (extended_coordinate_function e cd st op cn) (.inr (.inr (r, k)))) =
      cn (o.bind (exists_matrix_lift_1 e cd st op · r)) := by
    rintro (_ | _) _
    · exact uniform_point_valuation_bound.symm
    · rfl
  have e2 : Sum.elim (fun (j : finite_index_type_3 × _) k => (is_term_sum j.1).elim 0 (extended_coordinate_function e cd st op cn) (.inr (.inr (j.2, k))))
      (fun s k => (subgroup_image_eq_orbit s).elim 0 (extended_coordinate_function e cd st op cn) (.inr (.inr (0, k)))) =
      fun j => cn (signed_matrix_term e cd st op is_term_sum subgroup_image_eq_orbit j) := by
    ext1 (_ | _) <;> exact e1 ..
  rw [IntegralMatrixHypotheses, e2]
  simp only [exists_weights_on_image uniform_point_valuation_bound, not_in_image_iff_none e cd st op is_term_sum subgroup_image_eq_orbit hi ho]
  simp only [exists_encoded_weights e cd st op is_term_sum subgroup_image_eq_orbit ho, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  refine (prod_filter_eq_of_bijection (fun w j => (signed_matrix_term e cd st op is_term_sum subgroup_image_eq_orbit (.inl j)).elim 0 w)
    (fun w H => ⟨⟨w, H.1, fun _ => rfl, H.2⟩, partial_encoding_injective e cd st op is_term_sum subgroup_image_eq_orbit hc h0 h hi hu H.1⟩)
    (fun w w' H H' d => funext fun i => ?_) fun u ⟨w, h1, h2, h3⟩ => ?_).symm
  · by_cases hs : st i = none
    · rw [H.1 i hs, H'.1 i hs]
    · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
      simpa [signed_matrix_term, hs, exists_matrix_lift_1] using congrFun d (s, 0)
  · cases funext h2
    exact ⟨w, ⟨h1, h3⟩, rfl⟩

end
end Ari_102.PolynomialEliminationData.SeparatedPrimeScales
