module
public import P.EquivariantPrimeFamilyBound_M44042

@[expose] public section

namespace Ari_102.PolynomialEliminationData.Place_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {O P Q G J J' : Type}

abbrev aeval_preserves_congruence [Fintype O] (φ : O → Option P) (v : O → F) (p : P) : F := exists_full_root_presentation (fun _ => 1) φ v (some p)

def admissible_partial_map (φ : O → Option P) : Prop := ∀ a b p, φ a = some p → φ b = some p → a = b

section
variable [Fintype O] {φ : O → Option P} {v : O → F} {p : P}

lemma fiber_sum_eq_sum_indicator (φ : O → Option P) (v : O → F) (p : P) : aeval_preserves_congruence φ v p = ∑ o, algebraic_independent_of_adjoin_eq_top (φ o = some p) * v o := by
  simp [aeval_preserves_congruence, exists_full_root_presentation]

lemma partial_map_value_of_some (h : admissible_partial_map φ) {o : O} (e : φ o = some p) : aeval_preserves_congruence φ v p = v o := by
  rw [fiber_sum_eq_sum_indicator, sum_eq_single o (fun b _ hb => by rw [indicator_eq_zero_of_not (fun e' => hb (h _ _ _ e' e)), zero_mul]) (by simp)]
  rw [indicator_eq_one_of_true e, one_mul]

lemma eval_eq_zero_of_not_hit (e : ∀ o, φ o ≠ some p) : aeval_preserves_congruence φ v p = 0 := by
  rw [fiber_sum_eq_sum_indicator]
  exact sum_eq_zero fun o _ => by rw [indicator_eq_zero_of_not (e o), zero_mul]

lemma exists_preimage_of_value_one (e : aeval_preserves_congruence φ v p = 1) : ∃ o, φ o = some p := by
  by_contra hn
  exact zero_ne_one ((eval_eq_zero_of_not_hit fun o ho => hn ⟨o, ho⟩).symm.trans e)

lemma congruence_eval_eq_of_lookup {φ' : O → Option Q} {q : Q} (e : ∀ o, φ o = some p ↔ φ' o = some q) : aeval_preserves_congruence φ v p = aeval_preserves_congruence φ' v q := by
  rw [fiber_sum_eq_sum_indicator, fiber_sum_eq_sum_indicator]
  exact sum_congr rfl fun o _ => by rw [indicator_congr (e o)]

lemma eval_bind_comp [Fintype P] (φ : O → Option P) (ψ : P → Option Q) (v : O → F) (q : Q) :
    aeval_preserves_congruence ψ (aeval_preserves_congruence φ v) q = aeval_preserves_congruence (fun o => (φ o).bind ψ) v q := by
  simp only [fiber_sum_eq_sum_indicator, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [← sum_mul]
  congr 1
  rcases φ o with _ | p₀
  · simp
  · rw [sum_eq_single p₀ (fun b _ hb => by rw [indicator_eq_zero_of_not (p := some p₀ = some b) (by simpa using Ne.symm hb), mul_zero]) (by simp)]
    simp
end

def uniform_points_of_dehomogenization_2 (Ψ : O → Option (G × (J ⊕ P))) (o : O) : Option (G × J) :=
  (Ψ o).bind fun p => p.2.elim (fun s => some (p.1, s)) fun _ => none

lemma left_lookup_eq_some_iff {Ψ : O → Option (G × (J ⊕ P))} {o : O} {p : G × J} : uniform_points_of_dehomogenization_2 Ψ o = some p ↔ Ψ o = some (p.1, .inl p.2) := by
  unfold uniform_points_of_dehomogenization_2
  rcases Ψ o with _ | ⟨g, s | j⟩ <;> simp [Prod.ext_iff]

lemma admissible_partial_map.uniform_points_of_dehomogenization_2 {Ψ : O → Option (G × (J ⊕ P))} (h : admissible_partial_map Ψ) : admissible_partial_map (uniform_points_of_dehomogenization_2 Ψ) := by
  intro a b p ha hb
  rw [left_lookup_eq_some_iff] at ha hb
  exact h a b _ ha hb

def power_series_map_of_derivations (Ψ : O → Option (G × (J ⊕ P))) (h_loc_7724 : G × J → Option (G × Q)) (o : O) : Option (G × (Q ⊕ P)) :=
  (Ψ o).bind fun p => p.2.elim (fun s => (h_loc_7724 (p.1, s)).map (Prod.map id .inl)) fun j => some (p.1, .inr j)

section
variable {Ψ : O → Option (G × (J ⊕ P))} {h_loc_7724 : G × J → Option (G × Q)} {o : O} {g : G}

lemma bind_left_result_iff {q : Q} : power_series_map_of_derivations Ψ h_loc_7724 o = some (g, .inl q) ↔ (uniform_points_of_dehomogenization_2 Ψ o).bind h_loc_7724 = some (g, q) := by
  unfold power_series_map_of_derivations uniform_points_of_dehomogenization_2
  rcases Ψ o with _ | ⟨g', s | j⟩ <;> simp

lemma map_inr_iff {j : P} : power_series_map_of_derivations Ψ h_loc_7724 o = some (g, .inr j) ↔ Ψ o = some (g, .inr j) := by
  unfold power_series_map_of_derivations
  rcases Ψ o with _ | ⟨g', s | j'⟩ <;> simp

lemma admissible_partial_map.power_series_map_of_derivations (h : admissible_partial_map Ψ) (h' : admissible_partial_map h_loc_7724) : admissible_partial_map (power_series_map_of_derivations Ψ h_loc_7724) := by
  rintro a b ⟨g, q | j⟩ ha hb
  · rw [bind_left_result_iff, Option.bind_eq_some_iff] at ha hb
    obtain ⟨x, hx, hx'⟩ := ha
    obtain ⟨y, hy, hy'⟩ := hb
    obtain rfl := h' _ _ _ hx' hy'
    exact h.uniform_points_of_dehomogenization_2 a b _ hx hy
  · rw [map_inr_iff] at ha hb
    exact h _ _ _ ha hb

lemma lift_ne_none_of_point_defined (h : Ψ o ≠ none) (h' : ∀ p, uniform_points_of_dehomogenization_2 Ψ o = some p → h_loc_7724 p ≠ none) : power_series_map_of_derivations Ψ h_loc_7724 o ≠ none := by
  obtain ⟨⟨g', s | j⟩, e⟩ := Option.ne_none_iff_exists'.mp h
  · obtain ⟨r, eval_append_rename_right⟩ := Option.ne_none_iff_exists'.mp (h' (g', s) (left_lookup_eq_some_iff.mpr e))
    simp [power_series_map_of_derivations, e, eval_append_rename_right]
  · simp [power_series_map_of_derivations, e]

variable [Fintype O] [Fintype G] [Fintype J] (v : O → F)
lemma dehomogenized_eval_identity (q : Q) : aeval_preserves_congruence (power_series_map_of_derivations Ψ h_loc_7724) v (g, .inl q) = aeval_preserves_congruence h_loc_7724 (aeval_preserves_congruence (uniform_points_of_dehomogenization_2 Ψ) v) (g, q) := by
  rw [eval_bind_comp]
  exact congruence_eval_eq_of_lookup fun o => bind_left_result_iff
lemma eval_right_coordinate (j : P) : aeval_preserves_congruence (power_series_map_of_derivations Ψ h_loc_7724) v (g, .inr j) = aeval_preserves_congruence Ψ v (g, .inr j) := by
  exact congruence_eval_eq_of_lookup fun o => map_inr_iff
lemma eval_dehomogenized_inl (p : G × J) : aeval_preserves_congruence (uniform_points_of_dehomogenization_2 Ψ) v p = aeval_preserves_congruence Ψ v (p.1, .inl p.2) := by
  exact congruence_eval_eq_of_lookup fun o => left_lookup_eq_some_iff
end

def matrix_specialization_of_nonzero_coord {T : ℕ} (d : P → modular_matrix_space T) (φ : modular_matrix_space T → J → Option P) (o : modular_matrix_space T × J) : Option (modular_matrix_space T × P) :=
  (φ o.1 o.2).map fun p => (o.1 + d p, p)

section
variable {T : ℕ} {d : P → modular_matrix_space T} {φ : modular_matrix_space T → J → Option P}
lemma weierstrass_values_comparison {o : modular_matrix_space T × J} {p : modular_matrix_space T × P} : matrix_specialization_of_nonzero_coord d φ o = some p ↔ φ o.1 o.2 = some p.2 ∧ o.1 + d p.2 = p.1 := by
  unfold matrix_specialization_of_nonzero_coord
  rcases φ o.1 o.2 with _ | r
  · simp
  · simp only [Option.map_some, Option.some.injEq, Prod.ext_iff]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨rfl, h1⟩
    · rintro ⟨rfl, h1⟩
      exact ⟨h1, rfl⟩

lemma admissible_partial_map.matrix_specialization_of_nonzero_coord (h : ∀ g, admissible_partial_map (φ g)) : admissible_partial_map (matrix_specialization_of_nonzero_coord d φ) := by
  intro a b p ha hb
  rw [weierstrass_values_comparison] at ha hb
  have e1 : a.1 = b.1 := add_right_cancel (ha.2.trans hb.2.symm)
  have e2 : a.2 = b.2 := h b.1 _ _ _ (by rw [← e1]; exact ha.1) hb.1
  exact Prod.ext e1 e2

lemma eval_shifted_coordinate_1 [Fintype J] (v : modular_matrix_space T × J → F) (g : modular_matrix_space T) (p : P) :
    aeval_preserves_congruence (matrix_specialization_of_nonzero_coord d φ) v (g + d p, p) = aeval_preserves_congruence (φ g) (fun a => v (g, a)) p := by
  rw [fiber_sum_eq_sum_indicator, fiber_sum_eq_sum_indicator, Fintype.sum_prod_type, sum_eq_single g]
  · refine sum_congr rfl fun a _ => ?_
    congr 1
    exact indicator_congr (by rw [weierstrass_values_comparison]; simp)
  · intro x _ hx
    refine sum_eq_zero fun a _ => ?_
    rw [indicator_eq_zero_of_not, zero_mul]
    rw [weierstrass_values_comparison]
    rintro ⟨-, e⟩
    exact hx (by simpa using e)
  · simp
end

end
end Ari_102.PolynomialEliminationData.Place_1
