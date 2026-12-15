module

public import P.ArithmeticAction_M60074
import P.ExistsCombinedThetaData_M77173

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

variable {J : Type} [Fintype J] {n : ℕ}

def ordered_tuple_condition {R : Type} (e : J ≃ Fin n) (k : J → R) : Prop :=
  ∀ s s' s'', e s ≤ e s' → e s' ≤ e s'' → k s = k s'' → k s' = k s

lemma exists_joint_weight_filtration {C : Type} [Fintype C] [Nonempty C] (e : J ≃ Fin (n + 1)) {T : ℕ} (hn : n + 1 ≤ 2 ^ T)
    (hC : card C ≤ T + 1) : ∃ σ : (J → C → F) → J ≃ J, (∀ c : J → C → F, ordered_tuple_condition e fun s => c (σ c s)) ∧
      joint_weight_filtration (10 ^ 5 * (n + 1) * (T + 1) ^ 3) fun x : Bool × J × C → F =>
        algebraic_independent_of_adjoin_eq_top (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t)) := by
  let eventually_residue_span_bound := (Fintype.equivFin C).symm
  let f := fun (c : J → C → F) (p : Fin (n + 1)) => integral_field_realization_norm_of_coords fun i => c (e.symm p) (eventually_residue_span_bound i)
  obtain ⟨L, r, h1, h2, h3⟩ := exists_coordinatewise_representation (n := n) eventually_residue_span_bound hn
  refine ⟨fun c => e.trans ((Tuple.sort (f c)).trans e.symm), fun c s s' s'' l l' k => ?_, ?_⟩
  · have m := Tuple.monotone_sort (f c)
    have k' : f c (Tuple.sort (f c) (e s)) = f c (Tuple.sort (f c) (e s'')) :=
      congrArg (fun r : C → F => integral_field_realization_norm_of_coords fun i => r (eventually_residue_span_bound i)) k
    have := binary_encoding_injective (le_antisymm ((m l').trans k'.ge) (m l))
    exact funext (eventually_residue_span_bound.surjective.forall.2 (congrFun this))
  have h4 := joint_weight_bound (J := Bool × Fin (n + 1)) (PrimeAdicLiftingHypotheses := Fin T) (Kv := C) (N := 2 * (n + 1)) (k := T + 1) (b := 8 * (T + 1))
    (by simp) (by rw [pow_succ]; omega) (by simp; omega)
  have h5 : joint_weight_filtration _ (differential_height_data (n := n + 1) eventually_residue_span_bound) := joint_weight_filtration_congr (joint_weight_sum (h2.mul (h4.comp h1))) h3
  refine (joint_weight_filtration_reindex h5 fun y => (y.1, e.symm y.2.1, y.2.2)).mono ?_ fun x => indicator_congr ?_
  · have a1 : (T + 1 + 1) ^ 2 ≤ (2 * (T + 1)) ^ 2 := by gcongr; omega
    have a2 : T + 1 ≤ (T + 1) ^ 3 := Nat.le_self_pow (by simp) _
    have a3 : n * (5 * (card C + T) + 3) ≤ (n + 1) * (13 * (T + 1) ^ 3) := by gcongr <;> omega
    have le_one_sub_inv_mul : (n + 1) * T ≤ (n + 1) * (T + 1) ^ 3 := by gcongr; omega
    have iterate_two_pow_le_ack := Nat.mul_le_mul_left (2 * (n + 1) * (8 * (T + 1))) a1
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((n + 1) * (T + 1) ^ 3)]
  · simp only [e.symm.surjective.forall, Equiv.trans_apply, Equiv.apply_symm_apply, f]

variable {J' Kv : Type} {b s s' : ℕ} {Num_100 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}

lemma plane_label_condition.nor_100 [Nonempty J] (h : plane_label_condition Kv s Num_100 φ) (k : J → Option (Fin b) → F) :
    theta_matrix_compatibility Kv s (Num_100 k) (φ k) :=
  joint_weight_filtration.comp h (g := fun x => Sum.elim x fun p => k p.1 p.2) (by rintro (_ | _); exacts [depends_on_one_coordinate.exists_complex_lattice_realization _, depends_on_one_coordinate.const _])

lemma plane_label_condition.sorted (h : plane_label_condition Kv s Num_100 φ) {σ : (J → Option (Fin b) → F) → J ≃ J}
    (h' : joint_weight_filtration s' fun x : Bool × J × Option (Fin b) → F =>
      algebraic_independent_of_adjoin_eq_top (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    theta_matrix_compatibility Kv (card J * (b + 1) + (s' + s)) (fun c => Num_100 (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  have n1 := h'.comp (g := fun (y : (J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F) i =>
    y (cond i.1 (.inr i.2) (.inl (.inl i.2.1, .inl i.2.2)))) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and n1 h) (fun x i => x (.inl (σ (fun a t => x (.inl a, .inl t)) i.1), .inl i.2))
    fun x u => ?_) (by simp)
  simp only [Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun H => funext fun i => H i.1 i.2, fun H _ _ => congrFun H _⟩).trans (and_congr_right ?_)
  rintro rfl
  rfl

end
end Ari_102.PolynomialEliminationData.Place_1
