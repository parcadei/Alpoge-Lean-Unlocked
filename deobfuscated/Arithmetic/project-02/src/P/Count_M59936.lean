module

public import P.EtaleSolutionProductRatio_M76094

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
variable [V : Val]
namespace Pol_100

lemma coordinate_bound_congr {ι : Type} [Nonempty ι] {m n : ℕ} {a : (ι → F) → Fin m → F} {b : (ι → F) → Fin n → F}
    (ha : ∀ i, depends_on_one_coordinate (a · i)) (hb : ∀ i, depends_on_one_coordinate (b · i)) : joint_weight_filtration (m + n) fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (a x) = integral_field_realization_norm_of_coords (b x)) := by
  refine (joint_weight_eq_indicator (depends_on_one_coordinate_comparison (w := m + n) ha) (depends_on_one_coordinate_comparison (w := m + n) hb)).mono (by simp) fun x => indicator_congr ?_
  rw [← binary_encoding_injective.eq_iff, coordinate_norm_invariant (Nat.le_add_right m n), coordinate_norm_invariant (Nat.le_add_left n m)]

omit V in
lemma coordinate_sum_lt_power {J : Type} {v n : ℕ} {S : Finset J} (h : #S ≤ 2 ^ n) (a : J → Fin v → F) :
    ∑ j ∈ S, integral_field_realization_norm_of_coords (a j) < 2 ^ (v + n) := by
  have h1 : ∑ j ∈ S, integral_field_realization_norm_of_coords (a j) ≤ #S * (2 ^ v - 1) :=
    sum_le_card_nsmul _ _ _ fun j _ => Nat.le_sub_one_of_lt (binary_encoding_lt_two_pow _)
  have h2 : 2 ^ n * (2 ^ v - 1) < 2 ^ n * 2 ^ v :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_one_lt (by positivity)) (by positivity)
  have h3 := Nat.mul_le_mul_right (2 ^ v - 1) h
  rw [pow_add, mul_comm]; omega

omit V in
lemma exists_bounded_binary_partition {J : Type} {m : ℕ} {S : Finset J} (h : #S ≤ 2 * m) :
    ∃ H : Bool → Finset J, (∀ b, #(H b) ≤ m) ∧ ∀ f : J → ℕ, ∑ j ∈ S, f j = ∑ j ∈ H true, f j + ∑ j ∈ H false, f j := by
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (s := S) (n := min m #S) (min_le_right _ _)
  refine ⟨fun b => cond b (S \ A) A, ?_, fun f => (sum_sdiff hA).symm⟩
  rintro (_ | _)
  · simp [hc]
  · simp only [Bool.cond_true, card_sdiff_of_subset hA, hc]; omega

lemma coordinate_sum_filtration_of_card_le {J : Type} {v : ℕ} (n : ℕ) : ∃ s, s + 8 * (v + n) + 15 ≤ 2 ^ n * (15 * (v + 1)) ∧
    ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin v → F) (o : (ι → F) → Fin (v + n) → F),
      #S ≤ 2 ^ n → (∀ j i, depends_on_one_coordinate (a · j i)) → (∀ i, depends_on_one_coordinate (o · i)) →
      joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (o x) = ∑ j ∈ S, integral_field_realization_norm_of_coords (a x j)) := by
  induction n with
  | zero =>
    refine ⟨2 * v, by omega, fun S ι _ a o hS ha ho => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact (coordinate_bound_congr (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [binary_encoding_eq_sum]
    · obtain rfl : S = {j} := eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => card_le_one.1 hS i hi j hj⟩
      exact (coordinate_bound_congr ho (ha j)).mono (by omega) fun x => by simp
  | succ n ih =>
    obtain ⟨s, hs, ih⟩ := ih
    refine ⟨2 * (v + n) + (2 * s + (6 * (v + (n + 1)) + 1)), by rw [pow_succ, mul_right_comm]; omega,
      fun S ι _ a o hS ha ho => ?_⟩
    obtain ⟨H, hH, e⟩ := exists_bounded_binary_partition (m := 2 ^ n) (hS.trans_eq (pow_succ' 2 n))
    have hw : v + n ≤ v + (n + 1) := by omega
    refine (independence_of_coordinate_norms (w := v + n) (v := fun x b => ∑ j ∈ H b, integral_field_realization_norm_of_coords (a x j))
      (p := fun x c => integral_field_realization_norm_of_coords (o x) = c true + c false) (fun x b => coordinate_sum_lt_power (hH b) _)
      (joint_weight_filtration_forall fun b => ih (H b) (ι ⊕ Bool × Fin (v + n)) (fun x => a fun i => x (.inl i))
        (fun x i => x (.inr (b, i))) (hH b) (fun j i => (ha j i).exists_polynomial_lift_with_support Sum.inl) fun i => depends_on_one_coordinate.exists_complex_lattice_realization _)
      (joint_weight_filtration_congr (joint_weight_coordinate_test (v + (n + 1)) (a := fun x => generic_point_degree_comparison _ fun i => x (.inr (true, i)))
        (b := fun x => generic_point_degree_comparison _ fun i => x (.inr (false, i))) (depends_on_one_coordinate_comparison fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate_comparison fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
        (fun i => (ho i).exists_polynomial_lift_with_support Sum.inl) (depends_on_one_coordinate.const 0)) fun x => ?_)).mono (by simp) fun x => by rw [e]
    simp only [coordinate_norm_invariant hw, ZMod.val_zero, add_zero]

omit V in
lemma exists_uniform_cone_tests (m : ℕ) : ∃ n, m ≤ 2 ^ n ∧ 2 ^ n ≤ 2 * m + 1 := by
  refine ⟨Nat.clog 2 m, Nat.le_pow_clog one_lt_two _, ?_⟩
  rcases le_or_gt m 1 with h | h
  · simp [Nat.clog_of_right_le_one h]
  · have := Nat.pow_pred_clog_lt_self one_lt_two h
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h), pow_succ]; omega

variable {ι J : Type} [Nonempty ι] [Fintype J]

lemma weight_filtration_coordinate_sum {v w : ℕ} {a : (ι → F) → J → Fin v → F} {o : (ι → F) → Fin w → F} (ha : ∀ j i, depends_on_one_coordinate (a · j i))
    (ho : ∀ i, depends_on_one_coordinate (o · i)) :
    joint_weight_filtration (45 * (card J * (v + 1)) + w) fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (o x) = ∑ j, integral_field_realization_norm_of_coords (a x j)) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact (coordinate_bound_congr (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [binary_encoding_eq_sum]
  obtain ⟨n, h1, h2⟩ := exists_uniform_cone_tests (card J)
  obtain ⟨s, hs, ht⟩ := coordinate_sum_filtration_of_card_le (J := J) (v := v) n
  refine (independence_of_coordinate_norms (G := Unit) (w := v + n) (v := fun x _ => ∑ j, integral_field_realization_norm_of_coords (a x j))
    (p := fun x c => integral_field_realization_norm_of_coords (o x) = c ()) (fun x _ => coordinate_sum_lt_power h1 _)
    (joint_weight_filtration_forall fun b => ht univ (ι ⊕ Unit × Fin (v + n)) (fun x => a fun i => x (.inl i))
      (fun x i => x (.inr (b, i))) h1 (fun j i => (ha j i).exists_polynomial_lift_with_support Sum.inl) fun i => depends_on_one_coordinate.exists_complex_lattice_realization _)
    (coordinate_bound_congr (fun i => (ho i).exists_polynomial_lift_with_support Sum.inl) fun i => depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr ((), i)))).mono ?_ fun x => rfl
  have h3 : 2 ^ n ≤ 3 * card J := by have : 0 < card J := Fintype.card_pos; omega
  have h4 := Nat.mul_le_mul_right (15 * (v + 1)) h3
  have h5 : 3 * card J * (15 * (v + 1)) = 45 * (card J * (v + 1)) := by ring
  simp only [Fintype.card_unit]; omega

omit [Nonempty ι] in
lemma weight_equals_sum_over_fibers (a : J → F) : wt a = ∑ j, integral_field_realization_norm_of_coords fun _ : Fin 1 => a j := by
  rw [wt, card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases eq_zero_or_one_2 (a j) with e | e <;> simp [e, binary_encoding_eq_sum, ZMod.val_one]

omit V [Nonempty ι] in
lemma finsupp_weight_bound (a : J → F) : wt a ≤ card J := card_le_univ _

lemma count_1 {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F} (ha : ∀ j, depends_on_one_coordinate (a · j))
    (ho : ∀ i, depends_on_one_coordinate (o · i)) : joint_weight_filtration (90 * card J + w) fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (o x) = wt (a x)) :=
  (weight_filtration_coordinate_sum (a := fun x j (_ : Fin 1) => a x j) (fun j _ => ha j) ho).mono (by omega) fun x => by rw [weight_equals_sum_over_fibers]

def weighted_sequence_term {n : ℕ} (j : Fin n) : Fin n := ⟨j - 1, (Nat.sub_le _ _).trans_lt j.2⟩

lemma weighted_sequence_bound {n N : ℕ} (o : Fin n → F) : (∀ j, o j = algebraic_independent_of_adjoin_eq_top (j.1 < N)) ↔
    (∀ j, o j = 1 → o (weighted_sequence_term j) = 1) ∧ wt o ≤ N ∧ (wt o < N → ∀ j, o j = 1) := by
  simp only [eq_indicator_iff_1]
  have key : (∀ j, o j = 1 → o (weighted_sequence_term j) = 1) → ∀ j : Fin n, j.1 < wt o ↔ o j = 1 := fun h j => by
    refine Fin.lt_card_filter_univ_iff_apply_of_imp (o · = 1) fun i k hk hi => ?_
    obtain ⟨i, hi'⟩ := i
    induction i with
    | zero => rwa [show k = ⟨0, hi'⟩ from Fin.ext (Nat.le_zero.1 hk)]
    | succ i ih =>
      rcases hk.eq_or_lt with e | l
      exacts [e ▸ hi, ih (by omega) (Nat.le_of_lt_succ l) (h _ hi)]
  have hn : wt o ≤ n := (finsupp_weight_bound o).trans_eq (Fintype.card_fin n)
  constructor
  · intro h
    have mono : ∀ j, o j = 1 → o (weighted_sequence_term j) = 1 := fun j hj => (h _).2 ((Nat.sub_le _ _).trans_lt ((h j).1 hj))
    refine ⟨mono, not_lt.1 fun l => ?_, fun l j => ?_⟩
    · exact lt_irrefl N ((h ⟨N, l.trans_le hn⟩).1 ((key mono _).1 l))
    · rcases hn.eq_or_lt with e | l'
      · exact (key mono j).1 (j.2.trans_eq e.symm)
      · exact absurd ((key mono ⟨_, l'⟩).2 ((h _).2 l)) (lt_irrefl _)
  · rintro ⟨mono, h1, h2⟩ j
    rcases h1.eq_or_lt with e | l
    · rw [← key mono, e]
    · exact iff_of_true (h2 l j) (((key mono j).2 (h2 l j)).trans l)

omit [Nonempty ι] in
lemma residual_coordinate_dependence {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, depends_on_one_coordinate (a · i))
    (ho : ∀ i, depends_on_one_coordinate (o · i)) : joint_weight_filtration (200 * (n + w + 1)) fun x => algebraic_independent_of_adjoin_eq_top (∀ j, o x j = algebraic_independent_of_adjoin_eq_top (j.1 < integral_field_realization_norm_of_coords (a x))) := by
  have c : ∀ t, depends_on_one_coordinate fun x : ι ⊕ Option (Fin (n + w)) → F => x (.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
  have ho' := fun j => (ho j).exists_polynomial_lift_with_support (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  have ha' := depends_on_one_coordinate_comparison (w := n + w) fun j => (ha j).exists_polynomial_lift_with_support (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_filtration_and (count_1 ho' fun i => c (some i))
    (h_arg_4220.carry_predicate_weight_bound (n + w) (fun i => c (some i)) ha' (depends_on_one_coordinate.const 0) (c none)))
    (joint_weight_filtration_and (joint_weight_filtration_forall fun j => joint_weight_filtration_ternary (ho' j) (ho' (weighted_sequence_term j)) (ho' j) fun p q _ => p = 1 → q = 1)
    (joint_weight_filtration_and (h_arg_4220.carry_predicate_weight_bound (n + w) (fun i => c (some i)) ha' (depends_on_one_coordinate.const 1) (depends_on_one_coordinate.const 1))
      (joint_weight_filtration_forall fun j => joint_weight_filtration_ternary (c none) (ho' j) (ho' j) fun p q _ => p = 1 → q = 1))))
    (fun x t => t.elim (algebraic_independent_of_adjoin_eq_top (wt (o x) < integral_field_realization_norm_of_coords (a x))) (valuation_nat_cast_eq_one_of_ne_zero (n + w) (wt (o x)))) fun x u => ?_) (by simp; omega)
  have hlt : wt (o x) < 2 ^ (n + w) :=
    ((finsupp_weight_bound _).trans (by simp)).trans_lt (Nat.lt_two_pow_self (n := n + w))
  simp only [Sum.elim_inl, Sum.elim_inr, coordinate_norm_invariant (Nat.le_add_left w n), zero_ne_one, and_false, or_false, and_true,
    true_iff, ← le_iff_lt_or_eq, weighted_sequence_bound]
  refine (and_congr_left' ⟨fun h => funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (_ | i)
    exacts [eq_indicator_iff_1.2 (h.1 ▸ h.2), congrFun (tuple_eq_of_code h.1) i]
  · rintro rfl
    simp only [Option.elim, decode_encode_of_lt_two_pow hlt, indicator_eq_one_iff_2, and_self]
  · rintro rfl
    simp only [Option.elim, decode_encode_of_lt_two_pow hlt, indicator_eq_one_iff_2, imp_forall_iff]

end Pol_100
end
end Ari_102.PolynomialEliminationData
