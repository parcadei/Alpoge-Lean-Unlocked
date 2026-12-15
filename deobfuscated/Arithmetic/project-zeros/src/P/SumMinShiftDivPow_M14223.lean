module
public import P.ProjectiveGeneratorsTrdegBound_M88508
import Mathlib.Algebra.Order.Floor.BigOperators

@[expose] public section

namespace Ari_102.PolynomialEliminationData.prime_transform_condition
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T w n : ℕ}

lemma weight_filtration_lt_indicator [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_one_coordinate (a · i)) (c : ℕ) :
    joint_weight_filtration (5 * w + 1) fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (a x) < c) := by
  by_cases hc : c < 2 ^ w
  · exact joint_weight_filtration_congr (h_arg_4220.carry_predicate_weight_bound w ha (fun i => depends_on_one_coordinate.const (valuation_nat_cast_eq_one_of_ne_zero w c i)) (depends_on_one_coordinate.const 0) (depends_on_one_coordinate.const 1))
      fun x => by simp [decode_encode_of_lt_two_pow hc]
  · exact joint_weight_filtration_congr joint_weight_filtration_one fun x => indicator_eq_one_of_true (by have := binary_encoding_lt_two_pow (a x); omega)

lemma weight_filtration_ge_indicator [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_one_coordinate (a · i)) (c : ℕ) :
    joint_weight_filtration (5 * w + 1) fun x => algebraic_independent_of_adjoin_eq_top (c ≤ integral_field_realization_norm_of_coords (a x)) := by
  by_cases hc : c < 2 ^ w
  · exact joint_weight_filtration_congr (h_arg_4220.carry_predicate_weight_bound w ha (fun i => depends_on_one_coordinate.const (valuation_nat_cast_eq_one_of_ne_zero w c i)) (depends_on_one_coordinate.const 0) (depends_on_one_coordinate.const 0))
      fun x => by simp [decode_encode_of_lt_two_pow hc]
  · exact growth_le_of_power_bound (joint_weight_filtration_congr (joint_weight_filtration_ternary (depends_on_one_coordinate.const 0) (depends_on_one_coordinate.const 0) (depends_on_one_coordinate.const 0) fun _ _ _ => False)
      fun x => indicator_congr (iff_false_intro (by have := binary_encoding_lt_two_pow (a x); omega))) (by omega)

lemma weight_filtration_interval_indicator [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_one_coordinate (a · i)) (h off H : ℕ) :
    joint_weight_filtration (10 * w + 2) fun x => algebraic_independent_of_adjoin_eq_top (off < h + integral_field_realization_norm_of_coords (a x) ∧ h + integral_field_realization_norm_of_coords (a x) ≤ H + off) :=
  growth_le_of_power_bound (joint_weight_filtration_congr (joint_weight_filtration_and (weight_filtration_ge_indicator ha (off + 1 - h)) (weight_filtration_lt_indicator ha (H + off + 1 - h)))
    fun x => indicator_congr (by omega)) (by omega)

omit [Val] in
lemma card_truncated_binary_vectors (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (algebraic_independent_of_adjoin_eq_top (algebraic_independent_of_adjoin_eq_top (k.1 < m) = (0 : F) → z k = 0) : DifferentialHeightData) =
    2 ^ min n m := by
  refine (sum_pi_prod_eq_prod_sum (X := fun _ => F)
    fun (k : Fin n) (y : F) => (algebraic_independent_of_adjoin_eq_top (algebraic_independent_of_adjoin_eq_top (k.1 < m) = (0 : F) → y = 0) : DifferentialHeightData)).trans ?_
  have h (k : Fin n) :
      ∑ y : F, (algebraic_independent_of_adjoin_eq_top (algebraic_independent_of_adjoin_eq_top (k.1 < m) = (0 : F) → y = 0) : DifferentialHeightData) = if k.1 < m then 2 else 1 := by
    by_cases hk : k.1 < m <;> simp [hk, algebraic_independent_of_adjoin_eq_top, ZMod]
  simp_rw [h, prod_ite, prod_const_one, mul_one, prod_const, Fin.card_filter_val_lt]

lemma weight_filtration_pow_min [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_one_coordinate (a · i)) (n : ℕ) :
    joint_weight_filtration (1003 * (n + w + 1)) fun x => 2 ^ min n (integral_field_realization_norm_of_coords (a x)) := by
  have h1 : joint_weight_filtration (1000 * (n + w + 1)) fun y : ι ⊕ (Fin n ⊕ Fin n) → F =>
      algebraic_independent_of_adjoin_eq_top (∀ j, y (.inr (.inl j)) = algebraic_independent_of_adjoin_eq_top (j.1 < integral_field_realization_norm_of_coords fun i => a (fun k => y (.inl k)) i)) :=
    weight_filtration_threshold_vector (fun i => (ha i).exists_polynomial_lift_with_support Sum.inl) fun j => depends_on_one_coordinate.exists_complex_lattice_realization _
  have h2 : joint_weight_filtration (Fintype.card (Fin n) * 1) fun y : ι ⊕ (Fin n ⊕ Fin n) → F =>
      algebraic_independent_of_adjoin_eq_top (∀ k, y (.inr (.inl k)) = 0 → y (.inr (.inr k)) = 0) :=
    joint_weight_filtration_forall fun k => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.const 0) fun p q _ => p = 0 → q = 0
  refine growth_le_of_power_bound (joint_weight_filtration_congr (joint_weight_sum (joint_weight_filtration_and h1 h2)) fun x => ?_) (by simp; omega)
  have e (o : Fin n → F) : (algebraic_independent_of_adjoin_eq_top (∀ j, o j = algebraic_independent_of_adjoin_eq_top (j.1 < integral_field_realization_norm_of_coords (a x))) : DifferentialHeightData) =
      algebraic_independent_of_adjoin_eq_top (o = fun j => algebraic_independent_of_adjoin_eq_top (j.1 < integral_field_realization_norm_of_coords (a x))) := indicator_congr funext_iff.symm
  rw [sum_pi_sum_type_mul, ← card_truncated_binary_vectors (integral_field_realization_norm_of_coords (a x))]
  simp only [Sum.elim_inl, Sum.elim_inr, ← indicator_mul_indicator, ← mul_sum]
  eta_reduce
  simp only [e, sum_indicator_eq_mul, prod_indicator_eq_indicator_forall]

omit [Val] in
lemma binary_value_drop (z : Fin (T + w) → F) : integral_field_realization_norm_of_coords (fun k => z (Fin.natAdd T k)) = integral_field_realization_norm_of_coords z / 2 ^ T := by
  have hl := binary_encoding_lt_two_pow fun i : Fin T => z (Fin.castAdd w i)
  rw [binary_encoding_eq_sum] at hl
  rw [binary_encoding_eq_sum z, Fin.sum_univ_add, binary_encoding_eq_sum]
  simp_rw [Fin.val_natAdd, pow_add, ← mul_assoc, mul_right_comm _ (2 ^ T), ← sum_mul]
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by simpa using hl), zero_add]

private lemma joint_weight_filtration_mul {s s' : ℕ} {Φ Ψ : (ι → F) → DifferentialHeightData} (h : joint_weight_filtration s Φ) (h' : joint_weight_filtration s' Ψ) :
    joint_weight_filtration (s + s') fun x => Φ x * Ψ x :=
  joint_weight_filtration.mono (joint_weight_filtration.valuation_bound_finset_prod (J := Bool) (s := fun t => if t then s else s')
    (Φ := fun t => if t then Φ else Ψ) fun t => by cases t <;> assumption) (by simp) fun x => by simp

lemma exists_shifted_weight_function [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, depends_on_one_coordinate (a · i))
    (hd : ∀ i, depends_on_one_coordinate (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → DifferentialHeightData, joint_weight_filtration (1100 * (n + T + w + 1)) f ∧
      ∀ x, integral_field_realization_norm_of_coords (a x) ≤ off → f x = 2 ^ min n ((off - integral_field_realization_norm_of_coords (a x) + integral_field_realization_norm_of_coords (ad x)) / 2 ^ T) := by
  let c (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (.inr (false, i))
  let q (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (.inr (true, i))
  let a' (y : ι ⊕ Bool × Fin (T + w) → F) := a fun j => y (.inl j)
  let add_lt_of_lt_1 (y : ι ⊕ Bool × Fin (T + w) → F) := ad fun j => y (.inl j)
  have hA := joint_weight_coordinate_test (T + w) (a := fun _ => valuation_nat_cast_eq_one_of_ne_zero (T + w) off) (b := fun y => generic_point_degree_comparison (T + w) (add_lt_of_lt_1 y))
    (c := c) (fun _ => depends_on_one_coordinate.const _) (depends_on_one_coordinate_comparison fun i => (hd i).exists_polynomial_lift_with_support Sum.inl) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.const 0)
  have hB := joint_weight_coordinate_test (T + w) (a := q) (b := fun y => generic_point_degree_comparison (T + w) (a' y)) (c := c)
    (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate_comparison fun i => (ha i).exists_polynomial_lift_with_support Sum.inl) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.const 0)
  have hP := weight_filtration_pow_min (a := fun y k => q y (Fin.natAdd T k)) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) n
  refine ⟨_, growth_le_of_power_bound (joint_weight_sum (joint_weight_filtration_mul (joint_weight_filtration_and hA hB) hP)) (by simp; omega), fun x hx => ?_⟩
  have hT : 2 ^ w + 2 ^ T ≤ 2 ^ (T + w) + 1 := by
    rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := T), Nat.one_le_two_pow (n := w)]
  have hX : off + integral_field_realization_norm_of_coords (ad x) < 2 ^ (T + w) := by have := binary_encoding_lt_two_pow (ad x); omega
  set b₀ : Bool × Fin (T + w) → F :=
    fun p => valuation_nat_cast_eq_one_of_ne_zero (T + w) (if p.1 then off + integral_field_realization_norm_of_coords (ad x) - integral_field_realization_norm_of_coords (a x) else off + integral_field_realization_norm_of_coords (ad x)) p.2
  have key (b : Bool × Fin (T + w) → F) : (integral_field_realization_norm_of_coords (fun i => b (false, i)) = off + integral_field_realization_norm_of_coords (ad x) ∧
      integral_field_realization_norm_of_coords (fun i => b (false, i)) = integral_field_realization_norm_of_coords (fun i => b (true, i)) + integral_field_realization_norm_of_coords (a x)) ↔ b = b₀ := by
    simp only [b₀, funext_iff, Prod.forall, Bool.forall_bool, ↓reduceIte, Bool.false_eq_true]
    refine ⟨fun ⟨h1, h2⟩ => ⟨congrFun (tuple_eq_of_code h1), congrFun (tuple_eq_of_code (by omega))⟩, fun ⟨h1, h2⟩ => ?_⟩
    rw [funext h1, funext h2, decode_encode_of_lt_two_pow hX, decode_encode_of_lt_two_pow (by omega)]
    omega
  have ho : off < 2 ^ (T + w) := hoff.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  simp only [Sum.elim_inl, Sum.elim_inr, c, q, a', add_lt_of_lt_1, coordinate_norm_invariant (Nat.le_add_left _ _),
    coordinate_norm_invariant (Nat.le_add_right _ _), decode_encode_of_lt_two_pow ho, ZMod.val_zero, add_zero]
  eta_reduce
  simp only [key, sum_indicator_eq_mul, b₀, ↓reduceIte]
  rw [binary_value_drop, decode_encode_of_lt_two_pow (by omega)]
  congr 3
  omega

omit [Val] in
lemma sum_add_div_range {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  exact_mod_cast Int.sum_range_add_ediv (q : ℤ) hN

omit [Val] in
lemma sum_min_shift_div_pow {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : modular_matrix_space T, min n ((q + integral_field_realization_norm_of_coords g) / 2 ^ T) = q := by
  have h2 : 0 < 2 ^ T := by positivity
  have (g : modular_matrix_space T) : min n ((q + integral_field_realization_norm_of_coords g) / 2 ^ T) = (q + integral_field_realization_norm_of_coords g) / 2 ^ T :=
    min_eq_right (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h2).2 (by have := binary_encoding_lt_two_pow g; nlinarith)))
  simp_rw [this]
  conv_rhs => rw [← sum_add_div_range h2 q, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun _ => rfl

lemma exists_indexed_valuation_function [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, depends_on_one_coordinate (a · i))
    (hd : ∀ i, depends_on_one_coordinate (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData, has_prescribed_valuation_exponents (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, integral_field_realization_norm_of_coords (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, hfx⟩ := exists_shifted_weight_function ha hd n hoff
  refine ⟨_, valuation_exponent_laws.loc (T := T) hf, fun x S hx hS hSo h_loc_14406 => ?_⟩
  simp only [fun g => hfx (x g) ((hS g).trans_le hSo), hS, hx, prod_pow_eq_pow_sum]
  rw [sum_min_shift_div_pow (by omega)]

end
end Ari_102.PolynomialEliminationData.prime_transform_condition
