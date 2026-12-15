module

public import P.ProjectiveGeneratorsTrdegBound_M88508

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
  · refine joint_weight_filtration_congr (PolynomialEliminationData.h_arg_4220.carry_predicate_weight_bound w ha (fun i => depends_on_one_coordinate.const (valuation_nat_cast_eq_one_of_ne_zero w c i)) (depends_on_one_coordinate.const 0) (depends_on_one_coordinate.const 1)) fun x => ?_
    simp [decode_encode_of_lt_two_pow hc]
  · exact joint_weight_filtration_congr joint_weight_filtration_one fun x => indicator_eq_one_of_true ((binary_encoding_lt_two_pow _).trans_le (not_lt.1 hc))

lemma weight_filtration_ge_indicator [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_one_coordinate (a · i)) (c : ℕ) :
    joint_weight_filtration (5 * w + 1) fun x => algebraic_independent_of_adjoin_eq_top (c ≤ integral_field_realization_norm_of_coords (a x)) := by
  by_cases hc : c < 2 ^ w
  · refine joint_weight_filtration_congr (PolynomialEliminationData.h_arg_4220.carry_predicate_weight_bound w ha (fun i => depends_on_one_coordinate.const (valuation_nat_cast_eq_one_of_ne_zero w c i)) (depends_on_one_coordinate.const 0) (depends_on_one_coordinate.const 0)) fun x => ?_
    simp [decode_encode_of_lt_two_pow hc]
  · refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_filtration_ternary (depends_on_one_coordinate.const 0) (depends_on_one_coordinate.const 0) (depends_on_one_coordinate.const 0) fun _ _ _ => False) (by omega))
      fun x => indicator_congr (iff_false_intro fun h => hc (h.trans_lt (binary_encoding_lt_two_pow _)))

lemma weight_filtration_interval_indicator [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_one_coordinate (a · i)) (h off H : ℕ) :
    joint_weight_filtration (10 * w + 2) fun x => algebraic_independent_of_adjoin_eq_top (off < h + integral_field_realization_norm_of_coords (a x) ∧ h + integral_field_realization_norm_of_coords (a x) ≤ H + off) :=
  (joint_weight_filtration_and (weight_filtration_ge_indicator ha (off + 1 - h)) (weight_filtration_lt_indicator ha (H + off + 1 - h))).mono (by omega)
    fun x => indicator_congr (by omega)

omit [Val] in
lemma card_truncated_binary_vectors (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (algebraic_independent_of_adjoin_eq_top (algebraic_independent_of_adjoin_eq_top (k.1 < m) = (0 : F) → z k = 0) : DifferentialHeightData) =
    2 ^ min n m := by
  have one : ∀ k : ℕ, ∑ y : F, (algebraic_independent_of_adjoin_eq_top (algebraic_independent_of_adjoin_eq_top (k < m) = (0 : F) → y = 0) : DifferentialHeightData) = if k < m then 2 else 1 := fun k => by
    rw [show (univ : Finset F) = {0, 1} from rfl]
    by_cases h : k < m <;> simp [h, one_add_one_eq_two]
  rw [sum_pi_prod_eq_prod_sum fun (k : Fin n) (y : F) => (algebraic_independent_of_adjoin_eq_top (algebraic_independent_of_adjoin_eq_top (k.1 < m) = (0 : F) → y = 0) : DifferentialHeightData)]
  simp only [one]
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < m then (2 : DifferentialHeightData) else 1), prod_ite, prod_const_one, mul_one,
    prod_const]
  congr 1
  rw [← card_range (min n m)]
  congr 1
  ext k; simp

lemma weight_filtration_pow_min [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_one_coordinate (a · i)) (n : ℕ) :
    joint_weight_filtration (1003 * (n + w + 1)) fun x => 2 ^ min n (integral_field_realization_norm_of_coords (a x)) := by
  have residual_coordinate_dependence := weight_filtration_threshold_vector (ι := ι ⊕ Fin n) (o := fun x k => x (.inr k)) (fun i => (ha i).exists_polynomial_lift_with_support Sum.inl)
    fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  have free := joint_weight_sum (ι := ι ⊕ Fin n) (B := Fin n) (joint_weight_filtration_prod fun k : Fin n =>
    joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (.inr k))) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr k)) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr k)) fun m z _ => m = 0 → z = 0)
  refine (joint_weight_sum (residual_coordinate_dependence.mul free)).mono (by simp; omega) fun x => ?_
  rw [← card_truncated_binary_vectors, ← sum_indicator_eq_mul (fun k : Fin n => (algebraic_independent_of_adjoin_eq_top (k.1 < integral_field_realization_norm_of_coords (a x)) : F))
    fun o => ∑ z : Fin n → F, ∏ k, (algebraic_independent_of_adjoin_eq_top (o k = 0 → z k = 0) : DifferentialHeightData)]
  exact sum_congr rfl fun o _ => congrArg (· * _) (indicator_congr funext_iff.symm)

omit [Val] in
lemma binary_value_drop (z : Fin (T + w) → F) : integral_field_realization_norm_of_coords (fun k => z (Fin.natAdd T k)) = integral_field_realization_norm_of_coords z / 2 ^ T := by
  have e : integral_field_realization_norm_of_coords z = integral_field_realization_norm_of_coords (fun k => z (Fin.castAdd w k)) + 2 ^ T * integral_field_realization_norm_of_coords fun k => z (Fin.natAdd T k) := by
    simp only [binary_encoding_eq_sum, Fin.sum_univ_add, mul_sum, Fin.val_castAdd, Fin.val_natAdd, pow_add]
    congr 1; exact sum_congr rfl fun i _ => by ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (binary_encoding_lt_two_pow _), zero_add]

lemma exists_shifted_weight_function [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, depends_on_one_coordinate (a · i))
    (hd : ∀ i, depends_on_one_coordinate (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → DifferentialHeightData, joint_weight_filtration (1100 * (n + T + w + 1)) f ∧
      ∀ x, integral_field_realization_norm_of_coords (a x) ≤ off → f x = 2 ^ min n ((off - integral_field_realization_norm_of_coords (a x) + integral_field_realization_norm_of_coords (ad x)) / 2 ^ T) := by
  let B := Bool × Fin (T + w)
  have v : ∀ t, depends_on_one_coordinate fun x : ι ⊕ B → F => x (.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
  have exists_quartic_theta_relation := joint_weight_coordinate_test (T + w) (ι := ι ⊕ B) (a := fun _ => valuation_nat_cast_eq_one_of_ne_zero (T + w) off)
    (b := fun x => generic_point_degree_comparison (T + w) (ad fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => depends_on_one_coordinate.const _) (depends_on_one_coordinate_comparison fun i => (hd i).exists_polynomial_lift_with_support Sum.inl) (fun _ => v _) (depends_on_one_coordinate.const 0)
  have add_two_le_growth := joint_weight_coordinate_test (T + w) (ι := ι ⊕ B) (a := fun x k => x (.inr (true, k)))
    (b := fun x => generic_point_degree_comparison (T + w) (a fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => v _) (depends_on_one_coordinate_comparison fun i => (ha i).exists_polynomial_lift_with_support Sum.inl) (fun _ => v _) (depends_on_one_coordinate.const 0)
  have pow := weight_filtration_pow_min (ι := ι ⊕ B) (a := fun x k => x (.inr (true, Fin.natAdd T k))) (fun _ => v _) n
  refine ⟨_, growth_le_of_power_bound (joint_weight_sum ((joint_weight_filtration_and exists_quartic_theta_relation add_two_le_growth).mul pow)) (by simp [B]; omega), fun x hx => ?_⟩
  have exi_138 : off + integral_field_realization_norm_of_coords (ad x) < 2 ^ (T + w) := by
    have := binary_encoding_lt_two_pow (ad x)
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos T)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos w)
    rw [pow_add, hp, hq]; nlinarith [Nat.zero_le (p * q)]
  let b₀ : B → F := fun t => valuation_nat_cast_eq_one_of_ne_zero (T + w) (cond t.1 (off - integral_field_realization_norm_of_coords (a x) + integral_field_realization_norm_of_coords (ad x)) (off + integral_field_realization_norm_of_coords (ad x))) t.2
  have h0 : integral_field_realization_norm_of_coords (fun k => b₀ (false, k)) = off + integral_field_realization_norm_of_coords (ad x) := decode_encode_of_lt_two_pow exi_138
  have h1 : integral_field_realization_norm_of_coords (fun k => b₀ (true, k)) = off - integral_field_realization_norm_of_coords (a x) + integral_field_realization_norm_of_coords (ad x) :=
    decode_encode_of_lt_two_pow (k := off - integral_field_realization_norm_of_coords (a x) + integral_field_realization_norm_of_coords (ad x)) (by omega)
  simp only [Sum.elim_inl, Sum.elim_inr, coordinate_norm_invariant (Nat.le_add_right T w), coordinate_norm_invariant (Nat.le_add_left w T),
    decode_encode_of_lt_two_pow (show off < 2 ^ (T + w) by omega), ZMod.val_zero, add_zero]
  rw [← h1, ← binary_value_drop, ← sum_indicator_eq_mul b₀ fun b => (2 : DifferentialHeightData) ^ min n (integral_field_realization_norm_of_coords fun k => b (true, Fin.natAdd T k))]
  refine sum_congr rfl fun b _ => congrArg (· * _) (indicator_congr ?_)
  change integral_field_realization_norm_of_coords (fun k => b (false, k)) = off + integral_field_realization_norm_of_coords (ad x) ∧
    integral_field_realization_norm_of_coords (fun k => b (false, k)) = integral_field_realization_norm_of_coords (fun k => b (true, k)) + integral_field_realization_norm_of_coords (a x) ↔ _
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro ⟨_ | _, k⟩
    · exact congrFun (tuple_eq_of_code h.1) k
    · exact congrFun (tuple_eq_of_code (show integral_field_realization_norm_of_coords (fun k => b (true, k)) = off - integral_field_realization_norm_of_coords (a x) + integral_field_realization_norm_of_coords (ad x) by omega)) k
  · rintro rfl
    omega

omit [Val] in
lemma sum_add_div_range {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  induction q with
  | zero => exact sum_eq_zero fun g hg => by simpa using Or.inr (mem_range.1 hg)
  | succ q ih =>
    have h1 := sum_range_succ (fun g => (q + g) / N) N
    have h2 := sum_range_succ' (fun g => (q + g) / N) N
    simp only [Nat.add_div_right _ hN, add_zero, ih] at h1 h2
    have : ∀ g, q + 1 + g = q + (g + 1) := fun g => by omega
    simp only [this]; omega

omit [Val] in
lemma sum_min_shift_div_pow {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : modular_matrix_space T, min n ((q + integral_field_realization_norm_of_coords g) / 2 ^ T) = q := by
  have h : ∀ g : modular_matrix_space T, min n ((q + integral_field_realization_norm_of_coords g) / 2 ^ T) = (q + integral_field_realization_norm_of_coords g) / 2 ^ T := fun g => by
    refine min_eq_right (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_))
    have := binary_encoding_lt_two_pow g
    rw [Nat.succ_mul]; omega
  simp only [h]
  refine Eq.trans ?_ (sum_add_div_range (Nat.two_pow_pos T) q)
  rw [← Fin.sum_univ_eq_sum_range fun g => (q + g) / 2 ^ T]
  exact Fintype.sum_equiv (finFunctionFinEquiv (m := 2)) _ _ fun _ => rfl

lemma exists_indexed_valuation_function [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, depends_on_one_coordinate (a · i))
    (hd : ∀ i, depends_on_one_coordinate (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData, has_prescribed_valuation_exponents (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, integral_field_realization_norm_of_coords (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, e⟩ := exists_shifted_weight_function ha hd n hoff
  refine ⟨_, exists_nonzero_twisted_power_sum.loc hf, fun x S h1 h2 h3 h4 => ?_⟩
  rw [prod_congr rfl fun g _ => e (x g) (h2 g ▸ h3), prod_pow_eq_pow_sum]
  simp only [h1, h2]
  rw [sum_min_shift_div_pow (by omega)]

end
end Ari_102.PolynomialEliminationData.prime_transform_condition
