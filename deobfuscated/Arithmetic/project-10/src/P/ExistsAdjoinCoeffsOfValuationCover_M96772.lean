module

public import P.Count_M59936

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
namespace Pol_100
variable {T : ℕ}

def exists_adjoin_coeffs_of_valuation_cover (T i : ℕ) : modular_matrix_space T := fun j => if j.1 = i then 1 else 0

lemma coordinate_generator_add_self (i : ℕ) : exists_adjoin_coeffs_of_valuation_cover T i + exists_adjoin_coeffs_of_valuation_cover T i = 0 := funext fun _ => CharTwo.add_self_eq_zero _

def iterated_translate_sum (c : modular_matrix_space T → ℕ) : ℕ → modular_matrix_space T → ℕ
  | 0, g => c g
  | i + 1, g => iterated_translate_sum c i g + iterated_translate_sum c i (g + exists_adjoin_coeffs_of_valuation_cover T i)

variable {c : modular_matrix_space T → ℕ} {m : ℕ}

lemma iterated_translate_sum_le (h : ∀ g, c g ≤ m) : ∀ i g, iterated_translate_sum c i g ≤ 2 ^ i * m
  | 0, g => by simpa [iterated_translate_sum] using h g
  | i + 1, g => by
    have h1 := iterated_translate_sum_le h i g
    have h2 := iterated_translate_sum_le h i (g + exists_adjoin_coeffs_of_valuation_cover T i)
    rw [iterated_translate_sum, pow_succ, mul_right_comm]; omega

lemma iterated_translate_sum_shift : ∀ i, ∑ g, iterated_translate_sum c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [iterated_translate_sum]
  | i + 1 => by
    have : ∑ g, iterated_translate_sum c i (g + exists_adjoin_coeffs_of_valuation_cover T i) = ∑ g, iterated_translate_sum c i g :=
      Equiv.sum_comp (Equiv.addRight (exists_adjoin_coeffs_of_valuation_cover T i)) (iterated_translate_sum c i)
    simp only [iterated_translate_sum, sum_add_distrib, this, iterated_translate_sum_shift i]; ring

lemma iterated_translate_sum_invariant : ∀ i j, j < i → ∀ g, iterated_translate_sum c i (g + exists_adjoin_coeffs_of_valuation_cover T j) = iterated_translate_sum c i g
  | i + 1, j, h, g => by
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | l
    · rw [iterated_translate_sum, iterated_translate_sum, add_assoc, coordinate_generator_add_self, add_zero, add_comm]
    · rw [iterated_translate_sum, iterated_translate_sum, add_right_comm, iterated_translate_sum_invariant i j l, iterated_translate_sum_invariant i j l]

lemma invariant_function_eq_constant (h : ∀ j < T, ∀ g, c (g + exists_adjoin_coeffs_of_valuation_cover T j) = c g) (g) : c g = c 0 := by
  have : ∀ S : Finset (Fin T), c (∑ i ∈ S, Pi.single i (g i)) = c 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : (Pi.single a 1 : modular_matrix_space T) = exists_adjoin_coeffs_of_valuation_cover T a := funext fun j => by simp [exists_adjoin_coeffs_of_valuation_cover, Pi.single_apply, Fin.ext_iff]
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with k | k <;> simp [k, e, h a a.2]
  simpa [univ_sum_single] using this univ

lemma iterated_translate_sum_eq_sum (g) : iterated_translate_sum c T g = ∑ g, c g := by
  have k := invariant_function_eq_constant (iterated_translate_sum_invariant (c := c) T)
  have := iterated_translate_sum_shift (c := c) T
  simp only [k, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at this
  rw [k]; exact Nat.eq_of_mul_eq_mul_left (by positivity) this

lemma translate_recursion_succ (r : modular_matrix_space T → Fin (T + 1) → ℕ) : (∀ g i, r g i = iterated_translate_sum c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + exists_adjoin_coeffs_of_valuation_cover T i) i.castSucc := by
  refine ⟨fun h g => ⟨h g 0, fun i => by rw [h, h, h]; rfl⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => exact (h g).1
  | succ i ih => rw [(h g).2, ih, ih]; rfl

variable [Val] {ι J : Type} [Fintype J]

lemma coordinate_weight_threshold_bound {a : (ι → F) → J → F} (ha : ∀ j, depends_on_one_coordinate (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (blo_104 : card J ≤ 2 ^ T) : has_prescribed_valuation_exponents (100 * (card J + (T + 1) ^ 2)) fun x : modular_matrix_space T → ι → F =>
      algebraic_independent_of_adjoin_eq_top (∑ g, wt (a (x g)) ≤ σ) := by
  let B := Fin (T + 1) × Fin (2 * T + 1)
  have v : ∀ g i k, depends_on_one_coordinate fun x : modular_matrix_space T × (ι ⊕ B) → F => x (g, .inr (i, k)) := fun _ _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  have : Nonempty (modular_matrix_space T × (ι ⊕ B)) := ⟨0, .inr (0, 0)⟩
  refine prescribed_exponents_mono_congr (prescribed_exponents_sum (prescribed_exponents_of_prefix_permutation (joint_weight_filtration_and (joint_weight_filtration_and (count_1 (fun j => (ha j).exists_polynomial_lift_with_support fun i => (0, .inl i)) (v 0 0))
    (joint_weight_filtration_forall fun i : Fin T => joint_weight_coordinate_test _ (v 0 i.castSucc) (v (exists_adjoin_coeffs_of_valuation_cover T i) i.castSucc) (v 0 i.succ) (depends_on_one_coordinate.const 0)))
    (h_arg_4220.carry_predicate_weight_bound _ (v 0 (.last T)) (fun k => depends_on_one_coordinate.const (valuation_nat_cast_eq_one_of_ne_zero (2 * T + 1) σ k)) (depends_on_one_coordinate.const 1) (depends_on_one_coordinate.const 1)))))
    (by simp [B]; nlinarith [Nat.zero_le (T ^ 2)]) fun x => ?_
  have hlt : ∀ (i : Fin (T + 1)) g, iterated_translate_sum (fun g => wt (a (x g))) i g < 2 ^ (2 * T + 1) := fun i g =>
    calc _ ≤ 2 ^ i.1 * 2 ^ T := iterated_translate_sum_le (fun g => (finsupp_weight_bound _).trans blo_104) i g
      _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  simp only [prod_indicator_eq_indicator_forall, add_zero, Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, and_true, true_iff, decode_encode_of_lt_two_pow hσ,
    ← le_iff_lt_or_eq]
  refine (h_arg_4220.sum_indicator_unique (fun g p => valuation_nat_cast_eq_one_of_ne_zero _ (iterated_translate_sum (fun g => wt (a (x g))) p.1 g) p.2) fun b => ?_).symm
  rw [forall_and, ← translate_recursion_succ (c := fun g => wt (a (x g))) fun g i => integral_field_realization_norm_of_coords fun k => b g (i, k)]
  refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (tuple_eq_of_code (h g p.1)) p.2, ?_⟩).trans
    (and_congr_right ?_)
  · rintro rfl g i
    exact decode_encode_of_lt_two_pow (hlt i g)
  · rintro rfl
    simp only [decode_encode_of_lt_two_pow (hlt _ _)]
    simp only [Fin.val_last, iterated_translate_sum_eq_sum, forall_const]

lemma ultrascale_sqrt_bound {a : (ι → F) → J → F} (ha : ∀ j, depends_on_one_coordinate (a · j)) (σ : ℕ) (blo_104 : card J ≤ 2 ^ T) :
    has_prescribed_valuation_exponents (100 * (card J + (T + 1) ^ 2)) fun x : modular_matrix_space T → ι → F => algebraic_independent_of_adjoin_eq_top (∑ g, wt (a (x g)) ≤ σ) := by
  rcases lt_or_ge σ (2 ^ (2 * T + 1)) with h | h
  · exact coordinate_weight_threshold_bound ha h blo_104
  refine prescribed_exponents_mono_congr (exists_nonzero_twisted_power_sum.loc joint_weight_filtration_one) le_rfl fun x => ?_
  rw [prod_const_one, indicator_eq_one_of_true]
  calc _ ≤ #univ * 2 ^ T := sum_le_card_nsmul _ _ _ fun g _ => (finsupp_weight_bound _).trans blo_104
    _ ≤ 2 ^ (2 * T + 1) := by simp [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ σ := h

end Pol_100
end
end Ari_102.PolynomialEliminationData
