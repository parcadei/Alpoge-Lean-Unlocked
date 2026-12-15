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

lemma coordinate_generator_add_self (i : ℕ) : exists_adjoin_coeffs_of_valuation_cover T i + exists_adjoin_coeffs_of_valuation_cover T i = 0 := by
  funext j
  exact CharTwo.add_self_eq_zero _

def iterated_translate_sum (c : modular_matrix_space T → ℕ) : ℕ → modular_matrix_space T → ℕ
  | 0, g => c g
  | i + 1, g => iterated_translate_sum c i g + iterated_translate_sum c i (g + exists_adjoin_coeffs_of_valuation_cover T i)

variable {c : modular_matrix_space T → ℕ} {m : ℕ}

lemma iterated_translate_sum_le (h : ∀ g, c g ≤ m) : ∀ i g, iterated_translate_sum c i g ≤ 2 ^ i * m
  | 0, g => by simpa [iterated_translate_sum] using h g
  | i + 1, g => by
    rw [iterated_translate_sum, pow_succ, mul_right_comm, mul_two]
    exact add_le_add (iterated_translate_sum_le h i g) (iterated_translate_sum_le h i _)

lemma iterated_translate_sum_shift : ∀ i, ∑ g, iterated_translate_sum c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [iterated_translate_sum]
  | i + 1 => by
    simp only [iterated_translate_sum, sum_add_distrib]
    rw [Fintype.sum_equiv (Equiv.addRight (exists_adjoin_coeffs_of_valuation_cover T i)) (fun x => iterated_translate_sum c i (x + exists_adjoin_coeffs_of_valuation_cover T i)) (iterated_translate_sum c i)
      fun _ => rfl, iterated_translate_sum_shift i]
    ring

lemma iterated_translate_sum_invariant : ∀ i j, j < i → ∀ g, iterated_translate_sum c i (g + exists_adjoin_coeffs_of_valuation_cover T j) = iterated_translate_sum c i g
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, j, h, g => by
    rcases (Nat.lt_succ_iff.1 h).eq_or_lt with rfl | h
    · rw [iterated_translate_sum, iterated_translate_sum, add_assoc, coordinate_generator_add_self, add_zero, add_comm]
    · rw [iterated_translate_sum, iterated_translate_sum, iterated_translate_sum_invariant i j h, add_right_comm, iterated_translate_sum_invariant i j h]

lemma invariant_function_eq_constant (h : ∀ j < T, ∀ g, c (g + exists_adjoin_coeffs_of_valuation_cover T j) = c g) (g) : c g = c 0 := by
  have hu (i : Fin T) : Pi.single i 1 = exists_adjoin_coeffs_of_valuation_cover T i := by
    funext j
    simp [exists_adjoin_coeffs_of_valuation_cover, Pi.single_apply, Fin.ext_iff, eq_comm]
  have := @exists_preimage_of_mem_field_range Val.aeval_zero_of_universal_vanishing T (fun g => algebraic_independent_of_adjoin_eq_top (c g = c 0)) (fun g i => by
    simp only [hu, h i i.2]) g
  simpa [algebraic_independent_of_adjoin_eq_top] using this

lemma iterated_translate_sum_eq_sum (g) : iterated_translate_sum c T g = ∑ g, c g := by
  have hc := invariant_function_eq_constant (c := iterated_translate_sum c T) (fun j hj g => iterated_translate_sum_invariant T j hj g)
  have := iterated_translate_sum_shift (c := c) T
  simp only [hc, sum_const, card_univ, smul_eq_mul] at this
  rw [hc]
  simpa [modular_matrix_space] using this

lemma translate_recursion_succ (r : modular_matrix_space T → Fin (T + 1) → ℕ) : (∀ g i, r g i = iterated_translate_sum c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + exists_adjoin_coeffs_of_valuation_cover T i) i.castSucc := by
  refine ⟨fun h g => ⟨by simp [h, iterated_translate_sum], fun i => by simp [h, iterated_translate_sum]⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => simpa [iterated_translate_sum] using (h g).1
  | succ i ih => rw [(h g).2 i, ih, ih]; simp [iterated_translate_sum]

variable [Val] {ι J : Type} [Fintype J]

lemma coordinate_weight_threshold_bound {a : (ι → F) → J → F} (ha : ∀ j, depends_on_one_coordinate (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (blo_104 : card J ≤ 2 ^ T) : has_prescribed_valuation_exponents (100 * (card J + (T + 1) ^ 2)) fun x : modular_matrix_space T → ι → F =>
      algebraic_independent_of_adjoin_eq_top (∑ g, wt (a (x g)) ≤ σ) := by
  set w := 2 * T + 1 with hw
  let B := Fin (T + 1) × Fin w
  let R (y : modular_matrix_space T × (ι ⊕ B) → F) (h : modular_matrix_space T) (i : Fin (T + 1)) : Fin w → F := fun k => y (h, .inr (i, k))
  have : Nonempty (modular_matrix_space T × (ι ⊕ B)) := ⟨(0, .inr (0, 0))⟩
  have hR (h i) : ∀ k, depends_on_one_coordinate fun y : modular_matrix_space T × (ι ⊕ B) → F => R y h i k := fun k => ⟨(h, .inr (i, k)), id, fun _ => rfl⟩
  have hK (v : F) : depends_on_one_coordinate fun _ : modular_matrix_space T × (ι ⊕ B) → F => v := ⟨(0, .inr (0, 0)), fun _ => v, fun _ => rfl⟩
  have ha' (j) : depends_on_one_coordinate fun y : modular_matrix_space T × (ι ⊕ B) → F => a (fun i => y (0, .inl i)) j := by
    obtain ⟨i, φ, e⟩ := ha j
    exact ⟨(0, .inl i), φ, fun y => e _⟩
  have h1 := count_1 (a := fun y : modular_matrix_space T × (ι ⊕ B) → F => a (fun i => y (0, .inl i))) ha' (hR 0 0)
  have h2 := joint_weight_filtration_forall (p := fun (i : Fin T) (y : modular_matrix_space T × (ι ⊕ B) → F) =>
      integral_field_realization_norm_of_coords (R y 0 i.succ) = integral_field_realization_norm_of_coords (R y 0 i.castSucc) + integral_field_realization_norm_of_coords (R y (exists_adjoin_coeffs_of_valuation_cover T i) i.castSucc) + (0 : F).val)
    fun i => joint_weight_coordinate_test w (hR 0 i.castSucc) (hR (exists_adjoin_coeffs_of_valuation_cover T i) i.castSucc) (hR 0 i.succ) (hK 0)
  have h3 := h_arg_4220.carry_predicate_weight_bound w (a := fun y => R y 0 (Fin.last T)) (b := fun _ => valuation_nat_cast_eq_one_of_ne_zero w σ)
    (hR 0 (Fin.last T)) (fun i => hK (valuation_nat_cast_eq_one_of_ne_zero w σ i)) (hK 1) (hK 1)
  have hS := prescribed_exponents_sum (B := B) (prescribed_exponents_of_prefix_permutation (T := T) (joint_weight_filtration_and h1 (joint_weight_filtration_and h2 h3)))
  refine prescribed_exponents_mono_congr hS ?_ fun x => ?_
  · simp only [B, Fintype.card_prod, Fintype.card_fin, w]
    nlinarith
  · simp only [prod_indicator_eq_indicator_forall, R, Sum.elim_inr, Sum.elim_inl, add_zero, ZMod.val_zero, true_iff, and_true,
      decode_encode_of_lt_two_pow hσ]
    set c : modular_matrix_space T → ℕ := fun g => wt (a (x g)) with hc
    have hf (i : Fin (T + 1)) (g) : iterated_translate_sum c i g < 2 ^ w := by
      refine (iterated_translate_sum_le (m := card J) (fun g => finsupp_weight_bound _) i g).trans_lt ?_
      calc 2 ^ (i : ℕ) * card J ≤ 2 ^ T * 2 ^ T :=
            Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 i.2)) blo_104
        _ < 2 ^ w := by rw [← pow_add, hw]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
    symm
    refine h_arg_4220.sum_indicator_unique (fun g (p : B) => valuation_nat_cast_eq_one_of_ne_zero w (iterated_translate_sum c p.1 g) p.2) fun b => ⟨fun H => ?_, ?_⟩
    · have hr := (translate_recursion_succ (c := c) fun g i => integral_field_realization_norm_of_coords fun k => b g (i, k)).2
        fun g => ⟨(H g).1, fun i => (H g).2.1 i⟩
      refine ⟨funext fun g => funext fun p => congrFun (tuple_eq_of_code (hr g p.1)) p.2, ?_⟩
      have := (H 0).2.2
      rw [hr, Fin.val_last, iterated_translate_sum_eq_sum] at this
      exact le_iff_lt_or_eq.2 this
    · rintro ⟨rfl, hs⟩ g
      have hr (g) (i : Fin (T + 1)) : integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w (iterated_translate_sum c i g)) = iterated_translate_sum c i g := decode_encode_of_lt_two_pow (hf i g)
      have e := (translate_recursion_succ _).1 hr g
      have hl : integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w (iterated_translate_sum c T g)) ≤ σ := (hr g (Fin.last T)).trans_le (by rw [Fin.val_last, iterated_translate_sum_eq_sum]; exact hs)
      exact ⟨e.1, e.2, Nat.lt_or_eq_of_le hl⟩

lemma ultrascale_sqrt_bound {a : (ι → F) → J → F} (ha : ∀ j, depends_on_one_coordinate (a · j)) (σ : ℕ) (blo_104 : card J ≤ 2 ^ T) :
    has_prescribed_valuation_exponents (100 * (card J + (T + 1) ^ 2)) fun x : modular_matrix_space T → ι → F => algebraic_independent_of_adjoin_eq_top (∑ g, wt (a (x g)) ≤ σ) := by
  by_cases hσ : σ < 2 ^ (2 * T + 1)
  · exact coordinate_weight_threshold_bound ha hσ blo_104
  refine prescribed_exponents_mono_congr (prescribed_exponents_of_prefix_permutation (T := T) (joint_weight_filtration_one (ι := modular_matrix_space T × ι) (s := 100 * (card J + (T + 1) ^ 2))))
    le_rfl fun x => ?_
  rw [prod_const_one, indicator_eq_one_of_true]
  calc ∑ g, wt (a (x g)) ≤ ∑ _g : modular_matrix_space T, card J := sum_le_sum fun g _ => finsupp_weight_bound _
    _ = 2 ^ T * card J := by simp [modular_matrix_space]
    _ ≤ 2 ^ T * 2 ^ T := Nat.mul_le_mul_left _ blo_104
    _ ≤ σ := by rw [← pow_add]; exact (Nat.pow_le_pow_right two_pos (by omega)).trans (not_lt.1 hσ)

end Pol_100
end
end Ari_102.PolynomialEliminationData
