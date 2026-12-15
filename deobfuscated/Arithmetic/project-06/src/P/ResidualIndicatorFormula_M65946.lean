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
attribute [local instance] Val.aeval_zero_of_universal_vanishing

def restrict_modular_matrix {l : ℕ} (L : Finset (Fin l)) (s : modular_matrix_space l) : modular_matrix_space l := ∑ i ∈ L, Pi.single i (s i)

lemma restrict_univ_eq_self_1 {l : ℕ} (s : modular_matrix_space l) : restrict_modular_matrix univ s = s := univ_sum_single s

lemma restricted_matrix_valuation {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → modular_matrix_space l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → modular_matrix_space l} {u : (ι → F) → modular_matrix_space l × Q → F} {v : (ι → F) → K → F},
      (∀ i, depends_on_one_coordinate (s · i)) → (∀ p, depends_on_one_coordinate (u · p)) → (∀ k, depends_on_one_coordinate (v · k)) →
      joint_weight_filtration (129 * #L * card (modular_matrix_space l × Q) + card K) fun x =>
        algebraic_independent_of_adjoin_eq_top (∀ k, v x k = u x ((r k).1 + restrict_modular_matrix L (s x), (r k).2)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v _ hu wed_100
    refine (joint_weight_filtration_forall fun k => joint_weight_filtration_ternary (wed_100 k) (hu (r k)) (wed_100 k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [restrict_modular_matrix]
  | insert i L hi ih =>
    intro ι s u v hs hu wed_100
    have linear_functional_bound_of_thresholds : joint_weight_filtration (card (modular_matrix_space l × Q) * 128) fun x : ι ⊕ modular_matrix_space l × Q → F => algebraic_independent_of_adjoin_eq_top (∀ p : modular_matrix_space l × Q, x (.inr p) =
        u (fun j => x (.inl j)) (p.1 + Pi.single i (s (fun j => x (.inl j)) i), p.2)) := by
      refine joint_weight_filtration_congr (joint_weight_filtration_forall fun p : modular_matrix_space l × Q => joint_filtration_four_inputs (.exists_complex_lattice_realization (.inr p)) ((hs i).exists_polynomial_lift_with_support .inl) ((hu p).exists_polynomial_lift_with_support .inl)
        ((hu (p.1 + Pi.single i 1, p.2)).exists_polynomial_lift_with_support .inl) fun w c a b => w = if c = 1 then b else a) fun x => ?_
      rcases eq_zero_or_one_2 (s (fun j => x (.inl j)) i) with c | c <;> simp [c]
    have com_108 := ih (ι := ι ⊕ modular_matrix_space l × Q) (u := fun x p => x (.inr p)) (fun i => (hs i).exists_polynomial_lift_with_support .inl) (fun _ => .exists_complex_lattice_realization _)
      fun k => (wed_100 k).exists_polynomial_lift_with_support .inl
    refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and linear_functional_bound_of_thresholds com_108) (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x w => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff (f := w)]
      refine and_congr_right fun e => ?_
      simp only [e, restrict_modular_matrix, sum_insert hi, add_comm (Pi.single i (s x i) : modular_matrix_space l), add_assoc]
    · rw [card_insert_of_notMem hi]
      exact le_of_eq (by ring)

lemma coordinate_dependence_composition {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → modular_matrix_space l × Q) {s : (ι → F) → modular_matrix_space l}
    {u : (ι → F) → modular_matrix_space l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, depends_on_one_coordinate (s · i)) (hu : ∀ p, depends_on_one_coordinate (u · p))
    (wed_100 : ∀ k, depends_on_one_coordinate (v · k)) :
    joint_weight_filtration (129 * l * card (modular_matrix_space l × Q) + card K) fun x => algebraic_independent_of_adjoin_eq_top (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa only [restrict_univ_eq_self_1, card_univ, Fintype.card_fin] using restricted_matrix_valuation r univ hs hu wed_100

lemma matrix_transform_exponents {l T : ℕ} (τ : modular_matrix_space l → modular_matrix_space T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → modular_matrix_space l × Q) :
    has_prescribed_valuation_exponents (card (modular_matrix_space l × Q) + ((129 * l * card (modular_matrix_space l × Q) + card (modular_matrix_space l × Q)) +
      (129 * l * card (modular_matrix_space l × Q) + card K))) fun z : modular_matrix_space T → Fin l ⊕ modular_matrix_space l × Q ⊕ K → F =>
      algebraic_independent_of_adjoin_eq_top (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  have h_loc_3564 := coordinate_dependence_composition (ι := modular_matrix_space T × ((Fin l ⊕ modular_matrix_space l × Q ⊕ K) ⊕ modular_matrix_space l × Q)) id
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (0, .inl (.inr (.inl p))))
    (v := fun w p => w (0, .inr p)) (fun _ => .exists_complex_lattice_realization _) (fun _ => .exists_complex_lattice_realization _) fun _ => .exists_complex_lattice_realization _
  have h_loc_14913 := coordinate_dependence_composition (ι := modular_matrix_space T × ((Fin l ⊕ modular_matrix_space l × Q ⊕ K) ⊕ modular_matrix_space l × Q)) r
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (τ p.1, .inr p))
    (v := fun w k => w (0, .inl (.inr (.inr k)))) (fun _ => .exists_complex_lattice_realization _) (fun _ => .exists_complex_lattice_realization _) fun _ => .exists_complex_lattice_realization _
  refine prescribed_exponents_mono_congr (prescribed_exponents_sum (prescribed_exponents_of_prefix_permutation (joint_weight_filtration_and h_loc_3564 h_loc_14913))) le_rfl fun z => ?_
  simp only [prod_indicator_eq_indicator_forall, add_zero, Sum.elim_inl, Sum.elim_inr, id, forall_and, forall_eq]
  refine (PolynomialEliminationData.h_arg_4220.sum_indicator_unique (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun y => ?_).symm
  rw [funext_iff]
  simp only [funext_iff]
  exact and_congr_right fun e => by simp only [e]

theorem residual_indicator_formula {T' l T : ℕ} (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) (Q : Type) [Fintype Q] (S : modular_matrix_space l → Prop) :
    differential_height_functional_condition (1000 * (l + 1) * 2 ^ l * card Q) T fun x : modular_matrix_space T → modular_matrix_space l × Q ⊕ Q × {j // S j} → F =>
      algebraic_independent_of_adjoin_eq_top (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  have hl : l ≤ T := by
    have h : 2 ^ (T' + l) = 2 ^ T := by simpa [pow_add] using Fintype.card_congr ε.toEquiv
    have := Nat.pow_right_injective le_rfl h
    omega
  have hK : card (Q × {j // S j}) ≤ card (modular_matrix_space l × Q) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
    exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
  refine ⟨Fin l, inferInstance, _, fun _ g => (ε.symm g).2, by simpa using hl,
    prescribed_exponents_mono_congr (matrix_transform_exponents (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)) ?_ fun _ => rfl,
    fun _ x => indicator_congr ?_⟩
  · rw [mul_assoc (1000 * (l + 1)), show 2 ^ l * card Q = card (modular_matrix_space l × Q) by simp]
    nlinarith [Nat.zero_le (l * card (modular_matrix_space l × Q))]
  have two : ∀ a b : modular_matrix_space l, a + (b + a) = b := fun a b => funext fun i => by
    have : ∀ c e : F, c + (e + c) = e := by decide
    exact this _ _
  have neg_eq_of_pairing_le_neg_two : ∀ a b : modular_matrix_space l, b + a + b = a := fun a b => by rw [add_comm, add_comm b a, two]
  rw [ε.surjective.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, forall_eq, Prod.forall, ← map_add, AddEquiv.symm_apply_apply,
    Prod.mk_add_mk, add_zero, two, neg_eq_of_pairing_le_neg_two, Subtype.forall]

end
end Ari_102.PolynomialEliminationData
