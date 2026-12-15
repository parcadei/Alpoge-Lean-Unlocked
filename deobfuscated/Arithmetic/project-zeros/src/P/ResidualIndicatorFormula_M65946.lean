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

private lemma depends_on_one_coordinate_inl {ι B : Type} {f : (ι → F) → F} (h : depends_on_one_coordinate f) : depends_on_one_coordinate fun y : ι ⊕ B → F => f fun j => y (.inl j) := by
  obtain ⟨i, φ, hφ⟩ := h
  exact ⟨.inl i, φ, fun y => hφ _⟩

private lemma depends_on_one_coordinate_eval {ι : Type} (i : ι) : depends_on_one_coordinate fun x : ι → F => x i := ⟨i, id, fun _ => rfl⟩

lemma restricted_matrix_valuation {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → modular_matrix_space l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → modular_matrix_space l} {u : (ι → F) → modular_matrix_space l × Q → F} {v : (ι → F) → K → F},
      (∀ i, depends_on_one_coordinate (s · i)) → (∀ p, depends_on_one_coordinate (u · p)) → (∀ k, depends_on_one_coordinate (v · k)) →
      joint_weight_filtration (129 * #L * card (modular_matrix_space l × Q) + card K) fun x =>
        algebraic_independent_of_adjoin_eq_top (∀ k, v x k = u x ((r k).1 + restrict_modular_matrix L (s x), (r k).2)) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v hs hu wed_100
    refine (joint_weight_filtration_forall fun k => joint_weight_filtration_ternary (wed_100 k) (hu (r k)) (wed_100 k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [restrict_modular_matrix]
  | @insert i L hi ih =>
    intro ι s u v hs hu wed_100
    have exists_integral_matrix_of_real_roots : joint_weight_filtration (card (modular_matrix_space l × Q) * 128) fun y : ι ⊕ (modular_matrix_space l × Q) → F =>
        algebraic_independent_of_adjoin_eq_top (∀ p : modular_matrix_space l × Q, y (.inr p) = if s (fun j => y (.inl j)) i = 1
          then u (fun j => y (.inl j)) (p.1 + Pi.single i 1, p.2) else u (fun j => y (.inl j)) p) :=
      joint_weight_filtration_forall fun p => joint_filtration_four_inputs (depends_on_one_coordinate_eval (Sum.inr p : ι ⊕ (modular_matrix_space l × Q))) (depends_on_one_coordinate_inl (hs i)) (depends_on_one_coordinate_inl (hu p)) (depends_on_one_coordinate_inl (hu _))
        fun a b c e => a = if b = 1 then e else c
    have h := joint_weight_filtration_and exists_integral_matrix_of_real_roots (ih (ι := ι ⊕ (modular_matrix_space l × Q)) (s := fun y => s fun j => y (.inl j))
      (u := fun y p => y (.inr p)) (v := fun y => v fun j => y (.inl j)) (fun j => depends_on_one_coordinate_inl (hs j))
      (fun p => depends_on_one_coordinate_eval (Sum.inr p : ι ⊕ (modular_matrix_space l × Q))) (fun k => depends_on_one_coordinate_inl (wed_100 k)))
    refine growth_le_of_power_bound (joint_weight_of_graph (q := fun x => ∀ k, v x k = u x ((r k).1 + restrict_modular_matrix (insert i L) (s x), (r k).2)) h
      (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x b => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hsum : restrict_modular_matrix (insert i L) (s x) = restrict_modular_matrix L (s x) + Pi.single i (s x i) := by
        rw [restrict_modular_matrix, restrict_modular_matrix, Finset.sum_insert hi, add_comm]
      constructor
      · rintro ⟨h1, h2⟩
        have hb : b = fun p => u x (p.1 + Pi.single i (s x i), p.2) := by
          funext p
          rcases eq_zero_or_one_2 (s x i) with h | h <;> simp [h, h1 p]
        refine ⟨hb, fun k => ?_⟩
        rw [h2 k, hb, hsum]
        simp only [add_assoc]
      · rintro ⟨rfl, h⟩
        refine ⟨fun p => ?_, fun k => ?_⟩
        · rcases eq_zero_or_one_2 (s x i) with h | h <;> simp [h]
        · rw [h k, hsum]
          simp only [add_assoc]
    · rw [Finset.card_insert_of_notMem hi]
      apply le_of_eq
      ring

lemma coordinate_dependence_composition {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → modular_matrix_space l × Q) {s : (ι → F) → modular_matrix_space l}
    {u : (ι → F) → modular_matrix_space l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, depends_on_one_coordinate (s · i)) (hu : ∀ p, depends_on_one_coordinate (u · p))
    (wed_100 : ∀ k, depends_on_one_coordinate (v · k)) :
    joint_weight_filtration (129 * l * card (modular_matrix_space l × Q) + card K) fun x => algebraic_independent_of_adjoin_eq_top (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa [restrict_modular_matrix, Finset.univ_sum_single] using restricted_matrix_valuation r Finset.univ hs hu wed_100

lemma matrix_transform_exponents {l T : ℕ} (τ : modular_matrix_space l → modular_matrix_space T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → modular_matrix_space l × Q) :
    has_prescribed_valuation_exponents (card (modular_matrix_space l × Q) + ((129 * l * card (modular_matrix_space l × Q) + card (modular_matrix_space l × Q)) +
      (129 * l * card (modular_matrix_space l × Q) + card K))) fun z : modular_matrix_space T → Fin l ⊕ modular_matrix_space l × Q ⊕ K → F =>
      algebraic_independent_of_adjoin_eq_top (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  classical
  have h1 := coordinate_dependence_composition (ι := modular_matrix_space T × ((Fin l ⊕ modular_matrix_space l × Q ⊕ K) ⊕ modular_matrix_space l × Q)) (K := modular_matrix_space l × Q) id
    (s := fun x i => x (0, .inl (.inl i))) (u := fun x p => x (0, .inl (.inr (.inl p))))
    (v := fun x p => x (0, .inr p)) (fun _ => depends_on_one_coordinate_eval _) (fun _ => depends_on_one_coordinate_eval _) (fun _ => depends_on_one_coordinate_eval _)
  have h2 := coordinate_dependence_composition (ι := modular_matrix_space T × ((Fin l ⊕ modular_matrix_space l × Q ⊕ K) ⊕ modular_matrix_space l × Q)) r
    (s := fun x i => x (0, .inl (.inl i))) (u := fun x p => x (τ p.1, .inr p))
    (v := fun x k => x (0, .inl (.inr (.inr k)))) (fun _ => depends_on_one_coordinate_eval _) (fun _ => depends_on_one_coordinate_eval _) (fun _ => depends_on_one_coordinate_eval _)
  refine prescribed_exponents_mono_congr (prescribed_exponents_sum (B := modular_matrix_space l × Q) (prescribed_exponents_of_prefix_permutation (T := T) (joint_weight_filtration_and h1 h2))) le_rfl fun z => ?_
  simp only [← residual_independence_product_formula]
  symm
  refine h_arg_4220.sum_indicator_unique (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun b => ?_
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr, id]
  constructor
  · intro H
    have hb : b = fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2))) :=
      funext fun g => funext fun p => (H g).1 p
    refine ⟨hb, fun g k d hd => ?_⟩
    subst hd
    rw [(H g).2 k, hb]
  · rintro ⟨rfl, H⟩
    exact fun g => ⟨fun p => rfl, fun k => H g k _ rfl⟩

theorem residual_indicator_formula {T' l T : ℕ} (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T) (Q : Type) [Fintype Q] (S : modular_matrix_space l → Prop) :
    differential_height_functional_condition (1000 * (l + 1) * 2 ^ l * card Q) T fun x : modular_matrix_space T → modular_matrix_space l × Q ⊕ Q × {j // S j} → F =>
      algebraic_independent_of_adjoin_eq_top (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  classical
  have two : ∀ a : modular_matrix_space l, a + a = 0 := fun a => funext fun i => by
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize a i = x
    revert x
    decide
  have hε : ∀ g' (a d : modular_matrix_space l), ε (g', a) + ε (0, d) = ε (g', a + d) := fun g' a d => by
    rw [← map_add, Prod.mk_add_mk, add_zero]
  have hl : l ≤ T := by
    have h := Fintype.card_congr ε.toEquiv
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add] at h
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  have h := matrix_transform_exponents (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)
  refine ⟨Fin l, inferInstance, _, fun _ g i => (ε.symm g).2 i, by simpa using hl, prescribed_exponents_mono_congr h ?_ fun _ => rfl, ?_⟩
  · have hK : card (Q × {j // S j}) ≤ 2 ^ l * card Q := by
      rw [Fintype.card_prod, mul_comm]
      exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (by simp))
    have hB : card (modular_matrix_space l × Q) = 2 ^ l * card Q := by simp
    rw [hB]
    calc _ ≤ 1000 * (l + 1) * (2 ^ l * card Q) := by nlinarith [Nat.zero_le (l * (2 ^ l * card Q))]
      _ = _ := by ring
  · intro _ x
    show algebraic_independent_of_adjoin_eq_top _ = algebraic_independent_of_adjoin_eq_top _
    congr 1
    apply propext
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro H g' a q j
      have := H (ε (g', a)) (q, j) (j.1 + a) (by simp)
      rw [hε, add_comm a, add_assoc, two, add_zero] at this
      simpa [add_comm j.1 a, add_assoc, two] using this
    · intro H g k d hd
      obtain ⟨⟨g', a⟩, rfl⟩ := ε.surjective g
      obtain ⟨q, j⟩ := k
      simp only [AddEquiv.symm_apply_apply] at hd
      subst hd
      rw [hε, add_comm _ a, ← add_assoc, two, zero_add]
      simpa [add_comm j.1 a, add_assoc, two] using H g' a q j

end
end Ari_102.PolynomialEliminationData
