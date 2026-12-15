module

public import P.ResidueBasisLiftsOfInjectiveMatrix_M79427
import P.ExistsCombinedThetaData_M77173

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

private lemma weighted_exp_sum_bound {m M : ℕ} (u w : Fin m → ℕ) (hu : ∀ i, u i ≤ M)
    (h : ∀ i j : Fin m, i.val < j.val → u i ≤ w j) : ∑ i, u i ≤ ∑ i, w i + M := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := w)]
    have := Finset.sum_le_sum (s := univ) fun (i : Fin m) _ => h i.castSucc i.succ (by simp)
    linarith [hu (Fin.last m)]

lemma fiber_sum_le_total_add_error (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  let e := Fintype.equivFin A
  refine ⟨fun p => (finProdFinEquiv (e p.1, Fintype.equivFin C p.2) : ℕ), Fin.val_injective.comp
    (finProdFinEquiv.injective.comp (e.injective.prodMap (Fintype.equivFin C).injective)),
    fun v M hM wed_100 c => ?_⟩
  have key : ∀ c', ∑ a, v (a, c) ≤ ∑ a, v (a, c') + M := fun c' => by
    rw [← e.symm.sum_comp, ← e.symm.sum_comp]
    refine weighted_exp_sum_bound _ _ (fun _ => hM _) fun i j hij => wed_100 _ _ ?_
    show _ + card C * (e (e.symm i)).val < _ + card C * (e (e.symm j)).val
    simp only [Equiv.apply_symm_apply]
    nlinarith [(Fintype.equivFin C c).2,
      Nat.mul_le_mul_left (card C) (show i.val + 1 ≤ j.val by omega)]
  simpa [sum_add_distrib, Fintype.sum_prod_type_right] using
    sum_le_sum fun c' (_ : c' ∈ univ) => key c'

lemma Mie_100.exists_ordering_permutation {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    {h τ : ℕ} (eventually_residue_span_bound : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q →
      integral_field_realization_norm_of_coords (fun b => x (σ x p, eventually_residue_span_bound b)) ≤ integral_field_realization_norm_of_coords fun b => x (σ x q, eventually_residue_span_bound b)) ∧
    Mie_100 (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2))
      fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, hn1⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I hn1
  let key : (I × Kv → F) → Fin (n + 1) → ℕ := fun x q => integral_field_realization_norm_of_coords fun b => x (o q, eventually_residue_span_bound b)
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort (key x)), fun x p q hpq =>
    Tuple.monotone_sort (key x) (o.symm.lt_iff_lt.2 hpq).le, ?_⟩
  obtain ⟨L, r, hr, hL, hS⟩ := exists_coordinatewise_representation (τ := τ) eventually_residue_span_bound (n := n) (by omega)
  have hN : joint_weight_filtration _ (differential_height_data (n := n + 1) eventually_residue_span_bound) := joint_weight_filtration_congr (joint_weight_sum (hL.mul ((joint_weight_bound (N := 2 * card I)
    (b := card Kv + 3 * τ + 4) (by simp [hn1]) hn (by simp only [Fintype.card_fin]; omega)).comp
      hr))) hS
  let rr : Bool × Fin (n + 1) × Kv → (I × Kv) ⊕ (I × Kv) := fun j =>
    bif j.1 then .inr (o j.2.1, j.2.2) else .inl (o j.2.1, j.2.2)
  refine (joint_weight_filtration_reindex hN rr).mono ?_ fun x => indicator_congr ?_
  · simp only [Fintype.card_prod, Fintype.card_fin, hn1, Nat.succ_eq_add_one]
    have key : 6 * τ + 5 * h + 3 + 2004 * (card Kv + 3 * τ + 4) ≤
      3000 * (card Kv + 3 * τ + h + 4) := by omega
    nlinarith [Nat.mul_le_mul_left (n + 1) (Nat.mul_le_mul_right ((τ + 1) ^ 2) key),
      Nat.mul_le_mul_left ((n + 1) * (6 * τ + 5 * h + 3)) (Nat.one_le_pow 2 (τ + 1) (by omega))]
  · simp only [funext_iff, Prod.forall, rr, cond_true, cond_false]
    exact ⟨fun h a b => by simpa [Equiv.permCongr_apply, key] using h (o.symm a) b,
      fun h p i => by simpa [Equiv.permCongr_apply, key] using h (o p) i⟩

lemma Mie_100.finite_embedding_card_bound {A C I admissible_parameter_pair EvenHeightInequalities : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype admissible_parameter_pair]
    [Fintype EvenHeightInequalities] {N q τ : ℕ} (ope_100 : A × C ≃ I) (ac : EvenHeightInequalities ↪ admissible_parameter_pair) (h1 : card I * card admissible_parameter_pair ≤ N)
    (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × admissible_parameter_pair → F) → Equiv.Perm I, (∀ (x : I × admissible_parameter_pair → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (ope_100 (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card EvenHeightInequalities) ∧
      Mie_100 (N * q ^ 20) fun x (p : I × admissible_parameter_pair) => x (σ x p.1, p.2) := by
  by_cases hE : IsEmpty (I × admissible_parameter_pair)
  · refine ⟨fun _ => 1, fun x c => ?_, joint_weight_filtration_congr joint_weight_filtration_one fun _ => indicator_eq_one_of_true (Subsingleton.elim _ _)⟩
    rcases isEmpty_or_nonempty A with hA | ⟨⟨a⟩⟩
    · simp
    · haveI : IsEmpty EvenHeightInequalities := ⟨fun s => hE.false (ope_100 (a, c), ac s)⟩
      simp [wt]
  obtain ⟨⟨i0, tendsto_inv_pow_at_top_zero⟩⟩ := not_isEmpty_iff.1 hE
  haveI : Nonempty I := ⟨i0⟩
  haveI : Nonempty admissible_parameter_pair := ⟨tendsto_inv_pow_at_top_zero⟩
  have hI := Fintype.card_pos (α := I)
  have hR := Fintype.card_pos (α := admissible_parameter_pair)
  have h_loc_7240 : card EvenHeightInequalities ≤ card admissible_parameter_pair := Fintype.card_le_of_embedding ac
  have hIR := Nat.le_mul_of_pos_left (card admissible_parameter_pair) hI
  have hRI := Nat.le_mul_of_pos_right (card I) hR
  have hτ : 1 ≤ τ := Nat.one_le_iff_ne_zero.2 fun h => by rw [h, pow_zero] at h2; omega
  have hw : ∀ (x : I × admissible_parameter_pair → F) p, wt (fun s => x (p, ac s)) < 2 ^ τ := fun x p =>
    ((card_filter_le _ _).trans_eq card_univ).trans_lt (by omega)
  have wed_100 : ∀ b : EvenHeightInequalities → F, ∑ s, integral_field_realization_norm_of_coords (generic_point_degree_comparison τ fun _ : Fin 1 => b s) = wt b := fun b => by
    rw [wt, card_filter]
    refine sum_congr rfl fun s _ => ?_
    rw [coordinate_norm_invariant hτ, binary_encoding_eq_sum, Fin.sum_univ_one]
    generalize b s = f; revert f; decide
  let g1 : (I × admissible_parameter_pair → F) → I × (admissible_parameter_pair ⊕ Fin τ) → F := fun x p =>
    p.2.elim (fun r => x (p.1, r)) fun t => valuation_nat_cast_eq_one_of_ne_zero τ (wt fun s => x (p.1, ac s)) t
  have hg1 : Mie_100 (card I * (card admissible_parameter_pair + 300 * (card EvenHeightInequalities + 1) * (τ + 1))) g1 :=
    (joint_weight_filtration_forall fun p : I => joint_weight_filtration_and (joint_weight_eq_indicator (f := fun y r => y (.inr (p, .inl r)))
      (g := fun y r => y (.inl (p, r))) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
      (residual_independence_bound (J := EvenHeightInequalities) (w := τ) (a := fun y s => generic_point_degree_comparison τ fun _ : Fin 1 => y (.inl (p, ac s)))
        (o := fun y t => y (.inr (p, .inr t))) (fun _ t => depends_on_one_coordinate_comparison (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) t)
        fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)).mono le_rfl fun y => indicator_congr <| by
      rw [funext_iff, Prod.forall]
      refine forall_congr' fun p => ?_
      rw [Sum.forall]
      exact and_congr funext_iff ⟨fun h => funext_iff.1 (tuple_eq_of_code (h.trans (wed_100 _))), fun h => by
        rw [show (fun t => y (.inr (p, .inr t))) = valuation_nat_cast_eq_one_of_ne_zero τ (wt fun s => y (.inl (p, ac s))) from
          funext h, decode_encode_of_lt_two_pow (hw (fun i => y (.inl i)) p), wed_100]⟩
  obtain ⟨f, finj, hf⟩ := fiber_sum_le_total_add_error A C
  letI : LinearOrder I := LinearOrder.lift' (fun i => f (ope_100.symm i)) (finj.comp ope_100.symm.injective)
  obtain ⟨σ', hσ1, h2'⟩ := Mie_100.exists_ordering_permutation (I := I) (Kv := admissible_parameter_pair ⊕ Fin τ) (h := τ) (τ := τ) Sum.inr (by omega)
  refine ⟨fun x => σ' (g1 x), fun x c => ?_, ((hg1.comp h2').comp (Mie_100.lie_100 fun k =>
    Mie_100.lie_101 (fun _ : Unit => (k.1, Sum.inl k.2)) fun y => y ())).le ?_ fun x => rfl⟩
  · have := hf (fun p => wt fun s => x (σ' (g1 x) (ope_100 p), ac s)) (card EvenHeightInequalities)
      (fun p => (card_filter_le _ _).trans_eq card_univ) (fun p q hpq => by
        have := hσ1 (g1 x) (ope_100 p) (ope_100 q) (by
          show f (ope_100.symm (ope_100 p)) < f (ope_100.symm (ope_100 q)); simpa using hpq)
        change integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero τ (wt fun s => x (σ' (g1 x) (ope_100 p), ac s))) ≤
          integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero τ (wt fun s => x (σ' (g1 x) (ope_100 q), ac s))) at this
        rwa [decode_encode_of_lt_two_pow (hw _ _), decode_encode_of_lt_two_pow (hw _ _)] at this) c
    rw [← (ope_100.trans (σ' (g1 x))).sum_comp fun i => wt fun s => x (i, ac s)]
    exact this
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have tangent_size_one_of_height_axioms : τ + 1 ≤ q := by omega
    have hq4 : 10000 ≤ q := by omega
    have h_loc_7742 := Nat.mul_le_mul_right τ hR
    have e1 : card admissible_parameter_pair + τ ≤ card admissible_parameter_pair * (τ + 1) := by nlinarith
    have e2 : card admissible_parameter_pair + 300 * (card EvenHeightInequalities + 1) * (τ + 1) ≤ card admissible_parameter_pair * (601 * (τ + 1)) := by
      nlinarith [Nat.mul_le_mul_right (τ + 1) (show card EvenHeightInequalities + 1 ≤ 2 * card admissible_parameter_pair by omega)]
    have spe_100 : card admissible_parameter_pair + τ + 3 * τ + τ + 4 ≤ card admissible_parameter_pair * (5 * (τ + 1)) := by nlinarith
    have hT : τ + 1 ≤ (τ + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hq3 := Nat.mul_le_mul (Nat.pow_le_pow_left hq4 2) (Nat.pow_le_pow_left tangent_size_one_of_height_axioms 3)
    have exists_mvpolynomial_of_bivariate : 603 * (τ + 1) + 15000 * (τ + 1) ^ 3 + 32 ≤ q ^ 5 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (card I) e1, Nat.mul_le_mul_left (card I) e2,
      Nat.mul_le_mul_right ((τ + 1) ^ 2) (Nat.mul_le_mul_left (card I) spe_100), Nat.mul_le_mul h1 exists_mvpolynomial_of_bivariate,
      Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by omega : q > 0) (by norm_num : 5 ≤ 20))]

end
end Ari_102.PolynomialEliminationData
