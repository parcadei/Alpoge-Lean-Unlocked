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

lemma fiber_sum_le_total_add_error (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨fun p => finProdFinEquiv (e p.1, Fintype.equivFin C p.2), fun p q h => by
    simpa [Prod.ext_iff] using Fin.ext h, fun v M a b c => ?_⟩
  rw [Fintype.sum_prod_type_right, ← smul_eq_mul, ← smul_eq_mul, ← card_univ, ← sum_const, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun c' _ => ?_
  rw [← e.symm.sum_comp, ← e.symm.sum_comp fun a => v (a, c')]
  have b := fun i j (h : i < j) => b (e.symm i, c) (e.symm j, c') (by
    have := Nat.mul_le_mul_left (card C) h
    have := (Fintype.equivFin C c).2
    simp [Nat.mul_succ] at *; omega)
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    linarith [sum_le_sum fun (i : Fin n) (_ : i ∈ univ) => b i.castSucc i.succ i.castSucc_lt_succ,
      a (e.symm (.last n), c), (v (e.symm 0, c')).zero_le]

lemma Mie_100.exists_ordering_permutation {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] {h τ : ℕ}
    (eventually_residue_span_bound : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q → integral_field_realization_norm_of_coords (fun b => x (σ x p, eventually_residue_span_bound b)) ≤ integral_field_realization_norm_of_coords fun b => x (σ x q, eventually_residue_span_bound b)) ∧
    Mie_100 (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2)) fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  obtain ⟨L, r, h1, h2, h3⟩ := exists_coordinatewise_representation (τ := τ) eventually_residue_span_bound (show n + 1 ≤ _ by omega)
  let ρ : Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ → (I × Kv ⊕ I × Kv) ⊕ Fin (n + 1) × Fin τ :=
    Sum.map (fun p => cond p.1 (.inr (o p.2.1, p.2.2)) (.inl (o p.2.1, p.2.2))) id
  let σ := fun x : I × Kv → F => o.toEquiv.permCongr (Tuple.sort fun q => integral_field_realization_norm_of_coords fun b => x (o q, eventually_residue_span_bound b))
  refine ⟨σ, fun x p q l => Tuple.monotone_sort (fun q => integral_field_realization_norm_of_coords fun b => x (o q, eventually_residue_span_bound b)) (o.symm.strictMono l).le, ?_⟩
  have hp := joint_weight_bound (J := Bool × Fin (n + 1)) (PrimeAdicLiftingHypotheses := Fin τ) (Kv := Kv) (N := 2 * card I) (k := τ)
    (b := card Kv + 3 * τ + h + 4) (by simp [e]) hn (by simp; omega)
  refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_sum ((joint_weight_filtration_reindex h2 ρ).mul (hp.comp fun i => (h1 i).exists_polynomial_lift_with_support ρ))) ?_) fun z => ?_
  · have := Nat.le_mul_of_pos_right (card I * (card Kv + 3 * τ + h + 4)) (pow_pos τ.succ_pos 2)
    simp only [Fintype.card_prod, Fintype.card_fin, e] at this ⊢
    nlinarith [Nat.zero_le (n * card Kv), Nat.zero_le (n * τ), Nat.zero_le (n * h)]
  refine (indicator_congr ?_).trans ((h3 fun y => z (cond y.1 (.inr (o y.2.1, y.2.2)) (.inl (o y.2.1, y.2.2)))).trans
    (sum_congr rfl fun a _ => ?_))
  · rw [funext_iff, Prod.forall]
    exact o.surjective.forall.trans (by simp [σ])
  · congr <;> ext (_ | _) <;> rfl

lemma Mie_100.finite_embedding_card_bound {A C I admissible_parameter_pair EvenHeightInequalities : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype admissible_parameter_pair] [Fintype EvenHeightInequalities] {N q τ : ℕ}
    (ope_100 : A × C ≃ I) (ac : EvenHeightInequalities ↪ admissible_parameter_pair) (h1 : card I * card admissible_parameter_pair ≤ N) (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × admissible_parameter_pair → F) → Equiv.Perm I, (∀ (x : I × admissible_parameter_pair → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (ope_100 (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card EvenHeightInequalities) ∧
      Mie_100 (N * q ^ 20) fun x (p : I × admissible_parameter_pair) => x (σ x p.1, p.2) := by
  rcases isEmpty_or_nonempty (I × admissible_parameter_pair) with hE | hE
  · refine ⟨fun _ => 1, fun x c => ?_, joint_weight_filtration_congr joint_weight_filtration_one fun x => indicator_eq_one_of_true (Subsingleton.elim ..)⟩
    rw [sum_eq_zero fun a _ => by
      rw [wt, card_eq_zero, filter_eq_empty_iff]; exact fun s => hE.elim (ope_100 (a, c), ac s)]
    simp
  have : Nonempty I := hE.map Prod.fst
  have : Nonempty admissible_parameter_pair := hE.map Prod.snd
  have hI : card I ≤ N := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans h1
  have hS := Fintype.card_le_of_embedding ac
  have hR : card admissible_parameter_pair ≤ N := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h1
  have hIS : card I * card EvenHeightInequalities ≤ N := (Nat.mul_le_mul_left _ hS).trans h1
  have hpos : 0 < card I := Fintype.card_pos
  obtain ⟨f, f1, f2⟩ := fiber_sum_le_total_add_error A C
  obtain ⟨σ, s1, s2⟩ := @Mie_100.exists_ordering_permutation I (admissible_parameter_pair ⊕ Fin τ) _ (.lift' _ (f1.comp ope_100.symm.injective)) _ _ _ τ τ .inr (by omega)
  have kronecker_mul_vec_apply_1 : ∀ a : EvenHeightInequalities → F, integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero τ (wt a)) = wt a := fun a => decode_encode_of_lt_two_pow ((card_le_univ _).trans_lt (by omega))
  let pow_100 := fun (x : I × admissible_parameter_pair → F) (p : I × (admissible_parameter_pair ⊕ Fin τ)) =>
    Sum.elim (fun k => x (p.1, k)) (valuation_nat_cast_eq_one_of_ne_zero τ (wt fun s => x (p.1, ac s))) p.2
  have hτ : 1 ≤ τ := Nat.pos_of_ne_zero fun o => by rw [o] at h2; omega
  have g1 : Mie_100 (card I * (card admissible_parameter_pair + 300 * (card EvenHeightInequalities + 1) * (τ + 1))) pow_100 := by
    refine joint_weight_filtration_congr (joint_weight_filtration_forall fun p : I => joint_weight_filtration_and
      (joint_weight_eq_indicator (fun k => .exists_complex_lattice_realization (.inr (p, .inl k))) fun k => .exists_complex_lattice_realization (.inl (p, k)))
      (residual_independence_bound (a := fun (x : _ ⊕ _ → F) s => generic_point_degree_comparison τ fun _ : Fin 1 => x (.inl (p, ac s)))
        (fun _ => depends_on_one_coordinate_comparison fun _ => .exists_complex_lattice_realization _) fun t => .exists_complex_lattice_realization (.inr (p, .inr t)))) fun x => indicator_congr ?_
    have : ∀ a : EvenHeightInequalities → F, ∑ s, integral_field_realization_norm_of_coords (generic_point_degree_comparison τ fun _ : Fin 1 => a s) = wt a := fun a => by
      rw [wt, card_filter]
      exact sum_congr rfl fun s _ => by rw [coordinate_norm_invariant hτ]; rcases eq_zero_or_one_2 (a s) with e | e <;> rw [e] <;> rfl
    simp only [this, funext_iff, Prod.forall, Sum.forall, pow_100, Sum.elim_inl, Sum.elim_inr]
    exact forall_congr' fun p => and_congr_right fun _ =>
      ⟨fun h => (congrArg integral_field_realization_norm_of_coords (funext h)).trans (kronecker_mul_vec_apply_1 _), fun h => congrFun (tuple_eq_of_code h)⟩
  refine ⟨fun x => σ (pow_100 x), fun x c => ?_, ((g1.comp s2).comp (Mie_100.lie_100 fun p : I × admissible_parameter_pair =>
    Mie_100.lie_101 (fun _ : Unit => (p.1, .inl p.2)) fun x => x ())).le ?_ fun _ => rfl⟩
  · refine (f2 (fun p => wt fun s => x (σ (pow_100 x) (ope_100 p), ac s)) _ (fun p => card_le_univ _)
      (fun p q o => ?_) c).trans_eq ?_
    · rw [← kronecker_mul_vec_apply_1, ← kronecker_mul_vec_apply_1 fun s => x (σ _ (ope_100 q), ac s)]
      exact s1 (pow_100 x) (ope_100 p) (ope_100 q) (by change f (ope_100.symm (ope_100 p)) < f (ope_100.symm (ope_100 q)); simpa using o)
    · exact congrArg (· + _) ((ope_100.trans (σ _)).sum_comp fun p => wt fun s => x (p, ac s))
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have a1 : card I * (card admissible_parameter_pair + τ) ≤ N * q := by nlinarith [Nat.mul_le_mul hI (show τ + 1 ≤ q by omega)]
  have a2 : card I * (card admissible_parameter_pair + 300 * (card EvenHeightInequalities + 1) * (τ + 1)) ≤ N * q ^ 2 := by
    have : (601 * (τ + 1)) ≤ q ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left N this, Nat.mul_le_mul_right τ hIS, Nat.mul_le_mul_right τ hI]
  have a3 : card I * (card admissible_parameter_pair + τ + 3 * τ + τ + 4) ≤ N * q := by
    nlinarith [Nat.mul_le_mul hI (show 5 * τ + 5 ≤ q by omega)]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  calc _ ≤ N * q + (N * q + (N * q ^ 2 + 3000 * (N * q * q ^ 2)) + N * (16 * 2 ^ 1)) := by gcongr; omega
    _ ≤ _ := by have : N * q ≤ N * q ^ 1 := by simp
                nb

end
end Ari_102.PolynomialEliminationData
