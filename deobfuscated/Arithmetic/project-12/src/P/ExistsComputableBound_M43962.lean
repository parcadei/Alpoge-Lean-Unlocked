module

public import P.LatticeSpanningWitness_M26311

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

variable {J P P' C Kv h_arg_10907 I : Type} [Fintype J] {s b T : ℕ}

section
variable {O G : Type} {Ψ : O → Option (G × P)} (ρ : P ↪ P')

def rename (Ψ : O → Option (G × P)) (o : O) : Option (G × P') := (Ψ o).map (Prod.map id ρ)

lemma rename_eq_some_iff {o : O} {g : G} {p' : P'} : rename ρ Ψ o = some (g, p') ↔ ∃ p, Ψ o = some (g, p) ∧ ρ p = p' := by
  unfold rename
  rcases Ψ o with _ | ⟨g', p⟩
  · simp
  · simp only [Option.map_some, Prod.map, id, Option.some.injEq, Prod.mk.injEq]; grind

lemma admissible_partial_map.rename (h : admissible_partial_map Ψ) : admissible_partial_map (rename ρ Ψ) := by
  rintro a b ⟨g, p⟩ e e'
  obtain ⟨p, e1, rfl⟩ := (rename_eq_some_iff ρ).1 e
  obtain ⟨p', e2, spe_100⟩ := (rename_eq_some_iff ρ).1 e'
  exact h _ _ _ e1 (ρ.injective spe_100 ▸ e2)

variable [Fintype O] (v : O → F) (g : G)
lemma eval_rename_image (p : P) : aeval_preserves_congruence (rename ρ Ψ) v (g, ρ p) = aeval_preserves_congruence Ψ v (g, p) := congruence_eval_eq_of_lookup fun _ => by simp [rename_eq_some_iff]
lemma eval_rename_outside_range {p' : P'} (h : ¬ ∃ p, ρ p = p') : aeval_preserves_congruence (rename ρ Ψ) v (g, p') = 0 :=
  eval_eq_zero_of_not_hit fun _ e => h (((rename_eq_some_iff ρ).1 e).imp fun _ => And.right)
end

lemma is_admissible_selector.rename [Fintype P'] [Fintype C] [Fintype Kv] {Num_100 : (modular_matrix_space T × J → C → F) → Prop}
    {Ψ : (modular_matrix_space T × J → C → F) → modular_matrix_space T × J → Option (modular_matrix_space T × P)} (h : is_admissible_selector Kv s Num_100 Ψ) (ρ : P ↪ P') :
    is_admissible_selector Kv (s + card P' * (card C + card Kv)) Num_100 fun c => rename ρ (Ψ c) := by
  have h1 := prescribed_exponents_comp_coordinatewise (f := fun (y : (J ⊕ P') × (C ⊕ Kv) → F) (i : (J ⊕ P) × (C ⊕ Kv)) => y (i.1.map id ρ, i.2))
    h fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  have h2 := exists_nonzero_twisted_power_sum.loc (T := T) (joint_weight_filtration_forall fun i : P' × (C ⊕ Kv) => joint_weight_filtration_ternary (ι := (J ⊕ P') × (C ⊕ Kv))
    (depends_on_one_coordinate.exists_complex_lattice_realization (.inr i.1, i.2)) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr i.1, i.2)) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr i.1, i.2))
    fun u _ _ => (¬ ∃ p, ρ p = i.1) → u = 0)
  refine prescribed_exponents_mono_congr (real_matrix_map_mul h1 h2) (by simp) fun x => ?_
  simp only [prod_indicator_eq_indicator_forall, indicator_mul_indicator, Sum.map_inl, Sum.map_inr, id, and_assoc, Prod.forall]
  refine indicator_congr (and_congr_right' ⟨fun H => ⟨fun g p r => (H ..).trans (eval_rename_image ..), fun g p r n =>
    (H ..).trans (eval_rename_outside_range ρ _ _ n)⟩, fun H g p r => ?_⟩)
  by_cases n : ∃ p₀, ρ p₀ = p
  · obtain ⟨p, rfl⟩ := n
    exact (H.1 ..).trans (eval_rename_image ..).symm
  · exact (H.2 g p r n).trans (eval_rename_outside_range ρ _ _ n).symm

lemma is_admissible_selector.admissible_selector_bound [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {Num_100 : (modular_matrix_space T × J → Option (Fin b) → F) → Prop}
    {Ψ : (modular_matrix_space T × J → Option (Fin b) → F) → modular_matrix_space T × J → Option (modular_matrix_space T × P)} (h : is_admissible_selector Kv s Num_100 Ψ)
    (ε : h_arg_10907 ↪ I × Kv) : has_prescribed_valuation_exponents (card P * (b + 1) + card I * s) fun x : modular_matrix_space T → J × Fin b ⊕ (J ⊕ P) × h_arg_10907 → F =>
      algebraic_independent_of_adjoin_eq_top (Num_100 (fun o => arithmeticAction_1 fun t => x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        aeval_preserves_congruence (Ψ fun o => arithmeticAction_1 fun t => x o.1 (.inl (o.2, t))) (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  have h1 := fun i : I => prescribed_exponents_comp_coordinatewise (f := fun (y : (J × Fin b ⊕ (J ⊕ P) × h_arg_10907) ⊕ P × Option (Fin b) → F)
    (j : (J ⊕ P) × (Option (Fin b) ⊕ Kv)) => j.2.elim
      (fun t => j.1.elim (fun a => arithmeticAction_1 (fun t => y (.inl (.inl (a, t)))) t) fun p => y (.inr (p, t)))
      fun v => Function.extend ε (fun v' => y (.inl (.inr (j.1, v')))) 0 (i, v)) h (by
      rintro ⟨j, t | v⟩
      · rcases j with a | p
        exacts [t.rec (depends_on_one_coordinate.const 1) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _, depends_on_one_coordinate.exists_complex_lattice_realization _]
      · exact depends_on_one_coordinate_extend ε (fun v' => Sum.inl (Sum.inr (j, v'))) (i, v))
  refine prescribed_exponents_mono_congr (sum_elim_evaluation (joint_indicator_bound h1) (fun x g j => aeval_preserves_congruence (Ψ fun o => arithmeticAction_1 fun t => x o.1 (.inl (o.2, t)))
    (fun o => arithmeticAction_1 (fun t => x o.1 (.inl (o.2, t))) j.2) (g, j.1)) fun x u => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := Option (Fin b))]
  constructor
  · intro H
    have H₀ := H (Classical.arbitrary I)
    refine ⟨funext₂ fun g j => (H₀.2 g j.1).1 j.2, H₀.1, fun g p v => ?_⟩
    have := ((H (ε v).1).2 g p).2 (ε v).2
    simpa only [Prod.mk.eta, ε.injective.extend_apply] using this
  · rintro ⟨rfl, h1, h2⟩ i
    refine ⟨h1, fun g p => ⟨fun _ => rfl, fun v => ?_⟩⟩
    by_cases n : ∃ v', ε v' = (i, v)
    · obtain ⟨v', e⟩ := n
      simp only [← e, ε.injective.extend_apply, h2]
    · simp [Function.extend_apply' _ _ _ n, fiber_sum_eq_sum_indicator]

lemma exists_dyadic_embedding {J' : Type} [Fintype J'] {R : ℕ} (h : 3 * card J' ≤ R) :
    ∃ ρ : LatticeSpanningWitness J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (α := (J' ⊕ J') ⊕ J') (β := Fin R) (by simp; omega)
  refine ⟨(((Equiv.sumAssoc ..).sumCongr (.refl _)).trans (Equiv.sumAssoc ..)).toEmbedding.trans
    ((Function.Embedding.refl J).sumMap r), ?_⟩
  rintro (((p | p) | p) | p) s <;> simp

theorem exists_bounded_encoding {c₁ : ℕ} (hM : arithmetic_action_joint_weight_bound c₁) : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (modular_matrix_space T × Fin B × Fin π → Fin b → F) → modular_matrix_space T × Fin B × Fin π → modular_matrix_space T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | integral_field_realization_norm_of_coords (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, integral_field_realization_norm_of_coords (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → integral_field_realization_norm_of_coords (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv],
        ∃ Θ : (modular_matrix_space T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → DifferentialHeightData,
        has_prescribed_valuation_exponents (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : modular_matrix_space T × Fin B × Fin π | integral_field_realization_norm_of_coords (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : modular_matrix_space T × Fin B × Fin π, integral_field_realization_norm_of_coords (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = algebraic_independent_of_adjoin_eq_top (∀ g p v, x g (.inr (.inr p, v)) = exists_full_root_presentation (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c, h⟩ := prime_power_modulus_comparison hM
  refine ⟨3 * c + 6, fun T B π q b R hq hB hb hT h1 h2 hR hR' => ?_⟩
  obtain ⟨J', _, Num_100, Ψ, a1, a2, a3⟩ := h T B π q b hq hB hb hT h1 h2
  obtain ⟨ρ, hρ⟩ := exists_dyadic_embedding (J := Fin B × Fin π) (J' := J') (R := R) (Nat.le_of_mul_le_mul_left (c := q)
    (by nlinarith [Nat.zero_le ((Nat.log 2 q + 1) * B * (B * π))]) hq)
  let ψ := fun (k : modular_matrix_space T × Fin B × Fin π → Fin b → F) o =>
    (rename ρ (Ψ fun o => arithmeticAction_1 (k o)) o).getD (o.1, .inl o.2)
  have hψ : ∀ k : modular_matrix_space T × Fin B × Fin π → Fin b → F, (∀ o, Ψ (fun o => arithmeticAction_1 (k o)) o ≠ none) → ∀ o p,
      ψ k o = p ↔ rename ρ (Ψ fun o => arithmeticAction_1 (k o)) o = some p := fun k hk o p => by
    obtain ⟨p', e⟩ := Option.ne_none_iff_exists'.1 (hk o)
    simp [ψ, rename, e]
  refine ⟨ψ, fun k shifted_commutator_sandwich_eq_zero mul_106 => ?_, fun Kv _ => ?_⟩
  · obtain ⟨-, i, t, key⟩ := a2 k shifted_commutator_sandwich_eq_zero mul_106
    refine ⟨fun o o' e => i.rename ρ _ _ _ ((hψ k t _ _).1 e) ((hψ k t _ _).1 rfl), fun o g p e => ?_⟩
    obtain ⟨p', e1, e2⟩ := (rename_eq_some_iff ρ).1 ((hψ k t _ _).1 e)
    exact key o g p (hρ _ _ e2 ▸ e1)
  have wei_121 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  generalize (T + 1) ^ 4 = w at a3 wei_121 ⊢
  have hN : 0 < B * π := lt_of_lt_of_le (by positivity) h1
  have : Nonempty (Fin B × Fin π) := Fintype.card_pos_iff.1 (by simpa using hN)
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin (card Kv / w + 1) × Fin w) (by
    simpa [mul_comm] using (Nat.lt_mul_div_succ (card Kv) (show 0 < w by omega)).le)
  refine ⟨_, exists_nonzero_twisted_power_sum.mono ((a3.rename ρ).admissible_selector_bound ε) ?_, fun x shifted_commutator_sandwich_eq_zero mul_106 => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    have evr_100 : (card Kv / w + 1) * w ≤ card Kv + w := by
      rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    have blm_100 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
    generalize card Kv / w + 1 = n at evr_100 ⊢
    generalize B * π = N, q ^ 2 = Q, card Kv = v at evr_100 blm_100 hR' ⊢
    calc (N + R) * (b + 1) + n * (c * Q * N * w + (N + R) * (b + 1 + w))
        ≤ Q * (2 * N) * (v + w) + n * (c * Q * N * w + Q * (2 * N) * (2 * w)) := by
          have : N + R ≤ Q * (2 * N) := le_trans (by omega) (Nat.le_mul_of_pos_left _ blm_100)
          gcongr ?_ * ?_ + n * (_ + ?_ * ?_) <;> omega
      _ = Q * (2 * N) * (v + w) + (c + 4) * Q * N * (n * w) := by ring
      _ ≤ Q * (2 * N) * (v + w) + (c + 4) * Q * N * (v + w) := by gcongr
      _ = (c + 6) * Q * N * (v + w) := by ring
      _ ≤ _ := by gcongr; omega
  · obtain ⟨g, -, t, -⟩ := a2 (fun o t => x o.1 (.inl (o.2, t))) shifted_commutator_sandwich_eq_zero mul_106
    simp only [g, true_and, aeval_preserves_congruence, exists_full_root_presentation, hψ _ t]

end
end Ari_102.PolynomialEliminationData.Place_1
