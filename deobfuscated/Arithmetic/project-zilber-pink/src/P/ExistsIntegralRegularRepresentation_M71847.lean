module

public import P.RealMatrixMapMul_M73922
public import Q.ExistsUniformBoundOfSmallSqIntegral_M87013

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι K : Type} [Fintype K] {n : ℕ}

def kronecker_mul_vec_apply_1 (u : Fin n ⊕ K → F) : ℕ := integral_field_realization_norm_of_coords fun i => u (.inl i)
def exists_integral_regular_representation (s : Prop) (u v : Fin n ⊕ K → F) := if s ↔ kronecker_mul_vec_apply_1 u < kronecker_mul_vec_apply_1 v then u else v
def smooth_transition_chain_rule (u : Fin n ⊕ K → F) := toLex (kronecker_mul_vec_apply_1 u, Fintype.equivFin _ u)
lemma transition_eq_iff {u v : Fin n ⊕ K → F} : smooth_transition_chain_rule u = smooth_transition_chain_rule v ↔ u = v := by
  simp +contextual [smooth_transition_chain_rule]

private lemma first_lex_coordinate (u : Fin n ⊕ K → F) : (ofLex (smooth_transition_chain_rule u)).1 = kronecker_mul_vec_apply_1 u := rfl

private lemma forall_fin_append_iff {T σ : ℕ} (c : modular_matrix_space (T + σ) → Prop) :
    (∀ p, c p) ↔ ∀ g q, c (Fin.append g q) :=
  ⟨fun h _ _ => h _, fun h p => Fin.append_castAdd_natAdd (f := p) ▸ h _ _⟩

lemma transition_chain_rule_zero_case {u} (l : modular_matrix_space u × Fin u) (it : modular_matrix_space u → Fin n ⊕ K → F)
    (h : ∀ p, kronecker_mul_vec_apply_1 (it p) = kronecker_mul_vec_apply_1 (it (p + l.1)) → it p = it (p + l.1)) :
    ordered_pivot_value l (fun p => smooth_transition_chain_rule (it p)) = fun p => smooth_transition_chain_rule (exists_integral_regular_representation (p l.2 = 0) (it p) (it (p + l.1))) := by
  funext p
  simp only [ordered_pivot_value, exists_integral_regular_representation]
  rcases lt_trichotomy (kronecker_mul_vec_apply_1 (it p)) (kronecker_mul_vec_apply_1 (it (p + l.1))) with e | e | e
  · have : smooth_transition_chain_rule (it p) ≤ smooth_transition_chain_rule (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl e)
    by_cases q : p l.2 = 0 <;> simp [q, e, min_eq_left this, max_eq_right this]
  · rw [h p e]; simp
  · have : smooth_transition_chain_rule (it (p + l.1)) ≤ smooth_transition_chain_rule (it p) := Prod.Lex.toLex_le_toLex.2 (.inl e)
    by_cases q : p l.2 = 0 <;> simp [q, e.not_gt, min_eq_right this, max_eq_left this]

lemma eq_indicator_iff_1 {a : F} {p : Prop} : a = algebraic_independent_of_adjoin_eq_top p ↔ (a = 1 ↔ p) := by
  unfold algebraic_independent_of_adjoin_eq_top; split_ifs with h <;> simp [h] <;> revert a <;> decide

lemma coordinate_indicator_bound {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : depends_on_one_coordinate b) (hu : ∀ k, depends_on_one_coordinate (u · k))
    (wed_100 : ∀ k, depends_on_one_coordinate (v · k)) (ho : ∀ k, depends_on_one_coordinate (o · k)) : joint_weight_filtration (13 * (n + card K + 1)) fun x =>
      algebraic_independent_of_adjoin_eq_top ((kronecker_mul_vec_apply_1 (u x) = kronecker_mul_vec_apply_1 (v x) → u x = v x) ∧ o x = exists_integral_regular_representation (b x = 0) (u x) (v x)) := by
  have L : ∀ {f : (ι → F) → Fin n ⊕ K → F}, (∀ k, depends_on_one_coordinate (f · k)) → ∀ k,
      depends_on_one_coordinate fun y : ι ⊕ Fin 4 → F => f (fun i => y (.inl i)) k := fun h k => (h k).exists_polynomial_lift_with_support _
  have W (j : Fin 4) : depends_on_one_coordinate fun y : ι ⊕ Fin 4 → F => y (.inr j) := depends_on_one_coordinate.exists_complex_lattice_realization _
  have c (i : Fin 4) (t : F) :=
    h_arg_4220.carry_predicate_weight_bound n (fun k => L hu (.inl k)) (fun k => L wed_100 (.inl k)) ((W 0).map fun _ => t) (W i)
  have hei_103 : (0 : F) ≠ 1 := by decide
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_filtration_and (joint_weight_filtration_and (joint_weight_filtration_and
    (c 0 0) (c 1 1))
    (joint_weight_filtration_ternary (W 2) (W 0) (W 1) fun r s t => (r = 1 ↔ s ≠ 1 ∧ t = 1)))
    (joint_weight_filtration_ternary (W 3) (hb.exists_polynomial_lift_with_support Sum.inl) (W 0) fun r s t => (r = 1 ↔ (s = 0 ↔ t = 1))))
    (joint_weight_filtration_forall fun k => joint_weight_filtration_and (joint_weight_filtration_and (joint_weight_filtration_ternary (W 2) (L hu k) (L wed_100 k) fun r s t => r = 1 → s = t)
      (joint_weight_filtration_ternary (W 3) (L ho k) (L hu k) fun r s t => r = 1 → s = t))
      (joint_weight_filtration_ternary (W 3) (L ho k) (L wed_100 k) fun r s t => r ≠ 1 → s = t)))
    (fun x => ![algebraic_independent_of_adjoin_eq_top (kronecker_mul_vec_apply_1 (u x) < kronecker_mul_vec_apply_1 (v x)), algebraic_independent_of_adjoin_eq_top (kronecker_mul_vec_apply_1 (u x) ≤ kronecker_mul_vec_apply_1 (v x)), algebraic_independent_of_adjoin_eq_top (kronecker_mul_vec_apply_1 (u x) = kronecker_mul_vec_apply_1 (v x)),
      algebraic_independent_of_adjoin_eq_top (b x = 0 ↔ kronecker_mul_vec_apply_1 (u x) < kronecker_mul_vec_apply_1 (v x))]) fun x w => ?_)
    (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  eta_reduce
  refine (and_congr_left' ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ?_, ?_⟩).trans (and_congr_right fun h => ?_)
  · rintro rfl; simp [algebraic_independent_of_adjoin_eq_top, kronecker_mul_vec_apply_1, hei_103]; grind
  · subst h
    by_cases hc : (b x = 0 ↔ kronecker_mul_vec_apply_1 (u x) < kronecker_mul_vec_apply_1 (v x)) <;> simp [algebraic_independent_of_adjoin_eq_top, hei_103, exists_integral_regular_representation, hc, funext_iff] <;> grind
  · funext j; fin_cases j <;> simp [eq_indicator_iff_1, kronecker_mul_vec_apply_1] <;> grind

lemma list_assignment_bound {T σ : ℕ} (ly : List (modular_matrix_space (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → modular_matrix_space σ → Fin n ⊕ K → F), (∀ q k, depends_on_one_coordinate (it · q k)) → ∃ Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData,
    has_prescribed_valuation_exponents (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = algebraic_independent_of_adjoin_eq_top (PermutedRelationCompatibility (fun a => (ofLex a).1) ly fun p =>
        smooth_transition_chain_rule (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  rcases isEmpty_or_nonempty (Fin n ⊕ K) with hK | hK
  · have hP (ly : List (modular_matrix_space (T + σ) × Fin (T + σ))) (f : modular_matrix_space (T + σ) → Fin n ⊕ K → F) :
        PermutedRelationCompatibility (fun a => (ofLex a).1) ly fun p => smooth_transition_chain_rule (f p) := by
      induction ly generalizing f with
      | nil => trivial
      | cons l separating_coordinates_smul ih => exact ⟨fun p _ => congrArg smooth_transition_chain_rule (Subsingleton.elim _ _), by
          convert ih f using 1; funext p; simp [ordered_pivot_value, Subsingleton.elim (f (p + l.1)) (f p)]⟩
    exact fun {_} _ _ _ => ⟨_, valuation_exponent_laws.loc joint_weight_filtration_one, fun x _ => by simp [hP, indicator_eq_one_of_true]⟩
  induction ly with
  | nil => exact fun {_} _ _ _ => ⟨_, valuation_exponent_laws.loc joint_weight_filtration_one, fun x _ => by simp [PermutedRelationCompatibility, indicator_eq_one_of_true]⟩
  | cons l separating_coordinates_smul ih =>
    intro ι ad it exists_strip_exp_power
    obtain ⟨Θ, hΘ, e⟩ := ih (ι := ι ⊕ modular_matrix_space σ × (Fin n ⊕ K)) (Sum.inl ∘ ad)
      (fun y q k => y (.inr (q, k))) fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _
    obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := l
    have : Nonempty (modular_matrix_space T × (ι ⊕ modular_matrix_space σ × (Fin n ⊕ K))) := ⟨(0, .inr (0, hK.some))⟩
    have hb (q : modular_matrix_space σ) : depends_on_one_coordinate fun y : modular_matrix_space T × (ι ⊕ modular_matrix_space σ × (Fin n ⊕ K)) → F =>
        Fin.append (fun i => y (0, .inl (ad i))) q exists_square_decomposition_of_quartic := by
      induction exists_square_decomposition_of_quartic using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [depends_on_one_coordinate.exists_complex_lattice_realization _, depends_on_one_coordinate.const _]
    set a : modular_matrix_space T := fun i => l1 (i.castAdd σ)
    set a' : modular_matrix_space σ := fun i => l1 (i.natAdd T)
    refine ⟨_, valuation_exponent_laws.mono (prescribed_exponents_sum (real_matrix_map_mul (prescribed_exponents_of_prefix_permutation (joint_weight_filtration_prod fun q => coordinate_indicator_bound (hb q)
      (fun k => (exists_strip_exp_power q k).exists_polynomial_lift_with_support fun i => (0, .inl i))
      (fun k => (exists_strip_exp_power (q + a') k).exists_polynomial_lift_with_support fun i => (a, .inl i))
      fun k => depends_on_one_coordinate.exists_complex_lattice_realization (0, .inr (q, k)))) hΘ)) ?_, fun x hx => ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, List.length_cons,
        show card (modular_matrix_space σ) = 2 ^ σ by simp]
      nlinarith [Nat.zero_le (2 ^ σ)]
    simp only [e, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hx, add_zero, implies_true,
      ← indicator_and_1, ← residual_independence_product_formula]
    refine h_arg_4220.sum_indicator_unique (fun g r => exists_integral_regular_representation (Fin.append g r.1 exists_square_decomposition_of_quartic = 0) (it (x g) r.1)
      (it (x (g + a)) (r.1 + a')) r.2) fun b => ?_
    have hl (g : modular_matrix_space T) (q : modular_matrix_space σ) : Fin.append g q + l1 = Fin.append (g + a) (q + a') := by
      ext i; induction i using Fin.addCases <;> simp [a, a']
    simp only [PermutedRelationCompatibility, first_lex_coordinate, transition_eq_iff, forall_fin_append_iff, hl, Fin.append_left, Fin.append_right,
      funext_iff, Prod.forall, forall_and]
    refine ⟨fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h3, h1, ?_⟩, fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h3⟩, ?_⟩⟩ <;>
      simp only [h3, Fin.append_castAdd_natAdd, transition_chain_rule_zero_case (l1, exists_square_decomposition_of_quartic)
        (fun p => it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))
        fun p h => funext (h1 _ _ h)] at h2 ⊢ <;> exact h2

theorem finite_configuration_condition_holds_1 : finite_configuration_condition_1 := by
  intro ι J PrimeAdicLiftingHypotheses Kv _ _ _ σ T ad tag val blo_104 ht wed_100
  rcases isEmpty_or_nonempty J with h_loc_16021 | h_loc_16021
  · exact ⟨_, valuation_exponent_laws.loc joint_weight_filtration_one, fun x _ => by simp [indicator_eq_one_of_true]⟩
  set τ := Nat.clog 2 (card J)
  have h2 : 2 ^ τ ≤ 2 * card J := by
    rcases Nat.lt_or_ge 1 (card J) with h | h
    · have h3 : 2 ^ τ.pred < card J := Nat.pow_pred_clog_lt_self one_lt_two h
      have h4 : 0 < τ := Nat.clog_pos one_lt_two h
      rw [← Nat.succ_pred_eq_of_pos h4, Nat.succ_eq_add_one, pow_succ]
      omega
    · simp [τ, show card J = 1 by have := Fintype.card_pos (α := J); omega]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := modular_matrix_space τ)
    (by simpa using Nat.le_pow_clog one_lt_two (card J))
  obtain ⟨d, hd⟩ : ∃ d : modular_matrix_space τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, h_loc_8379, hs⟩ := differential_height_data.exists_joint_weight_filtration (T + τ)
  obtain ⟨Θ, hΘ, h_loc_22041⟩ := list_assignment_bound (n := card PrimeAdicLiftingHypotheses) (K := Kv) ly ad
    (fun y q => Sum.elim (tag y (d q) ∘ (Fintype.equivFin PrimeAdicLiftingHypotheses).symm) (val y (d q))) fun q k => by
    cases k <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    exacts [ht _ _, wed_100 _ _]
  refine ⟨Θ, valuation_exponent_laws.mono hΘ ?_, fun x hx => ?_⟩
  · have hL : ly.length ≤ (σ + T + 1) ^ 2 :=
      h_loc_8379.trans (Nat.pow_le_pow_left (by have := Nat.clog_le_of_le_pow blo_104; omega) 2)
    nlinarith [Nat.mul_le_mul hL (Nat.add_le_add_right (Nat.mul_le_mul_right
      (14 * (card PrimeAdicLiftingHypotheses + card Kv + 1)) h2) 1), Nat.mul_le_mul_left ((σ + T + 1) ^ 2)
      (Nat.mul_pos Fintype.card_pos (by omega) : 1 ≤ card J * (card PrimeAdicLiftingHypotheses + card Kv + 1))]
  rw [h_loc_22041 x hx, hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  refine indicator_congr ?_
  simp only [first_lex_coordinate, transition_eq_iff, kronecker_mul_vec_apply_1, Sum.elim_inl, binary_encoding_injective.eq_iff, forall_fin_append_iff,
    (Fintype.equivFin PrimeAdicLiftingHypotheses).symm.surjective.injective_comp_right.eq_iff, Fin.append_left,
    Fin.append_right, funext_iff, Sum.forall, Sum.elim_inr, hd.forall]
  exact forall₄_congr fun g q g' q' => by grind

theorem finite_pair_condition_holds : finite_pair_condition_1 := by
  intro ι J PrimeAdicLiftingHypotheses Kv _ _ _ σ tag val blo_104 ht wed_100
  obtain ⟨Θ, hΘ, e⟩ := finite_configuration_condition_holds_1 ι J PrimeAdicLiftingHypotheses Kv σ 0 Fin.elim0 tag val blo_104 ht wed_100
  refine growth_le_of_power_bound (joint_weight_filtration_congr (joint_weight_filtration_reindex (joint_weight_filtration_uncurry hΘ) Prod.snd) fun x => ?_) (by simp)
  dsimp only
  rw [e _ fun _ i => i.elim0]
  simp

end
end Ari_102.PolynomialEliminationData
