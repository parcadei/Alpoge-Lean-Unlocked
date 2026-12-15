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
lemma transition_eq_iff {u v : Fin n ⊕ K → F} : smooth_transition_chain_rule u = smooth_transition_chain_rule v ↔ u = v :=
  ⟨fun h => by simpa [smooth_transition_chain_rule] using congrArg (fun a => (ofLex a).2) h, congrArg _⟩
lemma transition_chain_rule_zero_case {u} (l : modular_matrix_space u × Fin u) (it : modular_matrix_space u → Fin n ⊕ K → F)
    (h : ∀ p, kronecker_mul_vec_apply_1 (it p) = kronecker_mul_vec_apply_1 (it (p + l.1)) → it p = it (p + l.1)) :
    ordered_pivot_value l (fun p => smooth_transition_chain_rule (it p)) = fun p => smooth_transition_chain_rule (exists_integral_regular_representation (p l.2 = 0) (it p) (it (p + l.1))) := by
  ext1 p
  have := h p
  simp only [ordered_pivot_value, exists_integral_regular_representation]
  rcases lt_trichotomy (kronecker_mul_vec_apply_1 (it p)) (kronecker_mul_vec_apply_1 (it (p + l.1))) with k | k | k
  · have : smooth_transition_chain_rule (it p) ≤ smooth_transition_chain_rule (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    by_cases e : p l.2 = 0 <;> simp [*]
  · simp [← this k]
  · have : smooth_transition_chain_rule (it (p + l.1)) ≤ smooth_transition_chain_rule (it p) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    have k' : ¬ kronecker_mul_vec_apply_1 (it p) < kronecker_mul_vec_apply_1 (it (p + l.1)) := k.not_gt
    by_cases e : p l.2 = 0 <;> simp [-not_lt, *]

lemma eq_indicator_iff_1 {a : F} {p : Prop} : a = algebraic_independent_of_adjoin_eq_top p ↔ (a = 1 ↔ p) :=
  ⟨fun h => by by_cases p <;> simp [*], fun h => by rw [← h, indicator_eq_one_eq_self]⟩

lemma coordinate_indicator_bound {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : depends_on_one_coordinate b) (hu : ∀ k, depends_on_one_coordinate (u · k))
    (wed_100 : ∀ k, depends_on_one_coordinate (v · k)) (ho : ∀ k, depends_on_one_coordinate (o · k)) : joint_weight_filtration (13 * (n + card K + 1)) fun x =>
      algebraic_independent_of_adjoin_eq_top ((kronecker_mul_vec_apply_1 (u x) = kronecker_mul_vec_apply_1 (v x) → u x = v x) ∧ o x = exists_integral_regular_representation (b x = 0) (u x) (v x)) := by
  have w : ∀ t, depends_on_one_coordinate fun x : ι ⊕ Fin 4 → F => x (.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
  have c := fun (c : F) t => PolynomialEliminationData.h_arg_4220.carry_predicate_weight_bound n (fun i => (hu (.inl i)).exists_polynomial_lift_with_support Sum.inl)
    (fun i => (wed_100 (.inl i)).exists_polynomial_lift_with_support Sum.inl) (depends_on_one_coordinate.const c) (w t)
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_filtration_and (c 0 0) (joint_weight_filtration_and (c 1 1) (joint_weight_filtration_and
    (joint_weight_filtration_ternary (w 0) (w 1) (w 2) fun a b c => c = 1 ↔ a ≠ 1 ∧ b = 1)
    (joint_weight_filtration_ternary (w 0) (hb.exists_polynomial_lift_with_support Sum.inl) (w 3) fun a b c => c = 1 ↔ (b = 0 ↔ a = 1)))))
    (joint_weight_filtration_forall fun k => joint_weight_filtration_and
      (joint_weight_filtration_ternary (w 2) ((hu k).exists_polynomial_lift_with_support Sum.inl) ((wed_100 k).exists_polynomial_lift_with_support Sum.inl) fun a b c => a = 1 → b = c) (joint_weight_filtration_and
      (joint_weight_filtration_ternary (w 3) ((ho k).exists_polynomial_lift_with_support Sum.inl) ((hu k).exists_polynomial_lift_with_support Sum.inl) fun a b c => a = 1 → b = c)
      (joint_weight_filtration_ternary (w 3) ((ho k).exists_polynomial_lift_with_support Sum.inl) ((wed_100 k).exists_polynomial_lift_with_support Sum.inl) fun a b c => a ≠ 1 → b = c))))
    (fun x => ![algebraic_independent_of_adjoin_eq_top (kronecker_mul_vec_apply_1 (u x) < kronecker_mul_vec_apply_1 (v x)), algebraic_independent_of_adjoin_eq_top (kronecker_mul_vec_apply_1 (u x) ≤ kronecker_mul_vec_apply_1 (v x)), algebraic_independent_of_adjoin_eq_top (kronecker_mul_vec_apply_1 (u x) = kronecker_mul_vec_apply_1 (v x)),
      algebraic_independent_of_adjoin_eq_top (b x = 0 ↔ kronecker_mul_vec_apply_1 (u x) < kronecker_mul_vec_apply_1 (v x))]) fun x a => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (g := ![_, _, _, _]), Fin.forall_fin_succ, exists_integral_regular_representation]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, eq_indicator_iff_1, IsEmpty.forall_iff, and_true,
    zero_ne_one, and_false, or_false]
  change ((_ ↔ kronecker_mul_vec_apply_1 (u x) < kronecker_mul_vec_apply_1 (v x)) ∧ (_ ↔ kronecker_mul_vec_apply_1 (u x) < kronecker_mul_vec_apply_1 (v x) ∨ kronecker_mul_vec_apply_1 (u x) = kronecker_mul_vec_apply_1 (v x)) ∧ _ ∧
    (_ ↔ (b x = 0 ↔ _))) ∧ (∀ j, (_ → u x j = v x j) ∧ (_ → o x j = u x j) ∧ (_ → o x j = v x j)) ↔
    ((a 0 = 1 ↔ _) ∧ (a 1 = 1 ↔ _) ∧ (a 2 = 1 ↔ _) ∧ (a 3 = 1 ↔ _)) ∧ _
  generalize kronecker_mul_vec_apply_1 (u x) = A, kronecker_mul_vec_apply_1 (v x) = B
  refine (and_congr_left' (by grind)).trans (and_congr_right fun h => ?_)
  simp only [h.2.2.1, h.2.2.2, ne_eq, funext_iff, ite_apply]
  grind

lemma list_assignment_bound {T σ : ℕ} (ly : List (modular_matrix_space (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → modular_matrix_space σ → Fin n ⊕ K → F), (∀ q k, depends_on_one_coordinate (it · q k)) → ∃ Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData,
    has_prescribed_valuation_exponents (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = algebraic_independent_of_adjoin_eq_top (PermutedRelationCompatibility (fun a => (ofLex a).1) ly fun p =>
        smooth_transition_chain_rule (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  induction ly with
  | nil => exact fun _ _ _ => ⟨_, valuation_exponent_laws.loc joint_weight_filtration_one, fun x _ => by simp [PermutedRelationCompatibility]⟩
  | cons l separating_coordinates_smul ih =>
    intro ι ad it hi
    obtain ⟨Θ, h1, h2⟩ := ih (ι := ι ⊕ Option (modular_matrix_space σ × (Fin n ⊕ K))) (fun i => .inl (ad i))
      (fun x q k => x (.inr (some (q, k)))) fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _
    let a : modular_matrix_space T := fun i => l.1 (i.castAdd σ)
    let a' : modular_matrix_space σ := fun i => l.1 (i.natAdd T)
    have z : depends_on_one_coordinate fun x : modular_matrix_space T × (ι ⊕ Option (modular_matrix_space σ × (Fin n ⊕ K))) → F => x (0, .inr none) := depends_on_one_coordinate.exists_complex_lattice_realization _
    refine ⟨_, prescribed_exponents_mono_congr (prescribed_exponents_sum (real_matrix_map_mul (prescribed_exponents_of_prefix_permutation (joint_weight_filtration_and (joint_weight_filtration_ternary z z z fun a _ _ => a = 0)
      (joint_weight_filtration_forall fun q : modular_matrix_space σ => coordinate_indicator_bound (b := fun x => Fin.append (fun i => x (0, .inl (ad i))) q l.2) ?_
      (fun k => (hi q k).exists_polynomial_lift_with_support fun i => (0, .inl i)) (fun k => (hi (q + a') k).exists_polynomial_lift_with_support fun i => (a, .inl i))
      fun k => depends_on_one_coordinate.exists_complex_lattice_realization (0, .inr (some (q, k)))))) h1)) ?_ fun _ => rfl, fun x hx => ?_⟩
    · induction l.2 using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [depends_on_one_coordinate.exists_complex_lattice_realization _, z.map fun _ => _]
    · have : 0 < 2 ^ σ := by positivity
      simp; nlinarith
    have h3 := fun b : modular_matrix_space T → Option (modular_matrix_space σ × (Fin n ⊕ K)) → F =>
      h2 (fun g => Sum.elim (x g) (b g)) hx
    simp only [h3, prod_indicator_eq_indicator_forall, indicator_mul_indicator, add_zero, Sum.elim_inl, Sum.elim_inr, hx, PermutedRelationCompatibility, transition_eq_iff]
    have ap : ∀ p : modular_matrix_space (T + σ), Fin.append (fun i => p (i.castAdd σ)) (fun i => p (i.natAdd T)) = p :=
      fun p => Fin.append_castAdd_natAdd
    refine PolynomialEliminationData.h_arg_4220.sum_indicator_unique (fun g o => o.elim 0 fun o =>
      exists_integral_regular_representation (Fin.append g o.1 l.2 = 0) (it (x g) o.1) (it (x (g + a)) (o.1 + a')) o.2) fun b =>
      ⟨fun ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ => ?_, fun ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ => ?_⟩
    · have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := fun p : modular_matrix_space (T + σ) => (shifted_commutator_sandwich_eq_zero fun i => p (i.castAdd σ)).2 fun i => p (i.natAdd T)
      refine ⟨funext₂ fun g o => ?_, fun p => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection p).1, ?_⟩
      · rcases o with _ | ⟨q, k⟩
        exacts [(shifted_commutator_sandwich_eq_zero g).1, congrFun ((shifted_commutator_sandwich_eq_zero g).2 q).2 k]
      · rw [transition_chain_rule_zero_case l _ fun p => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection p).1]
        convert mul_106 using 3 with p
        rw [(ad_mul_vec_eq_inclusion_mul_ad_mul_projection p).2, ap]; rfl
    · subst shifted_commutator_sandwich_eq_zero
      refine ⟨fun g => ⟨rfl, fun q => ⟨?_, rfl⟩⟩, ?_⟩
      · have := mul_106 (Fin.append g q)
        simp only [Pi.add_apply, Fin.append_left, Fin.append_right] at this
        exact this
      · rw [transition_chain_rule_zero_case l _ mul_106] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
        convert ad_mul_vec_eq_inclusion_mul_ad_mul_projection using 3 with p
        simp only [Option.elim, ap]; rfl

theorem finite_configuration_condition_holds_1 : finite_configuration_condition_1 := fun ι J PrimeAdicLiftingHypotheses Kv _ _ _ σ T ad tag val blo_104 ht wed_100 => by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, valuation_exponent_laws.loc joint_weight_filtration_one, fun x _ => by simp⟩
  have hp : 0 < card J := Fintype.card_pos
  obtain ⟨τ, h1, h2, h3⟩ : ∃ τ ≤ σ, card J ≤ 2 ^ τ ∧ 2 ^ τ ≤ 2 * card J := by
    refine ⟨Nat.clog 2 (card J), Nat.clog_le_of_le_pow blo_104, Nat.le_pow_clog one_lt_two _, ?_⟩
    rcases (by omega : card J = 1 ∨ 1 < card J) with h | h
    · simp [h]
    · have := Nat.pow_pred_clog_lt_self one_lt_two h
      have k := Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h)
      rw [← k, pow_succ]; omega
  obtain ⟨e⟩ : Nonempty (J ↪ modular_matrix_space τ) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨d, hd⟩ : ∃ d : modular_matrix_space τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, hl, hs⟩ := differential_height_data.exists_joint_weight_filtration (T + τ)
  let q := (Fintype.equivFin PrimeAdicLiftingHypotheses).symm
  obtain ⟨Θ, shifted_commutator_sandwich_eq_zero, mul_106⟩ := list_assignment_bound ly ad (fun x p => Sum.elim (fun i => tag x (d p) (q i)) (val x (d p)))
    (by rintro p (k | k); exacts [ht _ _, wed_100 _ _])
  refine ⟨Θ, valuation_exponent_laws.mono shifted_commutator_sandwich_eq_zero ?_, fun x hx => (mul_106 x hx).trans (indicator_congr ?_)⟩
  · rw [mul_comm]
    refine Nat.mul_le_mul ?_ (hl.trans (Nat.pow_le_pow_left (by omega) 2))
    nlinarith [Nat.mul_le_mul_right (card PrimeAdicLiftingHypotheses + card Kv + 1) h3,
      Nat.mul_pos hp (by omega : 0 < card PrimeAdicLiftingHypotheses + card Kv + 1)]
  rw [hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  simp only [transition_eq_iff]
  simp only [smooth_transition_chain_rule, ofLex_toLex, kronecker_mul_vec_apply_1, Sum.elim_inl, Comp.binary_encoding_injective.eq_iff, hd.forall]
  have : ∀ u v : PrimeAdicLiftingHypotheses → F, (fun i => u (q i)) = (fun i => v (q i)) ↔ u = v := fun u v => by
    simp only [funext_iff, q.surjective.forall]
  simp only [this]
  refine ⟨fun H g j g' j' h => ?_, fun H p p' h => by rw [h, H _ _ _ _ h]⟩
  have := H (Fin.append g j) (Fin.append g' j')
  simp only [Fin.append_left, Fin.append_right] at this
  exact funext fun k => congrFun (this h) (.inr k)

theorem finite_pair_condition_holds : finite_pair_condition_1 := fun ι J PrimeAdicLiftingHypotheses Kv _ _ _ σ tag val blo_104 ht wed_100 => by
  obtain ⟨Θ, h1, h2⟩ := finite_configuration_condition_holds_1 ι J PrimeAdicLiftingHypotheses Kv σ 0 nofun tag val blo_104 ht wed_100
  refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_filtration_reindex (joint_weight_filtration_uncurry h1) Prod.snd) (by simp)) fun x => ?_
  rw [h2 _ nofun]; simp

end
end Ari_102.PolynomialEliminationData
