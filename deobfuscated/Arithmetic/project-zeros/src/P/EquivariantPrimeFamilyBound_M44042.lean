module
public import P.EstimateOfSingleDepthWeight_M27676
public import P.ProjectiveGeneratorsTrdegBound_M88508
public import P.ExistsFullRootPresentation_M52794
import P.ExpBoundOfBasedComparison_M07608

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

private lemma equivariant_prime_family_bound {W i : ℕ} (h : 2 ^ i ≤ W) : W ≤ 2 ^ i * (W / 2 ^ i + 1) ∧ 2 ^ i * (W / 2 ^ i + 1) ≤ 2 * W := by
  refine ⟨(Nat.lt_mul_div_succ W (by positivity)).le, ?_⟩
  have := Nat.mul_div_le W (2 ^ i)
  rw [mul_add, mul_one]
  omega

private lemma size {c c' C j κ W T n k a a' q₁ q₂ p p' : ℕ} (hκ : κ ≤ j) (hp : p * a ≤ 2 * W)
    (hp' : p' * a' ≤ 2 * W) (wed_100 : n + 1 + k + j + 1 ≤ (C + 4) * (n + T + 1)) (hq₁ : q₁ ≤ c * (j + 1) * (p * a))
    (hq₂ : q₂ ≤ c * (j + 1) * (p * (c * (j + 1) * a))) :
    q₁ * (n + 1) + (c * (j + 1) ^ 2 * (p * a) * (n + 1 + k + j + 1) + (q₂ * (n + 1) +
      (c * (j + 1) ^ 2 * (p * (c * (j + 1) * a)) * (n + 1 + k + j + 1) +
        c' * (κ + 1) * (p' * (C * (j + 1) ^ 2 * a')) * (n + k + κ + 1)))) ≤
      (2 * c + 2 * c * (C + 4) + 2 * c ^ 2 + 2 * c ^ 2 * (C + 4) + 2 * c' * C * (C + 4)) * (j + 1) ^ 4 * W *
        (n + T + 1) := by
  have hU : n + 1 ≤ n + T + 1 := by omega
  have hv' : n + k + κ + 1 ≤ (C + 4) * (n + T + 1) := le_trans (by omega) wed_100
  have e : ∀ i ≤ 4, (j + 1) ^ i ≤ (j + 1) ^ 4 := fun i hi => Nat.pow_le_pow_right (by omega) hi
  have hK : (κ + 1) * (j + 1) ^ 2 ≤ (j + 1) ^ 4 :=
    calc (κ + 1) * (j + 1) ^ 2 ≤ (j + 1) * (j + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (j + 1) ^ 3 := by ring
      _ ≤ _ := e 3 (by norm_num)
  have h₁ : q₁ * (n + 1) ≤ 2 * c * ((j + 1) ^ 4 * W * (n + T + 1)) :=
    calc _ ≤ c * (j + 1) ^ 1 * (2 * W) * (n + T + 1) := by
          rw [pow_one]; exact Nat.mul_le_mul (hq₁.trans (Nat.mul_le_mul_left _ hp)) hU
      _ ≤ c * (j + 1) ^ 4 * (2 * W) * (n + T + 1) := by gcongr; norm_num
      _ = _ := by ring
  have h₂ : c * (j + 1) ^ 2 * (p * a) * (n + 1 + k + j + 1) ≤ 2 * c * (C + 4) * ((j + 1) ^ 4 * W * (n + T + 1)) :=
    calc _ ≤ c * (j + 1) ^ 4 * (2 * W) * ((C + 4) * (n + T + 1)) := by
          gcongr; norm_num
      _ = _ := by ring
  have h₃ : q₂ * (n + 1) ≤ 2 * c ^ 2 * ((j + 1) ^ 4 * W * (n + T + 1)) :=
    calc _ ≤ c ^ 2 * (j + 1) ^ 2 * (2 * W) * (n + T + 1) := by
          refine Nat.mul_le_mul (hq₂.trans ?_) hU
          calc c * (j + 1) * (p * (c * (j + 1) * a)) = c ^ 2 * (j + 1) ^ 2 * (p * a) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ hp
      _ ≤ c ^ 2 * (j + 1) ^ 4 * (2 * W) * (n + T + 1) := by gcongr; norm_num
      _ = _ := by ring
  have h₄ : c * (j + 1) ^ 2 * (p * (c * (j + 1) * a)) * (n + 1 + k + j + 1) ≤
      2 * c ^ 2 * (C + 4) * ((j + 1) ^ 4 * W * (n + T + 1)) :=
    calc _ = c ^ 2 * (j + 1) ^ 3 * (p * a) * (n + 1 + k + j + 1) := by ring
      _ ≤ c ^ 2 * (j + 1) ^ 4 * (2 * W) * ((C + 4) * (n + T + 1)) := by
          gcongr; norm_num
      _ = _ := by ring
  have h₅ : c' * (κ + 1) * (p' * (C * (j + 1) ^ 2 * a')) * (n + k + κ + 1) ≤
      2 * c' * C * (C + 4) * ((j + 1) ^ 4 * W * (n + T + 1)) :=
    calc _ = c' * C * ((κ + 1) * (j + 1) ^ 2) * (p' * a') * (n + k + κ + 1) := by ring
      _ ≤ c' * C * (j + 1) ^ 4 * (2 * W) * ((C + 4) * (n + T + 1)) := by gcongr
      _ = _ := by ring
  exact (add_le_add h₁ (add_le_add h₂ (add_le_add h₃ (add_le_add h₄ h₅)))).trans (le_of_eq (by ring))

private lemma relation_generator_set {c c' C j κ W q₃ p' a' : ℕ} (hκ : κ ≤ j) (hp' : p' * a' ≤ 2 * W)
    (hq : q₃ ≤ c' * (κ + 1) * (C * (j + 1) ^ 2 * a')) :
    p' * q₃ ≤ (2 * c + 2 * c * (C + 4) + 2 * c ^ 2 + 2 * c ^ 2 * (C + 4) + 2 * c' * C * (C + 4)) * (j + 1) ^ 3 * W := by
  have hK : (κ + 1) * (j + 1) ^ 2 ≤ (j + 1) ^ 3 :=
    calc (κ + 1) * (j + 1) ^ 2 ≤ (j + 1) * (j + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (j + 1) ^ 3 := by ring
  calc p' * q₃ ≤ p' * (c' * (κ + 1) * (C * (j + 1) ^ 2 * a')) := Nat.mul_le_mul_left _ hq
    _ = c' * C * ((κ + 1) * (j + 1) ^ 2) * (p' * a') := by ring
    _ ≤ c' * C * (j + 1) ^ 3 * (2 * W) := by gcongr
    _ = 2 * c' * C * 1 * ((j + 1) ^ 3 * W) := by ring
    _ ≤ 2 * c' * C * (C + 4) * ((j + 1) ^ 3 * W) := by gcongr; omega
    _ ≤ (2 * c + 2 * c * (C + 4) + 2 * c ^ 2 + 2 * c ^ 2 * (C + 4) + 2 * c' * C * (C + 4)) * ((j + 1) ^ 3 * W) :=
      Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    _ = _ := by ring

theorem modular_function_comparison : ∃ c, ∀ (T W j κ : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv], card Q ≤ W → κ ≤ j →
    2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    ∃ (Q' : Type) (_ : Fintype Q') (Num_100 : (modular_matrix_space T × Q → F) → Prop) (ν : (modular_matrix_space T × Q → F) → modular_matrix_space T × Q → modular_matrix_space T × Q'),
      2 ^ κ * card Q' ≤ c * (j + 1) ^ 3 * W ∧ (∀ S, 2 ^ κ * wt S ≤ 2 * W * 2 ^ T → Num_100 S) ∧
      (∀ S, Num_100 S → Set.InjOn (ν S) {p | S p = 1}) ∧
      has_prescribed_valuation_exponents (c * (j + 1) ^ 4 * W * (card Kv + T + 1)) fun x : modular_matrix_space T → Q ⊕ (Q ⊕ Q') × Kv → F =>
        algebraic_independent_of_adjoin_eq_top (Num_100 (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k, x g (.inr (.inr q, k)) =
          exists_full_root_presentation (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
            (fun p => x p.1 (.inr (.inl p.2, k))) (g, q)) := by
  obtain ⟨c, c0, hst⟩ := FiniteIndexSet_2.exp_bound_of_based_comparison
  obtain ⟨c', hcon⟩ := estimate_of_single_depth_weight
  refine ⟨2 * c + 2 * c * (11 * c ^ 2 + 4) + 2 * c ^ 2 + 2 * c ^ 2 * (11 * c ^ 2 + 4) +
    2 * c' * (11 * c ^ 2) * (11 * c ^ 2 + 4), ?_⟩
  intro T W j κ Q Kv _ _ hQ hκ hW h_le_8599
  have h_loc_10535 : T / 2 + 1 + j ≤ T := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hW.trans h_le_8599)
  have h_le_6828 : 2 ^ j ≤ W := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW
  have h_le_3612 : 2 ^ κ ≤ W := (Nat.pow_le_pow_right (by norm_num) hκ).trans h_le_6828
  have global_bound_of_local_estimates : ∀ t, t ≤ T / 2 + 1 → 2 ^ t ≤ W / 2 ^ j + 1 := fun t ht =>
    ((Nat.le_div_iff_mul_le (by positivity)).2 (by
      rw [← pow_add]; exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW)).trans (Nat.le_succ _)
  have h_le_8769 : W / 2 ^ j + 1 ≤ W / 2 ^ κ + 1 :=
    Nat.succ_le_succ (Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hκ) (by positivity))
  obtain ⟨hj1, hj2⟩ := equivariant_prime_family_bound h_le_6828
  obtain ⟨val_151, valuation_condition_of_analytic_hypotheses⟩ := equivariant_prime_family_bound h_le_3612
  generalize W / 2 ^ j + 1 = a at global_bound_of_local_estimates h_le_8769 hj1 hj2
  generalize W / 2 ^ κ + 1 = a' at h_le_8769 val_151 valuation_condition_of_analytic_hypotheses
  generalize hC : 11 * c ^ 2 = C
  have hb1 : 1 ≤ c * (j + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have submodule_independence : 11 * (c * (j + 1)) ^ 2 = C * (j + 1) ^ 2 := by rw [← hC]; ring
  have hB : c * (j + 1) ≤ C * (j + 1) ^ 2 := by rw [← submodule_independence]; nlinarith
  have ten_101 : C * (j + 1) ^ 2 * (2 * W) ≤ 2 ^ (C + 2 * j + T + 1) := by
    have e1 : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
    have e2 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have spe_100 : 2 * W ≤ 2 ^ (T + 1) := by rw [pow_succ]; omega
    calc C * (j + 1) ^ 2 * (2 * W) ≤ 2 ^ C * (2 ^ j) ^ 2 * 2 ^ (T + 1) := by gcongr
      _ = 2 ^ (C + 2 * j + T + 1) := by ring
  have wed_100 : card Kv + 1 + (C + 2 * j + T + 1) + j + 1 ≤ (C + 4) * (card Kv + T + 1) := by
    have : 2 * j ≤ T := by omega
    nlinarith [Nat.zero_le (C * card Kv), Nat.zero_le (C * T)]
  generalize C + 2 * j + T + 1 = k at ten_101 wed_100
  have hX : 2 ^ j * (c * (j + 1) * a) ≤ c * (j + 1) * (2 * W) := by nlinarith
  obtain ⟨T₁, T₂, ι₁, ι₂, hT₁, hT₂, h_le_1936, hsum⟩ := FiniteIndexSet_2.exists_balanced_sum_decomposition T
  obtain ⟨Q₁, _, G₁, ν₁, hQ₁, hG₁, m₁, hl₁⟩ := hst T Q (Option Kv) T₁ ι₁ j a k (hQ.trans hj1)
    (by nlinarith) (global_bound_of_local_estimates T₁ hT₁)
  obtain ⟨Q₂, _, G₂, ν₂, hQ₂, hG₂, m₂, hl₂⟩ := hst T Q₁ (Option Kv) T₂ ι₂ j (c * (j + 1) * a) k
    (hQ₁.trans (le_of_eq (by ring))) (by nlinarith) ((global_bound_of_local_estimates T₂ hT₂).trans (Nat.le_mul_of_pos_left _ hb1))
  have h_le_6119 : card Q₂ ≤ c * (j + 1) * (c * (j + 1) * (2 * W)) := hQ₂.trans (by gcongr)
  have g₁ : card Q₂ ≤ 2 ^ κ * (11 * (c * (j + 1)) ^ 2 * a') :=
    calc card Q₂ ≤ c * (j + 1) * (c * (j + 1) * (2 * (2 ^ κ * a'))) := h_le_6119.trans (by gcongr)
      _ = 2 * ((c * (j + 1)) ^ 2 * (2 ^ κ * a')) := by ring
      _ ≤ 11 * ((c * (j + 1)) ^ 2 * (2 ^ κ * a')) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ κ * (11 * (c * (j + 1)) ^ 2 * a') := by ring
  have g₂ : 11 * (c * (j + 1)) ^ 2 * a' ≤ 2 ^ k :=
    calc 11 * (c * (j + 1)) ^ 2 * a' ≤ 11 * (c * (j + 1)) ^ 2 * (2 * W) :=
          Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by positivity)).trans valuation_condition_of_analytic_hypotheses)
      _ ≤ 2 ^ k := submodule_independence ▸ ten_101
  obtain ⟨Q₃, _, h_loc_14832, h_loc_19449, h_arg_2825, h_arg_13506⟩ := hcon Q₂ Kv κ (11 * (c * (j + 1)) ^ 2 * a') k g₁ g₂
  have m₃ : FiniteIndexSet_2.prime_power_window_condition (c' * (κ + 1) * (2 ^ κ * (11 * (c * (j + 1)) ^ 2 * a')) * (card Kv + k + κ + 1)) Kv
      (fun S => wt S ≤ 11 * (c * (j + 1)) ^ 2 * a') h_loc_14832 := ⟨h_arg_2825, h_arg_13506⟩
  have m := m₁.comp (m₂.comp (m₃.shift fun _ => 0))
  have hs : card Q₁ * (card Kv + 1) + (c * (j + 1) ^ 2 * (2 ^ j * a) * (card (Option Kv) + k + j + 1) +
      (card Q₂ * (card Kv + 1) + (c * (j + 1) ^ 2 * (2 ^ j * (c * (j + 1) * a)) * (card (Option Kv) + k + j + 1) +
        c' * (κ + 1) * (2 ^ κ * (11 * (c * (j + 1)) ^ 2 * a')) * (card Kv + k + κ + 1)))) ≤
      (2 * c + 2 * c * (C + 4) + 2 * c ^ 2 + 2 * c ^ 2 * (C + 4) + 2 * c' * C * (C + 4)) * (j + 1) ^ 4 * W *
        (card Kv + T + 1) := by
    rw [Fintype.card_option, submodule_independence]
    exact size hκ hj2 valuation_condition_of_analytic_hypotheses wed_100 hQ₁ hQ₂
  have m' := m.mono hs
  refine ⟨Q₃, inferInstance, _, _, ?_, fun S hS => ⟨hG₁ S, hG₂ _, fun g => ?_⟩, m'.1, m'.2⟩
  · exact relation_generator_set hκ valuation_condition_of_analytic_hypotheses (submodule_independence ▸ h_loc_19449)
  · have hw : wt S ≤ 2 * a' * 2 ^ T := by
      refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ κ)
      calc 2 ^ κ * wt S ≤ 2 * W * 2 ^ T := hS
        _ ≤ 2 * (2 ^ κ * a') * 2 ^ T := by gcongr
        _ = 2 ^ κ * (2 * a' * 2 ^ T) := by ring
    exact FiniteIndexSet_2.fiber_weight_counting_bound h_le_1936 g ((hsum _ g).trans (FiniteIndexSet_2.sum_fiber_support_card_eq_weight S)) hw h_le_8769 (fun g => hl₁ S g) (hl₂ _ g)

end
end Ari_102.PolynomialEliminationData
