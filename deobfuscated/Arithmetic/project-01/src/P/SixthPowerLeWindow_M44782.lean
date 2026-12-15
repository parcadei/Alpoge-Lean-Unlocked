module

public import P.GenericPointDegreeComparison_M58773
public import P.EquivariantPrimeFamilyBound_M44042
import P.ScaledSpanPowMulMem_M29250
import P.ExistsUniformCardBound_M29154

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

private lemma sixth_power_le_window (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
  have h3 : (j + 1) ^ 3 ≤ 8 * 2 ^ j := by
    rcases Nat.lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [pow_succ 2]; nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  calc (j + 1) ^ 6 * 2 ^ j = (j + 1) ^ 3 * (j + 1) ^ 3 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) * (8 * 2 ^ j) * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by rw [show 8 ^ j = 2 ^ j * 2 ^ j * 2 ^ j by rw [← mul_pow, ← mul_pow]; rfl]; ring

private lemma prod_dyadic_indicator_eq {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J PrimeAdicLiftingHypotheses Kv : Type} (y : J × IndexedFunctionCompatibility.Equ_100 PrimeAdicLiftingHypotheses Kv → F) :
    (∏ κ : Fin (j + 1), if IndexedFunctionCompatibility.PolynomialListBounds a κ n then IntegralFieldRealization y else 1) = IntegralFieldRealization y := by
  obtain ⟨κ, hκ⟩ := IndexedFunctionCompatibility.exists_dyadic_index h
  unfold IntegralFieldRealization
  generalize (_ ∧ _ : Prop) = p
  by_cases q : p
  · simp [q]
  · rw [indicator_eq_zero_of_not q]
    exact prod_eq_zero (mem_univ κ) (by simp [hκ])

theorem exists_dyadic_card_bound : ∃ c, ∀ (T W a j k : ℕ) (Q J PrimeAdicLiftingHypotheses Kv : Type) [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ a * (card PrimeAdicLiftingHypotheses + card Kv + 1) →
    ∃ (Q' J' : Type) (_ : Fintype Q') (_ : Fintype J') (Num_100 : (modular_matrix_space T × Q × J → F) → Prop),
      card J' ≤ c * (j + 1) * 2 ^ j * a ∧ 2 ^ j * card Q' ≤ c * (j + 1) ^ 4 * W ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → Num_100 S) ∧
      joint_complexity_bound (c * 8 ^ j * W * a * (card PrimeAdicLiftingHypotheses + card Kv + k + 1)) 0 (c * 8 ^ j * W * a * (card PrimeAdicLiftingHypotheses + card Kv + 1))
        (fun x : modular_matrix_space T → Q × J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F =>
          algebraic_independent_of_adjoin_eq_top (Num_100 fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true))) * modular_differential_height x)
        (modular_differential_height (Q := Q') (J := J') (PrimeAdicLiftingHypotheses := Fin j ⊕ PrimeAdicLiftingHypotheses) (Kv := Kv)) := by
  obtain ⟨c, H⟩ := IndexedFunctionCompatibility.exists_uniform_card_bound
  refine ⟨128 * (c + 1) ^ 2, fun T W a j k Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ hQ blo_104 hk hW hW' _ hT => ?_⟩
  rcases isEmpty_or_nonempty (Q × J × IndexedFunctionCompatibility.Equ_100 PrimeAdicLiftingHypotheses Kv) with hE | hE
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    convert (joint_complexity_bound.comp (g := modular_differential_height (Q := Empty) (J := Empty)) (fun _ p => p.1.elim) fun p => p.1.elim).mono
      (Nat.zero_le _) le_rfl (Nat.zero_le _) using 2 with x
    simp only [modular_differential_height, indicator_true, one_mul, univ_eq_empty (α := Empty), prod_empty, prod_const_one]
    exact prod_eq_one fun g _ => prod_eq_one fun q _ => IndexedFunctionCompatibility.integral_realization_eq_one fun i => hE.elim (q, i, IndexedFunctionCompatibility.arithmeticAction_1)
  have hj : T / 2 + 1 + j ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hW')
  have a0 : 0 < a := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by omega) hT)
  have h_le_3896 : 2 ^ j ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  have hκ : ∀ κ : Fin (j + 1), κ.1 ≤ j := fun κ => Nat.le_of_lt_succ κ.2
  choose Q₁ J₁ _ _ Num_100 Z evr_100 blm_100 def_100 par_102 auxiliary_height_bound using fun κ : Fin (j + 1) =>
    H T W a j k κ Q J PrimeAdicLiftingHypotheses Kv hQ blo_104 hk a0 (hκ κ) hW hW' hT
  choose m ρ r1 r2 using fun κ : Fin (j + 1) => IndexedFunctionCompatibility.exists_bounded_coordinate_family_2 (Q := Q₁ κ) (J := J₁ κ) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv)
    (N := c * (j + 1) * 2 ^ j * a) (hκ κ) ((Nat.mul_le_mul_left _ (blm_100 κ)).trans_eq (by
      rw [← pow_sub_mul_pow 2 (hκ κ)]; ring))
  have c1 : c ≤ 128 * (c + 1) ^ 2 := by nlinarith
  refine ⟨Σ κ, Fin (m κ), Fin (c * (j + 1) * 2 ^ j * a), inferInstance, inferInstance, fun S => ∀ κ, Num_100 κ S,
    by rw [Fintype.card_fin]; gcongr, ?_, fun S h κ => def_100 κ S h, ?_⟩
  · have : ∀ κ, 2 ^ j * m κ ≤ (c + 1) * (j + 1) ^ 3 * W := fun κ => by
      have := r1 κ; have := evr_100 κ
      have : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left _ (by positivity)
      linarith
    simp only [Fintype.card_sigma, Fintype.card_fin, mul_sum]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul,
      show (j + 1) * ((c + 1) * (j + 1) ^ 3 * W) = (c + 1) * (j + 1) ^ 4 * W by ring]
    gcongr; nlinarith
  refine IndexedFunctionCompatibility.modular_matrix_card_bound (A := Σ κ, Q₁ κ × J₁ κ × IndexedFunctionCompatibility.Equ_100 PrimeAdicLiftingHypotheses Kv) (fun x g p => Z p.1 x g p.2) ?_
    ((differential_height_family_condition.witt_filtration_finset_prod fun κ => (differential_height_family_condition.reindex_bounded_family (auxiliary_height_bound κ)).exists_polynomial_lift_with_support (Sum.map id fun p => ⟨κ, p⟩)).mono ?_ (by simp) fun _ x => ?_)
    (fun x p => (ρ p.1.1 (p.1.2, p.2)).elim id fun s => x (.inr ⟨p.1.1, s⟩)) (fun p => ?_) fun x h => ?_
  · have : ∀ κ, card (Q₁ κ × J₁ κ × IndexedFunctionCompatibility.Equ_100 PrimeAdicLiftingHypotheses Kv) ≤
        c * (j + 1) ^ 4 * W * (c * (j + 1) * 2 ^ j * a * (2 * (card PrimeAdicLiftingHypotheses + card Kv + 1))) := fun κ => by
      rw [Fintype.card_prod, Fintype.card_prod]
      refine Nat.mul_le_mul (((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (evr_100 κ)).trans (by gcongr; omega))
        (Nat.mul_le_mul ((blm_100 κ).trans (by gcongr; exact hκ κ)) (by simp; omega))
    rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul]
    calc _ = 2 * c ^ 2 * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card PrimeAdicLiftingHypotheses + card Kv + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card PrimeAdicLiftingHypotheses + card Kv + 1) := by
        gcongr 2 * ?_ ^ 2 * ?_ * _ * _ * _; exacts [by omega, sixth_power_le_window j]
      _ = _ := by ring
  · rw [Fintype.card_fin]
    calc _ = c * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card PrimeAdicLiftingHypotheses + card Kv + k + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card PrimeAdicLiftingHypotheses + card Kv + k + 1) := by
        gcongr ?_ * ?_ * _ * _ * _; exacts [by nlinarith, sixth_power_le_window j]
      _ = _ := by ring
  · rw [prod_indicator_eq_indicator_forall]
    exact indicator_congr ⟨fun h => ⟨fun κ => (h κ).1, funext₂ fun g p => congrFun₂ (h p.1).2 g p.2⟩,
      fun h κ => ⟨h.1 κ, funext₂ fun g p => congrFun₂ h.2 g ⟨κ, p⟩⟩⟩
  · cases ρ p.1.1 (p.1.2, p.2)
    exacts [.const _, .exists_complex_lattice_realization _]
  · have e : ∀ κ, modular_differential_height (Z κ x) = _ := fun κ => par_102 κ x (h κ)
    simp only [modular_differential_height, Fintype.prod_sigma, Sum.elim_inr, r2] at e ⊢
    rw [prod_comm (t := univ (α := Fin (j + 1)))]
    simp only [e]
    rw [prod_comm (s := univ (α := Fin (j + 1)))]
    refine prod_congr rfl fun g _ => ?_
    rw [prod_comm]
    exact prod_congr rfl fun q _ => (prod_dyadic_indicator_eq ((card_le_univ _).trans blo_104) _).symm

end
end Ari_102.PolynomialEliminationData
